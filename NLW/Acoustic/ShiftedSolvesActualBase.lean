module

public import NLW.Acoustic.ShiftedSolvesActualFixed
public import NLW.Acoustic.TiltedTimeActual
import NLW.Acoustic.GraphFullConeMargin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Shifted solves for the damping family of seeds at fixed parameters

(4.8), Corollary 6.4 and Theorem 3(i). The facts on the damping family of seeds which are used,
besides its `C⁴⁸` limit and its base inputs, are collected in the structure `ShiftedSolvesBaseData`:
the ball fields are trial fields, the outer profile is the seed of the ball field above a level
which lies below one of the tilted graphs, and the undamped ball field and profile are periodic, the
profile being regular. With the `C⁴⁸` limit and the base inputs of the family, a clock direction
with irrational slope, the identity of the shifted operators of the trial fields and with the
inverses of Proposition 5.3 they give the shifted solves for all small damping.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Outer" => ℝ × Slow
local notation "Cover" => Angles × ℝ × Space
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Order" => {n : ℕ // 3 ≤ n ∧ n ≤ 200}

/-- (4.8), Proposition 6.1 and Corollary 6.4: the facts on the ball fields `fb δ` and the outer
profiles `Gc δ` of the damping family of seeds which the shifted solves use in addition to the `C⁴⁸`
limit and the base inputs.

The ball fields for small `δ > 0` belong to the set `Trial`. The undamped ball field and profile
have period one in both angles, and the undamped profile is twice differentiable at null heights in
`(0, K)`. There are a tilted time function for the undamped profile, which begins with a graph of
null height at most `K`, a later graph with parameter `s₂`, and a level `k` below this graph, with
`low ≤ k < K`, such that for small `δ > 0` the profile `Gc δ` is the outer seed of `fb δ` at all
null heights in `(k, K)`. Thus the seeds are not changed by the continuation above the round sphere
of the null height `k`, and this sphere lies below the graph `s₂`. -/
structure ShiftedSolvesBaseData (ε α L K low : ℝ) (Ω : Angles) (g : ℝ → ℝ) (P : Cover → ℝ)
    (fb : ℝ → Slow → ℝ) (Gc : ℝ → Cover → ℝ) (Trial : Set (Slow → ℝ)) : Prop where
  trial : ∃ cap > (0 : ℝ), ∀ δ ∈ Ioc 0 cap, fb δ ∈ Trial
  ball_periodic₁ : Periodic (fb 0) ((1, 0), 0)
  ball_periodic₂ : Periodic (fb 0) ((0, 1), 0)
  outer_periodic₁ : Periodic (Gc 0) ((1, 0), 0)
  outer_periodic₂ : Periodic (Gc 0) ((0, 1), 0)
  outer_regular : ∀ (θ : Angles) (κ : ℝ) (y : UnitSphere), 0 < κ → κ < K →
    ContDiffAt ℝ 2 (Gc 0) (θ, κ, (y : Space))
  tilted : ∃ (J s₁ s₂ μ k : ℝ) (height : Phys → ℝ), nullSphereRadius (α * L) = ε * J ∧ s₁ < s₂ ∧
    s₂ < 3 / 2 ∧ 0 < μ ∧ SeedTiltedTime ε α L J s₁ μ Ω height (Gc 0) ∧
    (∀ (θ : Angles) (y : UnitSphere), height (s₁, θ, (y : Space)) ≤ K) ∧ low ≤ k ∧ k < K ∧
    (∀ (θ : Angles) (y : UnitSphere), k < height (s₂, θ, (y : Space))) ∧
    ∃ cap > (0 : ℝ), ∀ δ ∈ Ioc 0 cap, ∀ θ : Angles, ∀ κ ∈ Ioo k K, ∀ y : UnitSphere,
      Gc δ (θ, κ, (y : Space)) =
        dampingSeed α L K ε (seedRadialPotential α L g) P (fb δ) (θ, κ, (y : Space))

/-- Section 4.1, (4.8): the level of `ShiftedSolvesBaseData` from two tilted graphs. If the graphs
with the parameters `s₂ < tₑ` lie within `ε² m` of the constant heights and `tₑ - s₂ > 2 ε² m`,
there is a level which is above the graph `tₑ` and below the graph `s₂`. -/
theorem exists_level_between_graphs {height : Phys → ℝ} {ε c₀ m s₂ tₑ : ℝ}
    (h₂ : TiltedGraphBound height ε c₀ m s₂) (hₑ : TiltedGraphBound height ε c₀ m tₑ)
    (hsep : 2 * (ε ^ 2 * m) < tₑ - s₂) : ∃ k : ℝ,
      (∀ (θ : Angles) (y : UnitSphere), height (tₑ, θ, (y : Space)) ≤ k) ∧
        ∀ (θ : Angles) (y : UnitSphere), k < height (s₂, θ, (y : Space)) := by
  refine ⟨1 - tₑ + ε ^ 2 * (c₀ + m), fun θ y ↦ ?_, fun θ y ↦ ?_⟩
  · linarith [(abs_le.1 (hₑ θ y)).2]
  · linarith [(abs_le.1 (h₂ θ y)).1]

theorem levelRadius_le {l k k' : ℝ} (hl : 0 < l) (hk : 0 < k) (h : k ≤ k') :
    levelRadius l k' ≤ levelRadius l k := by
  have h₁ := mul_le_mul_of_nonneg_left h hl.le
  have h₂ := mul_pos hl hk
  rw [levelRadius, levelRadius, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

namespace JoinedParams

variable {q : JoinedParams}

theorem hyperboloidRadius_level_le {l k k' : ℝ} (hl : 0 < l) (hk : 0 < k) (h : k ≤ k')
    (hk' : l * k' < 1) : hyperboloidRadiusOf (levelRadius l k') ≤
      hyperboloidRadiusOf (levelRadius l k) := by
  have h₁ := levelRadius_mem hl (hk.trans_le h) hk'
  have h₂ := levelRadius_mem hl hk ((mul_le_mul_of_nonneg_left h hl.le).trans_lt hk')
  rcases (levelRadius_le hl hk h).eq_or_lt with h₃ | h₃
  · rw [h₃]
  · exact (hyperboloidRadiusOf_lt h₁.1.le h₃ h₂.2).le

/-- Theorem 3(i): the shifted solves of the damping family of seeds for all small damping, at fixed
`ε` and `p`.

Assumed are: the `C⁴⁸` limit and the base inputs of the family; the facts `ShiftedSolvesBaseData`; a
clock direction with irrational slope; the inverses of Proposition 5.3 of the order `M` for the
large coefficient `P₁` and all limits of small operators of size `η`; and the identities
`ShiftedOperatorIdentity` for the graphs of all trial fields, all small dampings and all orders `3 ≤
n ≤ 200`, on the cylinder of the points with null height above `low`. Here `p` is at least the
blowup threshold, `α = 2 / (p - 1)`, and `P₁` is periodic and vanishes for `κ > K / 2`. -/
theorem exists_graphJoinShiftedSolves_of_baseData {p : ℕ} (hp : conditionalBlowupThreshold ≤ p)
    (hα : q.α = 2 / ((p : ℝ) - 1)) (hrate : (q.ε⁻¹ • q.Ω).1 ≠ 0)
    (hirr : Irrational ((q.ε⁻¹ • q.Ω).2 / (q.ε⁻¹ • q.Ω).1)) {low η : ℝ} (hlow : 0 < low)
    {g : ℝ → ℝ} {P : Cover → ℝ} {fb : ℝ → Slow → ℝ} {Gc : ℝ → Cover → ℝ} {Trial : Set (Slow → ℝ)}
    (e : OrthonormalBasis (Fin 3) ℝ Space)
    (hlim : GraphJoinBaseFamilyC48Limit (q.ε⁻¹ • q.Ω)
      (conditionalBlowupRadius (fullConeSimilarityRadius q.α q.L))
      (seedDampingBase q.α q.L q.K q.ε g fb Gc))
    (hbase : ∃ η > (0 : ℝ), ∃ δ₂ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₂,
      GraphJoinBaseInputs p (q.ε⁻¹ • q.Ω) 1 1 δ (fullConeSimilarityRadius q.α q.L) η
        (seedDampingBase q.α q.L q.K q.ε g fb Gc δ))
    (hdata : ShiftedSolvesBaseData q.ε q.α q.L q.K low q.Ω g P fb Gc Trial)
    {P₁ : Smooth} (hP : P₁ ∈ smallPeriodic)
    (hP' : ∀ w : Outer, 1 / 2 * q.K < 1 + q.ε * w.1 → (P₁ : Outer → ℝ) w = 0) {M c : ℕ}
    (hM : trialPhaseBallOrder 2 + 14 ≤ M)
    (hid : ∃ cap > (0 : ℝ), ∀ δ ∈ Ioc 0 cap, ∀ f ∈ Trial, ∀ n : Order,
      q.ShiftedOperatorIdentity P₁ M (trialPhaseBallOrder (n.val - 1) + 14) η
        (hyperboloidRadiusOf (levelRadius (q.α * q.L) low)) q.α δ (((n.val - 1 : ℕ) : ℝ) * δ) e
          (hyperboloidBaseGraph (seedTrialBase q.α q.L q.K q.ε g P f)))
    (hsolve : ∀ E : ℕ → JoinedSmallOperator, (∀ k, (E k).Small q M η) →
      ∀ A : q.Field 32 none →L[ℝ] q.SourceSlots 0 none,
        Tendsto (fun k => q.smallField (E k) none) atTop (𝓝 A) →
          Nonempty (JoinedLinearAt q P₁ M c none A)) :
    ∃ δ₂ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₂, GraphJoinShiftedSolves p (q.ε⁻¹ • q.Ω) 1 1 δ
      (fullConeSimilarityRadius q.α q.L) (seedDampingBase q.α q.L q.K q.ε g fb Gc δ) := by
  have hl : 0 < q.α * q.L := mul_pos q.alpha_pos q.L_pos
  have hK := q.K_pos
  have hlK : q.α * q.L * q.K < 1 := q.mul_L_mul_lt (by linarith)
  have hl₁ : q.α * q.L < 1 := (le_mul_of_one_le_right hl.le q.one_le_K).trans_lt hlK
  have hp₁ : 1 < p := lt_of_lt_of_le (by norm_num) (seven_le_conditionalBlowupThreshold.trans hp)
  obtain ⟨J, s₁, s₂, μ, k, height, hJ, h₁₂, h₂, hμ, H, hcut, hlk, hkK, hk₂, cap₁, hcap₁, hseed⟩ :=
    hdata.tilted
  obtain ⟨cap₂, hcap₂, htrial⟩ := hdata.trial
  obtain ⟨cap₃, hcap₃, hid⟩ := hid
  obtain ⟨εb, hεb, δ₁, hδ₁, hbase⟩ := hbase
  have hk : 0 < k := hlow.trans_le hlk
  have hlk' : q.α * q.L * k < 1 := (mul_lt_mul_of_pos_left hkK hl).trans hlK
  -- the time function, whose initial levels lie in the ball of the level `k`
  have hgr : TiltedTimeBaseGraph q.α q.L s₁ height (Gc 0)
      (seedDampingBase q.α q.L q.K q.ε g fb Gc 0) :=
    tiltedTimeBaseGraph_glued hl hK hcut hdata.outer_regular
  obtain ⟨τ, r₀, ρ₀, S', S, σ, a, a', hS, hgeom, ⟨δ₂, hδ₂, hspace⟩, -⟩ :=
    exists_tiltedTime_spacelike hp₁ hα q.eps_pos q.L_pos hl₁ hJ rfl hrate hirr
      (one_lt_fullConeSimilarityRadius q.alpha_pos q.L_pos hl₁) H hμ hgr hlim ⟨δ₁, hδ₁, hbase⟩
      (graphTrialGluedBase_periodic _ _ _ _ _ hdata.ball_periodic₁ hdata.outer_periodic₁)
      (graphTrialGluedBase_periodic _ _ _ _ _ hdata.ball_periodic₂ hdata.outer_periodic₂)
      (t₂ := s₂) ⟨h₁₂, h₂⟩ (levelRadius_mem hl hk hlk')
      (fun θ y ↦ (hcut θ y).trans_lt ((lt_div_iff₀ hl).2 (by rwa [mul_comm])))
      (fun θ y ↦ (nullHeight_levelRadius hl hk).trans_lt (hk₂ θ y))
  have hS₀ : 0 ≤ S := by
    obtain ⟨h₀, h₁, h₂, h₃, -⟩ := hgeom.radii
    exact (((h₀.trans h₁).trans h₂).trans h₃).le
  refine ⟨min (min cap₁ cap₂) (min cap₃ (min δ₁ δ₂)),
    lt_min (lt_min hcap₁ hcap₂) (lt_min hcap₃ (lt_min hδ₁ hδ₂)), fun δ hδ ↦ ?_⟩
  have hδcap₁ : δ ∈ Ioc 0 cap₁ :=
    ⟨hδ.1, hδ.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hδcap₂ : δ ∈ Ioc 0 cap₂ :=
    ⟨hδ.1, hδ.2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hδcap₃ : δ ∈ Ioc 0 cap₃ :=
    ⟨hδ.1, hδ.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hδ₁' : δ ∈ Ioc 0 δ₁ := ⟨hδ.1, hδ.2.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hδ₂' : δ ∈ Ioc 0 δ₂ := ⟨hδ.1, hδ.2.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))⟩
  obtain ⟨μ₀, hμ₀, hsp⟩ := hspace δ hδ₂'
  refine graphJoinShiftedSolves_of_identity hp e (hbase δ hδ₁') hgeom hμ₀ (hα ▸ hsp)
    (hyperboloidRadiusOf_lt hS₀ hS (levelRadius_mem hl hk hlk').2) hP hP' hM (fun n ↦ ?_) hsolve
  rw [← hα]
  exact (hid δ hδcap₃ (fb δ) (htrial δ hδcap₂) n).congr
    (hyperboloidRadius_level_le hl hlow hlk hlk')
    fun y hy ↦ hyperboloidGraph_eventuallyEq_trial hl hK hk hlk' (hseed δ hδcap₁) hy

end JoinedParams

end NLW
