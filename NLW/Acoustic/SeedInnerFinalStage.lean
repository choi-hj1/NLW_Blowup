module

public import NLW.Acoustic.SeedInnerFinalData
public import NLW.Acoustic.SeedInnerFinalTrial
public import NLW.Acoustic.SeedStageCore
public import NLW.Acoustic.SeedTaperShrink
public import NLW.Acoustic.FinalAssemblyParams
import NLW.Acoustic.OuterChartDataHistoryResidual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The inner part of the outer comparison from the solver of the seed

Sections 4.2, 6.1, 6.2 and 6.3, for the histories of all lengths of `SeedStageHistories` and for the
fields read from the trial ball of the solver. The residual of the inward potential comes from the
length of the history, and the smallness of the field in the ball from the radius of the trial ball.
What remains are the hypotheses of `exists_seedInnerFinal_stage`: the traces with their bounds, the
layer, and the properties `SeedTheory` of the solver with its readout. -/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Slow" => Angles × Space
local notation "MixedLetter" => AcousticMixedLetter
local notation "Smooth" => joinedSmoothAlgebra (ℝ × ((ℝ × ℝ) × Space))
local notation "Torus" => (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))

/-- Section 3.4, (3.31): for every order `m'` the inward potential of the histories of length `2 s -
2` with `s` large, on a range `ε < η` which depends on `s`, has an inward residual of order `m'` in
the sense of `OuterChartInwardResidual`, for all traces with this inward potential. The lower bound
of `s` depends on `m'` only. It is assumed that `d > 0` and `L₀ > 0`. -/
theorem exists_seedInnerFinal_residual (m' : ℕ) : ∃ s₀ : ℕ, ∀ {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ}
    (Y : SeedStageHistories hN hΛ aStar d), 0 < d → 0 < seedTaperEll N Λ aStar → ∀ s ≥ s₀, ∃ η₀ > (0 : ℝ),
      ∀ (η : ℝ) (hη : 0 < η), η ≤ η₀ → ∀ T : SeedTaperTraces ((Y.level (2 * s - 2)).shrink η hη).family.atlas,
        T.inward = ((Y.level (2 * s - 2)).shrink η hη).potential →
          OuterChartInwardResidual T (seedTaperEll N Λ aStar) m' := by
  refine ⟨max (m' + 2) (inwardCoreResidualStage 0 ((m' : ℝ) + 1) + 1), fun {N Λ hN hΛ aStar d} Y hd hℓ s hs ↦ ?_⟩
  have h₁ : m' + 2 ≤ s := (le_max_left _ _).trans hs
  have h₂ : inwardCoreResidualStage 0 ((m' : ℝ) + 1) + 1 ≤ s := (le_max_right _ _).trans hs
  obtain ⟨η₀, hη₀, h⟩ := (Y.level (2 * s - 2)).exists_outerChartResidualBounds hd hℓ (by omega : 1 ≤ s) rfl
    (a := (m' : ℝ) + 1) (by
      have h₃ : ((m' + 2 : ℕ) : ℝ) ≤ s := Nat.cast_le.mpr h₁
      push_cast at h₃
      linarith only [h₃]) (by omega)
  exact ⟨η₀, hη₀, fun η hη hη' T hT ↦ SeedTaperHistory.outerChart_inwardResidual _ hℓ
    (lt_add_one (m' : ℝ)) (h η hη hη') hT⟩

/-- The seed of the inner comparison in terms of the parameters `q` which belong to the pair `u`. -/
theorem SeedTaperHistory.SeedSourceMatch.seedInnerSeed_eq {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
    {H : SeedTaperHistory hN hΛ aStar d r} {T : SeedTaperTraces H.family.atlas} {M hi ε₀ : ℝ} {hM : 0 < M}
    {hhi : 0 < hi} {hε₀ : ε₀ < 1} {u : H.Index} {q : JoinedParams} (hq : H.SeedSourceMatch u q)
    (hs : T.Small M hi ε₀ hM hhi hε₀) {w : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀} → Lift → ℝ}
    (hw : (H.family.atlas.layer M hi ε₀ hM hhi hε₀).Good w) (M₁ : ℝ) (g : ℝ → ℝ) (R : Slow → ℝ) :
    H.seedInnerSeed hs hw M₁ u g R = dampingSeed q.α q.L q.K q.ε (seedRadialPotential q.α q.L g)
      (seedSourceCover (H.seedSourceSum u (hs.seedSourceLayer hw M₁ u))) R := by
  rw [hq.alpha, hq.scale, hq.cut, hq.eps]
  rfl

open JoinedParams in
/-- Sections 4.2, 6.1, 6.2 and 6.3: the inner part of the outer comparison for the histories of the
stage theorem and for the fields read from the trial ball of the solver of the seed. Order of the
choices: a numerical `Λ₀`; the net of caps, `N ≥ 56033280`, `Λ ≥ Λ₀` and the order `m`; the
exponents `q₀` and `cf`; an admissible extension `η` of the outgoing profile and the bounds `Be`,
`B`, `c > 0`; the constant `Mg`; `R₀ ≥ 0` and the right end `hi ≥ R₀ + 2 X + 3`, `X = 2 |B 0| + 1`;
the constants `C₁`, `Cr` and `μ₁`; the exponent `q ≥ q₀` and the positions `0 < M₁ < M₁'`; the
accuracies `N₁` and `N₃`; and then a number `s₀`. For the histories `Y` of all lengths with `L₀ > 0`
and `d ≥ 60`, for every `s ≥ s₀` there is a range `η₀` such that the following holds for the history
`H` of length `2 s - 2` on every range `ε < η'` with `η' ≤ η₀`.

Let `T` be traces of `H` with these bounds, with a gap at most `D` and `9 < M₁ / D`, let `C₀ ≥ 0`,
and let a logarithmic interval of length `M > M₁'` with the right end `hi` and an expansion `w` with
residual of order `J' ≥ s₀`, `J' ≥ 1`, be given. There are corrections `e` of the graphs with the
bounds `ε⁻¹` of `exists_seedInnerFinal_data`, and a threshold for `ε`. Below it let `Hs` be linked
to the correction of the traces, `ε J` the radius of the sphere, `p` the parameters which belong to
`i`, and `g` a normalized radial background. Let the hypotheses `SeedTheory` of the solver hold with
an order at least `4 m + 23` and with the radius `ε ^ Br`, `cf + N₃ ≤ Br`, of the trial ball, and
let `rd` be a readout of class `C^(4 m + 20)` which is bounded through order two and has the values
of the smooth fields above the height `seedFixedPointLow M₁ C₀ ε`. Then for every field `φ` read
from the trial ball the conclusion of `exists_seedInnerFinal_data` holds with `R = φ`: a height with
its positions, and `OuterExactInnerData` for all admissible `R₁`, `gap` and `Ab`. -/
theorem exists_seedInnerFinal_stage : ∃ Λ₀ ≥ (1 : ℝ), ∀ {n : ℕ} {pole : Fin n → UnitSphere} {ρ : Fin n → Space → UnitSphere},
    OuterExactNet pole ρ → ∀ {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ}, 56033280 ≤ N → Λ₀ ≤ Λ → ∀ m : ℕ, ∃ q₀ cf : ℕ,
    ∀ {η : ℝ} (hη : 0 < η), OuterGlobalCapAdmissible N Λ η → ∀ {Be : ℕ → ℝ}, (∀ j, 0 ≤ Be j) →
    ∀ (B : ℕ → ℝ) {c : ℝ}, 0 < c → ∃ Mg ≥ (0 : ℝ), ∀ {R₀ hi : ℝ}, 0 ≤ R₀ → R₀ + 2 * (2 * |B 0| + 1) + 3 ≤ hi →
    ∃ C₁ ≥ (0 : ℝ), ∃ Cr ≥ (0 : ℝ), ∃ μ₁ > (0 : ℝ), μ₁ ≤ 1 / 4 ∧ ∀ q ≥ q₀, ∀ {M₁ M₁' : ℝ}, 0 < M₁ → M₁ < M₁' →
    ∀ N₁ N₃ : ℕ, ∃ s₀ : ℕ, ∀ {aStar d : ℝ} (Y : SeedStageHistories hN hΛ aStar d), 60 ≤ d →
      0 < seedTaperEll N Λ aStar → ∀ s ≥ s₀, ∃ η₀ > (0 : ℝ), ∀ (η' : ℝ) (hη' : 0 < η'), η' ≤ η₀ →
      ∀ H : SeedTaperHistory hN hΛ aStar d (2 * s - 2), H = (Y.level (2 * s - 2)).shrink η' hη' → H.HasTraces Be →
      ∀ {T : SeedTaperTraces H.family.atlas}, T.inward = H.potential → T.outgoing = H.family.outgoing →
      T.SeedInnerBounds B c → ∀ {D : ℝ}, 0 < D → (∀ k, ∀ q ∈ H.family.atlas.dom k, T.gap k q ≤ D) → 9 < M₁ / D →
      ∀ {C₀ : ℝ}, 0 ≤ C₀ → ∀ {M ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1}
      (hs : T.Small M hi ε₀ hM hhi hε₀), 0 < ε₀ → M₁' < M →
      ∀ {w : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀} → Lift → ℝ}
      (hw : (H.family.atlas.layer M hi ε₀ hM hhi hε₀).Good w) {J' : ℕ}, 1 ≤ J' → s₀ ≤ J' →
    let A := H.family.atlas.layer M hi ε₀ hM hhi hε₀
    (∃ G, A.Good G ∧ ∀ k, ∀ q ∈ A.dom k, hs.coeff.res w k q = A.eps (A.base k) ^ J' * G k q) →
    ∃ e : {u : H.Index // H.family.atlas.eps u ≤ ε₀} → Phys → ℝ, (∀ i, ContDiff ℝ ∞ (e i) ∧ AcousticPhysicalPeriodic (e i)) ∧
    (∃ ε₁ > (0 : ℝ), ∀ i, i.1.eps ≤ ε₁ → ∀ r ∈ Ioo (A.left i + 1) (hi - 1), ∀ (θ : Angles) (y : UnitSphere),
      |e i (i.1.eps ^ 2 * r, θ, (y : Space))| ≤ (i.1.eps)⁻¹ ∧
        |i.1.eps ^ 2 * fderiv ℝ (e i) (i.1.eps ^ 2 * r, θ, (y : Space)) (1, (0, 0), 0)| ≤ (i.1.eps)⁻¹) ∧
    ∃ ε₁ > (0 : ℝ), ∀ i, i.1.eps ≤ ε₁ → ∀ {Hs : Angles × Space → ℝ}, ContDiff ℝ ∞ Hs →
      AcousticPhysicalPeriodic (fun z : Phys ↦ Hs z.2) → SeedTaperHistory.OuterExactQuietLink T i.1 Hs →
      ∀ {J : ℝ}, i.1.eps * J = i.1.radius → ∀ p : JoinedParams, H.SeedSourceMatch i.1 p →
      ∀ {g : ℝ → ℝ}, FinalAssemblyRadial p.α p.L p.K g → ∀ {Br : ℕ}, cf + N₃ ≤ Br →
      ∀ {P₁ : Smooth} {m₂ mid c₂ : ℕ} {y₀ : UnitSphere}
        {Ev Ed : p.FieldSlots m₂ (some y₀) → p.Field 32 (some y₀) →L[ℝ] p.SourceSlots 0 (some y₀)}
        {src chirp : p.SupSource m₂ y₀} {cap t t' d' b : ℝ}
        (h : SeedTheory p P₁ m₂ mid c₂ y₀ Ev Ed src chirp (p.ε ^ Br) cap t t' d' b), 4 * m + 23 ≤ m₂ →
      ∀ {rd : p.FieldSlots mid (some y₀) →ₗ[ℝ] (Torus × Space → ℝ)},
        (∀ v : p.fieldSpace, ∀ z : Slow, ‖z.2‖ ≤ Real.sinh (radialXi p.α p.L (seedFixedPointLow M₁ C₀ i.1.eps)) →
          graphTrialSeedLift (rd (h.solver.mid (p.fieldJet m₂ (some y₀) v))) z = (p.readBall v.1 : Slow → ℝ) z) →
        (∀ v, ContDiff ℝ (4 * m + 20 : ℕ) (graphTrialSeedLift (rd v))) →
        (∃ C : ℝ, ∀ v, ∀ i ≤ 2, ∀ z : Slow, ‖iteratedFDeriv ℝ i (graphTrialSeedLift (rd v)) z‖ ≤ C * ‖v‖) →
      ∀ φ ∈ dampingTrialFields h.solver rd,
      let ε := i.1.eps
      let L := ε ^ 2 * seedTaperEll N Λ aStar
      let a := -(M₁' * Real.log (1 / ε))
      ∃ height : Phys → ℝ, ContDiff ℝ ∞ height ∧ AcousticPhysicalPeriodic height ∧
        (∀ t ∈ Icc (ε ^ 2 * (A.left i + 5 / 2)) (3 / 2), ∀ (θ : Angles) (y : UnitSphere),
          height (t, θ, (y : Space)) = outerExactGraphHeight ε T.shift
            (outerGlobalPrimitive (H.packet i.1) ε η hη) Hs (e i) (t, θ, (y : Space))) ∧
        OuterExactGraphPlacement ε (radialCut ε) (seedFixedPointLow M₁ C₀ ε) R₀ height a (a + 8 * Mg + 8) (ε ^ 2 * a)
          (ε ^ 2 * (a + 1)) (ε ^ 2 * (a + 2)) (ε ^ 2 * (a + 4 * Mg + 5))
            (1 + ε ^ 2 * (T.shift - a - 6 * Mg - 7)) (1 + ε ^ 2 * (T.shift - a - 2 * Mg - 4)) ∧
        A.left i + 5 / 2 < a ∧
        (∀ r ∈ Ioo (A.left i + 5 / 2) (hi - 5 / 2), ∀ (θ : Angles) (y : UnitSphere) (v : List MixedLetter),
          OuterExactTangential v → 0 < v.length → v.length ≤ 4 * m + 20 →
            |dampingAmbientWord J (outerExactTransitionHeight ε height) v (r, (θ, (y : Space)))| ≤ 1) ∧
        ∀ {R₁ gap Ab : ℝ}, R₀ ≤ R₁ → R₁ ≤ hi - 3 → ε ^ q ≤ gap → gap ≤ ε ^ 2 → 1 ≤ Ab →
          OuterExactInnerData pole ρ m q N₁ N₃ C₁ μ₁ M₁' R₀ R₁ 1 ε i.1.alpha L (radialCut ε) (1 / (2 * seedInnerFinalConst))
            (4 * seedInnerFinalConst) Ab J (outerGlobalClock N) (H.seedInnerSeed hs hw M₁ i.1 g φ) height
              (H.seedInnerReference hs hw i) a (1 + ε ^ 2 * (T.shift - a - 6 * Mg - 7)) gap μ₁ μ₁ Cr := by
  obtain ⟨Λ₀, hΛ₀, hdata⟩ := exists_seedInnerFinal_data
  refine ⟨Λ₀, hΛ₀, fun {n pole ρ} hnet {N Λ hN hΛ} hN' hΛ' m ↦ ?_⟩
  obtain ⟨q₀, hdata⟩ := hdata hnet (hN := hN) (hΛ := hΛ) hN' hΛ' m
  obtain ⟨cf, htrial⟩ := exists_seedInnerFinal_trial (4 * m + 20) (by omega)
  refine ⟨q₀, cf, fun {η} hη hadm {Be} hBe B {c} hc ↦ ?_⟩
  obtain ⟨Mg, hMg, hdata⟩ := hdata hη hadm hBe B hc
  refine ⟨Mg, hMg, fun {R₀ hi} hR₀ hhi' ↦ ?_⟩
  obtain ⟨C₁, hC₁, Cr, hCr, μ₁, hμ, hμ₁, hdata⟩ := hdata hR₀ hhi'
  refine ⟨C₁, hC₁, Cr, hCr, μ₁, hμ, hμ₁, fun q hq M₁ M₁' hM₁ hM₁' N₁ N₃ ↦ ?_⟩
  obtain ⟨s₁, hres⟩ := exists_seedInnerFinal_residual (N₁ + 2 * (2 * m + 8 - 1) + 5)
  refine ⟨max s₁ (N₁ + 2 * (2 * m + 8 - 1) + 5), fun {aStar d} Y hd hℓ s hs₀ ↦ ?_⟩
  obtain ⟨η₀, hη₀, hres⟩ := hres Y (by linarith only [hd]) hℓ s ((le_max_left _ _).trans hs₀)
  refine ⟨η₀, hη₀, fun η' hη' hηη H hH ↦ ?_⟩
  subst hH
  intro hBt T hT hTo hB D hD hΓ hMD C₀ hC₀ M ε₀ hM hhi hε₀ hs hpos hMM w hw J' hJ₁ hJ' A hresw
  obtain ⟨e, hes, heb, ε₁, hε₁, h⟩ := hdata q hq hM₁ hM₁' C₀ N₁ N₃ _ hd hℓ hBt hT hTo hB hD hΓ hMD le_rfl
    (hres η' hη' hηη T hT) hs hpos hMM hw hJ₁ (((le_max_right _ _).trans hJ').trans (Nat.le_add_right _ _)) hresw
  obtain ⟨δ, hδ, htrial⟩ := htrial (hN := hN) (hΛ := hΛ) hℓ hM₁.le hC₀
  refine ⟨e, hes, heb, min ε₁ (δ / 2), lt_min hε₁ (half_pos hδ), ?_⟩
  intro i hi' Hs hHs hHp hlink J hJ p hp g hg Br hBr P₁ m₂ mid c₂ y₀ Ev Ed src chirp cap t t' d' b hS hm rd hval hreg hbd φ hφ
  obtain ⟨h₁, h₂⟩ := htrial _ i.1 ((hi'.trans (min_le_right _ _)).trans_lt (half_lt_self hδ)) p hp (n := N₃) hBr hS
    (by omega) hval hreg hbd φ hφ
  have hode := hg.ode
  have hnorm := hg.normalized
  rw [hp.alpha] at hode hnorm
  rw [hp.scale] at hnorm
  exact h i (hi'.trans (min_le_left _ _)) hHs hHp hlink hJ hg.smooth hg.even hode hnorm (h₁ hJ) h₂

end NLW
