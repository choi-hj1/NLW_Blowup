module

public import NLW.Acoustic.SeedInnerData
public import NLW.Acoustic.SeedInnerFinalSeed
public import NLW.Acoustic.SeedInnerFinalTransition
public import NLW.Acoustic.OuterFinalGraph
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The inner part of the outer comparison with its graphs and budgets

Sections 4.2, 6.1, 6.2 and 6.3. For an actual inward history with its traces, a layer on a
logarithmic interval and the seed with this layer there are the graphs of (4.8), with their
positions, for which `OuterExactInnerData` holds. The signs and sizes `DampingBudget` follow from
`exists_seedInnerFinal_transition` in the transition, and from `exists_seedInnerFinal_seed_close`
and `exists_seedInnerFinal_budget_tapered` for the seed. The smallness of the words of the field in
the ball is a hypothesis, as are the other conditions of `exists_seedInnerFinal_data`. -/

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

/-- Sections 4.2, 6.1, 6.2 and 6.3: the inner part of the outer comparison for the actual objects.
Order of the choices: a numerical `Λ₀`; the net of caps, `N ≥ 56033280`, `Λ ≥ Λ₀` and the order `m`;
the least exponent `q₀`; an admissible extension `η` of the outgoing profile and the bounds `Be` of
the envelopes, `B` and `c > 0` of the traces; the constant `Mg` of the graphs; the number `R₀ ≥ 0`
and the right end `hi ≥ R₀ + 2 X + 3`, `X = 2 |B 0| + 1`; the constants `C₁`, `Cr` and the lower
bound `μ₁`; the exponent `q ≥ q₀`; the positions `0 < M₁ < M₁'` of the interior taper of the layer
and of the first graph; a number `C₀` and the accuracies `N₁` and `N₃`. Then follow a history `H`
with `L₀ > 0` and `d ≥ 60`, its traces `T` with these bounds, with a gap at most `D`, `9 < M₁ / D`,
and with an inward residual of order `m' ≥ N₁ + 2 (2 m + 7) + 5`; a logarithmic interval of length
`M > M₁'` with the right end `hi` on which the moving graphs satisfy `Small`; and an expansion `w`
with residual of order `J' ≥ m' - 2`, `J' ≥ 1`.

This gives corrections `e` of the graphs, for which `e` and `ε² ∂_s e` are at most `ε⁻¹` over the
sphere for `left + 1 < r < hi - 1` and small `ε`, and a threshold for `ε`, uniform in the odd
exponent. Below it let `ε J` be the radius of the sphere, let `Hs` be linked to the correction of
the traces, let the radial background `g` be smooth, even, a solution of the radial equation and
normalized at `κ = 1`, and let `R` be a field in the ball. Put `low = seedFixedPointLow M₁ C₀ ε`.
The hypotheses on the field, over the sphere, are:

* for `low < κ ≤ 2` it is of class `C^(4 m + 20)` in the variables of the section, and its words
  through this order, with the rotations divided by `J`, are at most `ε^N₃`;
* for `low < κ ≤ K` it is of class `C²`, and its words through order two, with the rotations divided
  by the radius of the sphere, are at most `ε^5`.

Then there is a smooth periodic height, equal to the graph height with the correction `e` for
`ε² (left + 5 / 2) ≤ s ≤ 3 / 2`, with the positions `OuterExactGraphPlacement`, whose nonempty
tangential words in the parameter `r` through order `4 m + 20` are at most one for
`left + 5 / 2 < r < hi - 5 / 2`. For every `R₁` with `R₀ ≤ R₁ ≤ hi - 3`, every bound `Ab ≥ 1` and
every gap with `ε^q ≤ gap ≤ ε²` the structure `OuterExactInnerData` holds, with the constants
`1 / (2 C)`, `4 C`, `C = seedInnerFinalConst`, of the budgets. -/
theorem exists_seedInnerFinal_data : ∃ Λ₀ ≥ (1 : ℝ), ∀ {n : ℕ} {pole : Fin n → UnitSphere} {ρ : Fin n → Space → UnitSphere},
    OuterExactNet pole ρ → ∀ {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ}, 56033280 ≤ N → Λ₀ ≤ Λ → ∀ m : ℕ, ∃ q₀ : ℕ,
    ∀ {η : ℝ} (hη : 0 < η), OuterGlobalCapAdmissible N Λ η → ∀ {Be : ℕ → ℝ}, (∀ j, 0 ≤ Be j) →
    ∀ (B : ℕ → ℝ) {c : ℝ}, 0 < c → ∃ Mg ≥ (0 : ℝ), ∀ {R₀ hi : ℝ}, 0 ≤ R₀ → R₀ + 2 * (2 * |B 0| + 1) + 3 ≤ hi →
    ∃ C₁ ≥ (0 : ℝ), ∃ Cr ≥ (0 : ℝ), ∃ μ₁ > (0 : ℝ), μ₁ ≤ 1 / 4 ∧ ∀ q ≥ q₀, ∀ {M₁ M₁' : ℝ}, 0 < M₁ → M₁ < M₁' →
    ∀ (C₀ : ℝ) (N₁ N₃ : ℕ), ∀ {aStar d : ℝ} {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r), 60 ≤ d →
      0 < seedTaperEll N Λ aStar → H.HasTraces Be → ∀ {T : SeedTaperTraces H.family.atlas}, T.inward = H.potential →
      T.outgoing = H.family.outgoing → T.SeedInnerBounds B c → ∀ {D : ℝ}, 0 < D →
      (∀ k, ∀ q ∈ H.family.atlas.dom k, T.gap k q ≤ D) → 9 < M₁ / D → ∀ {m' : ℕ}, N₁ + 2 * (2 * m + 8 - 1) + 5 ≤ m' →
      OuterChartInwardResidual T (seedTaperEll N Λ aStar) m' → ∀ {M ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1}
      (hs : T.Small M hi ε₀ hM hhi hε₀), 0 < ε₀ → M₁' < M →
      ∀ {w : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀} → Lift → ℝ}
      (hw : (H.family.atlas.layer M hi ε₀ hM hhi hε₀).Good w) {J' : ℕ}, 1 ≤ J' → m' ≤ J' + 2 →
    let A := H.family.atlas.layer M hi ε₀ hM hhi hε₀
    (∃ G, A.Good G ∧ ∀ k, ∀ q ∈ A.dom k, hs.coeff.res w k q = A.eps (A.base k) ^ J' * G k q) →
    ∃ e : {u : H.Index // H.family.atlas.eps u ≤ ε₀} → Phys → ℝ, (∀ i, ContDiff ℝ ∞ (e i) ∧ AcousticPhysicalPeriodic (e i)) ∧
    (∃ ε₁ > (0 : ℝ), ∀ i, i.1.eps ≤ ε₁ → ∀ r ∈ Ioo (A.left i + 1) (hi - 1), ∀ (θ : Angles) (y : UnitSphere),
      |e i (i.1.eps ^ 2 * r, θ, (y : Space))| ≤ (i.1.eps)⁻¹ ∧
        |i.1.eps ^ 2 * fderiv ℝ (e i) (i.1.eps ^ 2 * r, θ, (y : Space)) (1, (0, 0), 0)| ≤ (i.1.eps)⁻¹) ∧
    ∃ ε₁ > (0 : ℝ), ∀ i, i.1.eps ≤ ε₁ → ∀ {Hs : Angles × Space → ℝ}, ContDiff ℝ ∞ Hs →
      AcousticPhysicalPeriodic (fun z : Phys ↦ Hs z.2) → SeedTaperHistory.OuterExactQuietLink T i.1 Hs →
      ∀ {J : ℝ}, i.1.eps * J = i.1.radius →
      let ε := i.1.eps
      let L := ε ^ 2 * seedTaperEll N Λ aStar
      let a := -(M₁' * Real.log (1 / ε))
      ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → Function.Even g → (∀ x ≠ 0, HasDerivAt (deriv g) (radialField i.1.alpha x (deriv g x)) x) →
      g (radialXi i.1.alpha L 1) = radialXi i.1.alpha L 1 → ∀ {R : Slow → ℝ},
      let f : Phys → ℝ := fun z ↦ R (dampingBallMap i.1.alpha L z)
      (∀ κ : ℝ, seedFixedPointLow M₁ C₀ ε < κ → κ ≤ 2 → ∀ (θ : Angles) (y : UnitSphere),
        ContDiffAt ℝ (4 * m + 20 : ℕ) f (κ, (θ, (y : Space))) ∧ ∀ v : List MixedLetter, v.length ≤ 4 * m + 20 →
          |dampingAmbientWord J f v (κ, (θ, (y : Space)))| ≤ ε ^ N₃) →
      (∀ κ : ℝ, seedFixedPointLow M₁ C₀ ε < κ → κ ≤ radialCut ε → ∀ (θ : Angles) (y : UnitSphere),
        ContDiffAt ℝ 2 f (κ, (θ, (y : Space))) ∧ ∀ v : List MixedLetter, v.length ≤ 2 →
          |dampingAmbientWord i.1.radius f v (κ, (θ, (y : Space)))| ≤ ε ^ 5) →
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
            (4 * seedInnerFinalConst) Ab J (outerGlobalClock N) (H.seedInnerSeed hs hw M₁ i.1 g R) height
              (H.seedInnerReference hs hw i) a (1 + ε ^ 2 * (T.shift - a - 6 * Mg - 7)) gap μ₁ μ₁ Cr := by
  obtain ⟨Λ₀, hΛ₀, hseed⟩ := SeedTaperHistory.exists_seedInnerFinal_budget_tapered
  refine ⟨Λ₀, hΛ₀, fun {n pole ρ} hnet {N Λ hN hΛ} hN' hΛ' m ↦ ?_⟩
  have hN₁ : 1 ≤ N := le_trans (by norm_num) hN'
  obtain ⟨q₀, hdata⟩ := exists_seedInner_innerData_words hnet hN₁ m
  refine ⟨q₀, fun {η} hη hadm {Be} hBe B {c} hc ↦ ?_⟩
  obtain ⟨Mg, hMg, hplace⟩ := SeedTaperHistory.exists_outerFinal_placement hN₁ (by omega : 0 < Λ) hη hadm hBe B
  refine ⟨Mg, hMg, fun {R₀ hi} hR₀ hhi' ↦ ?_⟩
  have hB₀ := abs_nonneg (B 0)
  have hhi₃ : 3 < hi := by linarith only [hhi', hR₀, hB₀]
  obtain ⟨C₁, hC₁, Cr, hCr, μ₁, hμ, hμ₁, hdata⟩ := hdata B hc hhi₃
  refine ⟨C₁, hC₁, Cr, hCr, μ₁, hμ, hμ₁, fun q hq M₁ M₁' hM₁ hM₁' C₀ N₁ N₃ ↦ ?_⟩
  intro aStar d r H hd hℓ hBt T hT hTo hB D hD hΓ hMD m' hm' hin M ε₀ hM hhi hε₀ hs hpos hMM w hw J' hJ'₁ hJ' A hres
  have hM₁₀ : 0 < M₁' := hM₁.trans hM₁'
  obtain ⟨e, hes, heb, hdata⟩ := hdata q hq hM₁ hM₁' C₀ N₁ N₃ H hℓ hT hTo hB hm' hin hs hpos hMM hw hJ'₁ hJ' hres
  refine ⟨e, hes, heb, ?_⟩
  obtain ⟨e₁, he₁, hdata⟩ := hdata hη
  obtain ⟨e₂, he₂, hplace⟩ := hplace R₀ C₀ hM₁ hM₁' hhi₃ H hBt hB (hM := hM) (hhi := hhi) (hε₀ := hε₀) hMM hes heb
  obtain ⟨e₃, he₃, htrans⟩ := H.exists_seedInnerFinal_transition hN' hd hℓ hTo hc hB hs hw hR₀ hhi' hM₁₀ hMM hη heb
  obtain ⟨e₄, he₄, hclose⟩ := H.exists_seedInnerFinal_seed_close hs hw hℓ hD hM₁ hΓ hhi₃ hpos hMD
  obtain ⟨e₅, he₅, hseed⟩ := hseed H hN' hΛ' hd hℓ
  have hMd : 0 < M - M₁' := sub_pos.mpr hMM
  -- The logarithm exceeds a given number.
  let l := 2 / (M - M₁') + |C₀| / M₁ + 1
  have hl₁ : 0 ≤ 2 / (M - M₁') := by positivity
  have hl₂ : 0 ≤ |C₀| / M₁ := by positivity
  refine ⟨min (min e₁ e₂) (min (min e₃ (e₄ / 2)) (min (e₅ / 2) (min (Real.exp (-l)) (1 / hi)))), by positivity, ?_⟩
  intro i hi' Hs hHs hHp hlink J hJ ε L a g hg hge hode hg₁ R f hf hf₂
  have k₁ := hi'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have k₂ := hi'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have k₀ := hi'.trans (min_le_right _ _)
  have k₃ := k₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have k₄ := k₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have k₅ := k₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have k₆ := k₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have k₇ := k₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hε : 0 < i.1.eps := i.1.eps_pos
  have hε₁ : i.1.eps ≤ 1 := A.eps_le_one i
  have hε₂ : 0 < i.1.eps ^ 2 := pow_pos hε 2
  have hlog : l ≤ Real.log (i.1.eps)⁻¹ := by
    have := Real.log_le_log hε k₆
    rw [Real.log_exp] at this
    rw [Real.log_inv]
    linarith only [this]
  have hlog₁ : 2 < (M - M₁') * Real.log (i.1.eps)⁻¹ := by
    rw [← div_lt_iff₀' hMd]
    refine lt_of_lt_of_le ?_ hlog
    change _ < 2 / (M - M₁') + |C₀| / M₁ + 1
    linarith only [hl₂]
  have hlog₂ : |C₀| ≤ M₁ * Real.log (i.1.eps)⁻¹ := by
    rw [← div_le_iff₀' hM₁]
    refine le_trans ?_ hlog
    change _ ≤ 2 / (M - M₁') + |C₀| / M₁ + 1
    linarith only [hl₁]
  have hleft : A.left i = -M * Real.log (i.1.eps)⁻¹ - 1 := rfl
  have ha : a = -(M₁' * Real.log (i.1.eps)⁻¹) := by
    change -(M₁' * Real.log (1 / i.1.eps)) = _
    rw [one_div]
  have hala : A.left i + 5 / 2 < a := by
    rw [hleft, ha]
    linarith only [hlog₁]
  -- The height with its positions.
  obtain ⟨height, hh, hhp, heq, hpos'⟩ := hplace i k₂ hHs hHp hlink
  have hεhi : i.1.eps ^ 2 * hi ≤ 1 := by
    have h₁ : i.1.eps * hi ≤ 1 := (le_div_iff₀ hhi).mp k₇
    calc i.1.eps ^ 2 * hi = i.1.eps * (i.1.eps * hi) := by ring
      _ ≤ 1 * 1 := mul_le_mul hε₁ h₁ (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have heq' : ∀ r ∈ Ioo (A.left i + 5 / 2) (hi - 5 / 2), ∀ (θ : Angles) (y : UnitSphere),
      height (i.1.eps ^ 2 * r, θ, (y : Space)) = outerExactGraphHeight i.1.eps T.shift
        (outerGlobalPrimitive (H.packet i.1) i.1.eps η hη) Hs (e i) (i.1.eps ^ 2 * r, θ, (y : Space)) := by
    refine fun r hr θ y ↦ heq _ ⟨mul_le_mul_of_nonneg_left hr.1.le hε₂.le, ?_⟩ θ y
    have h₁ : i.1.eps ^ 2 * r ≤ i.1.eps ^ 2 * hi := mul_le_mul_of_nonneg_left (by linarith only [hr.2]) hε₂.le
    linarith only [h₁, hεhi]
  obtain ⟨hwords, hinner⟩ := hdata i k₁ hlink hJ hh hhp (fun x ↦ (hpos'.height_rate x).ne) heq'
  refine ⟨height, hh, hhp, heq, hpos', hala, hwords, fun {R₁ gap Ab} hR₁ hR₁' hgap hgap' hAb ↦ ?_⟩
  have hgap₀ : 0 ≤ gap := (pow_pos hε q).le.trans hgap
  refine hinner hg hge hode hg₁ hR₀ hR₁ hR₁' hgap (fun κ h₁ h₂ _ θ y ↦ hf κ h₁ (by linarith only [h₂, hε₁]) θ y)
    (fun t ht θ y _ ↦ htrans i k₃ hlink heq' t ht θ y hgap₀ hgap' hAb) fun θ κ hκ y ↦ ?_
  -- The seed above the first graphs.
  have hlow : seedFixedPointLow M₁ C₀ i.1.eps < κ :=
    ((hpos'.height_exact θ y).trans_le (hpos'.height_level θ y)).trans hκ.1
  have hlow₁ : 1 ≤ seedFixedPointLow M₁ C₀ i.1.eps := by
    have h₁ : 0 ≤ M₁ * Real.log (i.1.eps)⁻¹ + C₀ + 1 := by linarith only [hlog₂, neg_abs_le C₀]
    exact le_add_of_nonneg_right (mul_nonneg hε₂.le h₁)
  have hstart : i.1.start < κ := ((H.start_mem i.1).2.trans_le hlow₁).trans hlow
  obtain ⟨h₁, h₂⟩ := hf₂ κ hlow hκ.2 θ y
  obtain ⟨h₃, h₄⟩ := hclose i.1 (k₄.trans_lt (half_lt_self he₄)) hg hge hode hg₁ hstart hκ.2 h₁ h₂
  exact hseed i.1 (k₅.trans_lt (half_lt_self he₅)) hstart hκ.2 h₃ h₄ (half_pos (lt_of_lt_of_le (pow_pos hε q) hgap)).le
    ((half_le_self hgap₀).trans hgap') hAb

end NLW
