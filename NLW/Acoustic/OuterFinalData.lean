module

public import NLW.Acoustic.OuterFinalPieces
public import NLW.Acoustic.OuterFinalSigns
public import NLW.Acoustic.OuterFinalExport
import NLW.Acoustic.OuterFinalComparison
import NLW.Acoustic.OuterFinalRate
import NLW.Acoustic.OuterDampingRadius
import NLW.Acoustic.SeedTaperFamily
import NLW.Scalar.RoundedExponentPowerBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The comparison data for the actual histories

Section 6.3 and the limit `δ → 0` in Corollary 6.4. For an actual inward history with its traces and
a transition layer, the comparison data `DampingLaterComparisonData` of the exact undamped phase and
the closeness of every exact undamped graph to the references. The constants are chosen before the
accuracies, and these before the length of the history.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Cover" => Angles × ℝ × Space
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "MixedLetter" => AcousticMixedLetter

/-- Numbers which are small together. -/
private theorem exists_threshold {P : ℝ → Prop} (h : ∀ᶠ ε : ℝ in 𝓝[>] 0, P ε) : ∃ δ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ δ → P ε := by
  obtain ⟨δ, hδ, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  have hδ₀ : (0 : ℝ) < δ := hδ
  exact ⟨δ / 2, half_pos hδ₀, fun ε hε hle ↦ h ⟨hε, hle.trans_lt (half_lt_self hδ₀)⟩⟩

/-- **The comparison data of the exact undamped phase for the actual histories, with the closeness to the references.**

The order of the constants: `N ≥ 56033280` and `Λ`; the bound `η₀` of the extension of the outgoing profile; `ℓ > 0`, the net of caps, the order `m` of the comparison, the order `mc ≥ 4 m + 27` of the control and the constant `K` of the outgoing solutions, the
bounds `Be` of the envelopes, `B`, `c > 0` of the traces and the constant `c₀` of the graphs; a lower bound `Rm` for `R₀ = n + 2`; every larger `R₀` and every right end `hi ≥ R₀ + 4` of the
logarithmic interval; the start `1 ≤ Rs < R₀` and the constant `C₀` of the slow solution; the constants `C₁`, `q₁`, `q` of the references; the constant `Λo` of the overlaps, `M₁` and `R₁ > R₀`; `C₂` and the least exponent `p₀`; the exponent `p ≥ p₀` and the accuracies
`N₁`, `N₂`, `N₃`; and then the accuracy `A₀` of the overlaps and the order `A₁` of the residuals. None of these depends on the length of the history.

Then follow a history with `d ≥ 600`, its traces with the stated bounds and an inward residual of order `m' ≥ A₁`; a layer with right end `hi`, residual of order at least `m' - 2` and exact outgoing solutions with the constant `K`; the family `I` of outgoing data;
`η`; and the bound for `ε`. For every index `u` with smaller `ε`, every height equal to the graph height on `0 < s < 3 / 2`, and every slow solution on `[ε² Rs, 3 / 2 + ε²]` with bounds through order `4 m + 22` over the directions `outerFinalWide`,
there are references `OuterFinalRefs` of order `4 m + 20`. Two properties of these references are hypotheses, which `exists_outerFinal_overlap` and
`exists_outerSlowStart_handover` prove and `exists_outerFinal_layer` puts in: `OuterExactOverlapData` with accuracy `ε ^ A₀` on the overlaps, and the closeness of the slow reference to the transition reference of the layer at `s = ε² R₀` in the words
through order `4 m + 20`, up to `ε ^ (N₃ + 1)`. Then for every placement `OuterExactGraphPlacement` of the graphs and inner data `OuterExactInnerData` with a gap at most `ε²` and with the residual exponent at least `max N₁ (4 (p + 1) + 40)`
there are comparison data `DampingLaterComparisonData` with this height and this transition
reference, whose `a`, `s₀` and `low₁` are the given ones. If moreover the correction `e` for `r < 0`
is bounded by `ε⁻¹`, the height is the graph height from the first graph on, and its tangential
words of length one and two are at most
`ε ^ (-(p + 1))` through the transition, then every graph with two derivatives which is close to the data, `DampingComparisonData.Close`, satisfies `OuterFinalClose` with respect to the references. -/
theorem exists_outerFinal_data {N Λ : ℕ} (hN' : 56033280 ≤ N) {hN : 0 < N} {hΛ : 4 ≤ Λ} : ∃ η₀ > (0 : ℝ),
    ∀ {aStar : ℝ}, 0 < seedTaperEll N Λ aStar → ∀ {n₀ : ℕ} {pole : Fin n₀ → UnitSphere} {ρ : Fin n₀ → Space → UnitSphere}, OuterExactNet pole ρ →
    ∀ (m : ℕ) {mc : ℕ}, 4 * m + 27 ≤ mc → ∀ {K : ℝ}, 0 ≤ K → ∀ {Be : ℕ → ℝ}, (∀ j, 0 ≤ Be j) → ∀ (B : ℕ → ℝ) {c : ℝ}, 0 < c → ∀ c₀ : ℝ,
    ∃ Rm ≥ (1 : ℝ), ∀ n, Rm ≤ outerChartStart n → ∀ {hi : ℝ}, outerChartStart n + 4 ≤ hi → ∀ {Rs C₀ : ℝ}, 0 ≤ C₀ → 1 ≤ Rs →
      Rs < outerChartStart n → ∃ C₁ ≥ (0 : ℝ), ∃ q₁ q : ℕ, q₁ + 1 ≤ q ∧ 3 * (4 * m + 20) + 7 ≤ q ∧
      ∀ {Λo : ℝ}, 0 ≤ Λo → ∀ (M₁ : ℝ) {R₁ : ℝ}, outerChartStart n < R₁ →
      ∃ C₂ > (0 : ℝ), ∃ p₀ : ℕ, ∀ p ≥ p₀, ∀ N₁ N₂ N₃ : ℕ, ∃ A₀ A₁ : ℕ,
      ∀ {d : ℝ} {r : ℕ} {H : SeedTaperHistory hN hΛ aStar d r}, 600 ≤ d → H.HasTraces Be → ∀ {T : SeedTaperTraces H.family.atlas},
      T.inward = H.potential → T.outgoing = H.family.outgoing → H.OuterChartShiftLE T.shift → T.shift = c₀ → H.OuterExactQuietTraces T 0 →
      T.SeedInnerBounds B c → ∀ {m' : ℕ}, A₁ ≤ m' → OuterChartInwardResidual T (seedTaperEll N Λ aStar) m' →
      ∀ {J₀ : ℕ} (D : OuterChartLayer T J₀ n), D.hi = hi → m' ≤ J₀ + 2 →
      OuterChartLayerMatchedInput N Λ (outerChartPacketEnvelope H.family) H.outerChartMean H.outerChartIndex H.outerChartRadiusOf
        (seedTaperEll N Λ aStar) mc K D → ∃ ε₂ > (0 : ℝ), ∃ I : H.OuterChartPackets → OuterChartInput,
      OuterChartLayerInput H.family.atlas (outerChartPacketEnvelope H.family) H.outerChartMean H.outerChartIndex H.outerChartRadiusOf
        (seedTaperEll N Λ aStar) ε₂ I ∧ ∀ {η : ℝ} (hη : 0 < η), η ≤ η₀ → ∃ ε₁ > (0 : ℝ), ∀ (u : H.Index) (hu : H.family.atlas.eps u ≤ D.ε₀),
      u.eps ≤ ε₁ → ∀ {J : ℝ} {Hs : Angles × Space → ℝ} {e height : Phys → ℝ}, u.eps * J = u.radius → ContDiff ℝ ∞ Hs →
      AcousticPhysicalPeriodic (fun z : Phys ↦ Hs z.2) → SeedTaperHistory.OuterExactQuietLink T u Hs → ContDiff ℝ ∞ e → AcousticPhysicalPeriodic e →
      ContDiff ℝ ∞ height → AcousticPhysicalPeriodic height → (∀ x, fderiv ℝ height x (1, (0, 0), 0) < 0) →
      (∀ t ∈ Ioo (0 : ℝ) (3 / 2), ∀ (θ : Angles) (y : UnitSphere), height (t, (θ, (y : Space))) =
        outerExactGraphHeight u.eps T.shift (outerGlobalPrimitive (H.packet u) u.eps η hη) Hs e (t, (θ, (y : Space)))) →
      ∀ {Γ : ℝ} {k : ℕ} {Ds : Set UnitSphere} {Ri Gi : Space → ℝ} {V P : ℝ × Space → ℝ},
      OuterSlowSolution u.eps T.shift (seedTaperEll N Λ aStar) u.radius (u.eps ^ 2 * Rs) (3 / 2 + u.eps ^ 2) k Ds Ri Gi V P →
      OuterSlowBounds u.eps Γ T.shift C₀ Rs u.radius (u.eps ^ 2 * Rs) (3 / 2 + u.eps ^ 2) (4 * m + 22) Ds V P →
      4 * m + 23 ≤ k → IsOpen Ds → (H.packet u).outerFinalWide ⊆ Ds →
      (∀ y ∈ (H.packet u).outerFinalWide, |Gi (y : Space)| ≤ (u.eps ^ (3 * (4 * m + 22)))⁻¹) →
      ∃ (Gs : Phys → ℝ) (Gl : Fin (H.packet u).count → Phys → ℝ),
        H.OuterFinalRefs D I (seedTaperEll N Λ aStar) K C₁ Rs C₀ Γ mc (4 * m + 20) q₁ u J height Gs Gl ∧
        (∀ κ, roundSlowPacketTime u.eps T.shift κ ∈ Ioo (u.eps ^ 2 * Rs) (3 / 2 + u.eps ^ 2) → ∀ y ∈ (H.packet u).outerFinalWide,
          ∀ᶠ x : ℝ × Space in 𝓝 (κ, (y : Space)), Gs (x.1, (0, x.2)) = P (roundSlowPacketTime u.eps T.shift x.1, x.2)) ∧
        ((∀ (i : (H.packet u).OuterFinalIndex) (y : UnitSphere),
          (y : Space) ∈ tsupport (outerExactPartition (u.eps * J) (d / 6) (H.packet u).outerFinalCenter (some i)) →
          (y : Space) ∈ tsupport (outerExactPartition (u.eps * J) (d / 6) (H.packet u).outerFinalCenter none) →
            OuterExactOverlapData u.eps J (u.eps ^ 2 * seedTaperEll N Λ aStar) Λo (u.eps ^ 2 * outerChartStart n) (3 / 2) (u.eps ^ A₀)
              q (4 * m + 22) (outerGlobalClock N) height Gs (Gl i.1) y) →
        (∀ y ∈ (H.packet u).outerFinalWide, ∀ (θ : Angles) (w : List MixedLetter), w.length ≤ 4 * m + 20 →
          ‖dampingAmbientWord J (fun z ↦ H.seedInnerReference D.small D.good ⟨u, hu⟩ z - Gs z) w
            (height (u.eps ^ 2 * outerChartStart n, θ, (y : Space)), (θ, (y : Space)))‖ ≤ u.eps ^ (N₃ + 1)) →
        ∀ {S : Cover → ℝ} {Bo μ₁ Hg low a a₂ t₀ s₀ later start low₁ level gap margin₁ time₁ speed₁ Ab : ℝ} {N₁' : ℕ},
        N₁ ≤ N₁' → 4 * (p + 1) + 40 ≤ N₁' → gap ≤ u.eps ^ 2 → 1 ≤ Ab →
        OuterExactGraphPlacement u.eps (radialCut u.eps) low (outerChartStart n) height a a₂ t₀ s₀ later start low₁ level →
        OuterExactInnerData pole ρ m (p + 1) N₁' N₃ Bo μ₁ M₁ (outerChartStart n) R₁ Hg u.eps u.alpha (u.eps ^ 2 * seedTaperEll N Λ aStar) (radialCut u.eps)
          (1 / (2 * outerChartBudgetConst)) (4 * outerChartBudgetConst) Ab J (outerGlobalClock N) S height (H.seedInnerReference D.small D.good ⟨u, hu⟩) a low₁ gap
            margin₁ time₁ speed₁ →
        ∃ Tc : DampingLaterComparisonData pole ρ m (p + 1) N₁ N₂ N₃ Bo C₂ μ₁ (1 / 12) M₁ (outerChartStart n) R₁ Hg u.eps u.alpha
            (u.eps ^ 2 * seedTaperEll N Λ aStar) (radialCut u.eps) low (1 / (2 * outerChartBudgetConst)) (4 * outerChartBudgetConst) Ab (outerGlobalClock N) S,
          (Tc.J = J ∧ Tc.height = height ∧ Tc.ref₁ = H.seedInnerReference D.small D.good ⟨u, hu⟩ ∧ Tc.a = a ∧ Tc.s₀ = s₀ ∧ Tc.low₁ = low₁) ∧
          ((∀ s, u.eps ^ 2 * a < s → s ≤ u.eps ^ 2 → ∀ (θ : Angles) (y : UnitSphere), |e (s, (θ, (y : Space)))| ≤ (u.eps)⁻¹ ∧
              |u.eps ^ 2 * fderiv ℝ e (s, (θ, (y : Space))) (1, (0, 0), 0)| ≤ (u.eps)⁻¹) →
            (∀ t ∈ Ioo (u.eps ^ 2 * a) (3 / 2), ∀ (θ : Angles) (y : UnitSphere), height (t, (θ, (y : Space))) =
              outerExactGraphHeight u.eps T.shift (outerGlobalPrimitive (H.packet u) u.eps η hη) Hs e (t, (θ, (y : Space)))) →
            (∀ s ∈ Ioo a R₁, ∀ (θ : Angles) (y : UnitSphere) (v : List MixedLetter), OuterExactTangential v → 0 < v.length → v.length ≤ 2 →
              |dampingAmbientWord J (outerExactTransitionHeight u.eps height) v (s, (θ, (y : Space)))| ≤ (u.eps ^ (p + 1))⁻¹) →
            ∀ {U : Phys → ℝ}, ContDiff ℝ 2 U → Tc.toDampingComparisonData.Close U → H.OuterFinalClose D u hu s₀ height Gs Gl U)) := by
  have hNl : 2457600 ≤ N := by omega
  have hC₁₀ := one_le_outerChartBudgetConst
  obtain ⟨ηa, hηa, hadm⟩ := exists_outerGlobalCapAdmissible hNl (by omega : 0 < Λ)
  obtain ⟨ηp, hηp, hpieces⟩ := exists_outerFinal_pieces hN' hΛ
  refine ⟨min ηa ηp, lt_min hηa hηp, ?_⟩
  intro aStar hℓ n₀ pole ρ hnet m mc hmc K hK Be hBe B c hc c₀
  obtain ⟨Rp, hRp, hpieces⟩ := hpieces hnet (M := 4 * m + 18) (m := mc) (by omega) hK
  obtain ⟨Rc, hRc, hsigns⟩ := SeedTaperHistory.exists_outerFinal_chart_signs hNl (hN := hN) (hΛ := hΛ) m (mc := mc) (by omega) hK
  refine ⟨max Rp Rc, hRp.trans (le_max_left _ _), fun n hn {hi} hhi {Rs C₀} hC₀ hRs hRsn ↦ ?_⟩
  obtain ⟨Cc, hCc, Cr, hCr, C₁, hC₁, q₁, pc, hpieces⟩ := hpieces n ((le_max_left _ _).trans hn)
  let q := max (q₁ + 1) (3 * (4 * m + 18 + 2) + 7)
  refine ⟨C₁, hC₁, q₁, q, le_max_left _ _, le_max_right _ _, fun {Λo} hΛo M₁ {R₁} hR₁ ↦ ?_⟩
  obtain ⟨C₂, hC₂, po, hcomp⟩ := eventually_exists_outerFinal_comparison hnet (outerGlobalClock N) m q (Cc := Cc) (R₀ := outerChartStart n) hC₀ hΛo
    (by norm_num : (0 : ℝ) < 1 / 12) (by norm_num) hCr hℓ (two_le_outerChartStart n) M₁ R₁
  refine ⟨C₂, hC₂, max (max po pc) q, fun p hp N₁ N₂ N₃ ↦ ?_⟩
  have hp₁ : po ≤ p := ((le_max_left _ _).trans (le_max_left _ _)).trans hp
  have hp₂ : pc ≤ p := ((le_max_right _ _).trans (le_max_left _ _)).trans hp
  have hp₃ : q ≤ p := (le_max_right _ _).trans hp
  obtain ⟨Hr, Nf, A₀, hcomp⟩ := hcomp p hp₁ N₁ N₂ N₃
  obtain ⟨Nj₁, hpieces⟩ := hpieces hC₀ hRs hRsn c₀ q (le_max_left _ _) (le_max_right _ _) p hp₂ Hr Nf
  obtain ⟨Nj₂, A₁, hsigns⟩ := hsigns n ((le_max_right _ _).trans hn) B hc hi hhi hC₁ q₁ q N₃ ((Nat.le_succ q₁).trans (le_max_left _ _))
  refine ⟨A₀, A₁, ?_⟩
  intro d r H hd hBeH T hin hout hshift hc₀ hq hT m' hm' hres J₀ D hDhi hJ₀ hmatch
  subst hc₀
  obtain ⟨ε₂, hε₂, I, hI, hpieces⟩ := hpieces hd hin hout hshift rfl hq D hmatch
  refine ⟨ε₂, hε₂, I, hI, fun {η} hη hηη ↦ ?_⟩
  have hadm' : OuterGlobalCapAdmissible N Λ η := fun lam hlam hr i κ hκ y φ ↦ hadm lam hlam hr i κ
    (hκ.trans_le (by linarith only [hηη.trans (min_le_left ηa ηp)])) y φ
  obtain ⟨δ₁, hδ₁, hpieces⟩ := hpieces hη (hηη.trans (min_le_right _ _))
  obtain ⟨δ₂, hδ₂, hsigns⟩ := hsigns hℓ hd hin hout hT hm' hres D hDhi hJ₀ hε₂ hI hη
  obtain ⟨δ₃, hδ₃, hrate⟩ := SeedTaperHistory.exists_outerFinal_rate (by omega : 1 ≤ N) (by omega : 0 < Λ) hη hadm' hBe
  obtain ⟨δ₄, hδ₄, hcomp⟩ := exists_threshold hcomp
  obtain ⟨δ₅, hδ₅, hslow⟩ := exists_threshold (eventually_outerFinal_slow_signs T.shift hC₀ hRs)
  obtain ⟨δ₆, hδ₆, hα⟩ := exists_threshold (eventually_roundedOddExponent_le_pow_div_hundred hℓ Nj₁)
  obtain ⟨δ₇, hδ₇, hJN⟩ := exists_threshold (eventually_pow_inv_le_dampingRadius hℓ (max Nj₁ Nj₂))
  have hCb : 0 < outerChartBudgetConst := zero_lt_one.trans_le hC₁₀
  refine ⟨min (min (min δ₁ (δ₂ / 2)) (min δ₃ δ₄)) (min (min δ₅ δ₆) (min δ₇ (3000 * outerChartBudgetConst)⁻¹)), by positivity, ?_⟩
  intro u hu huε J Hs e height hJ hHs hHp hlink he hep hh hhp hrt heq Γ k Ds Ri Gi V P hsol hbd hk hDs hKD hGi
  have k₁ := huε.trans (min_le_left _ _)
  have k₂ := huε.trans (min_le_right _ _)
  have h₁ := k₁.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h₂ := k₁.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h₃ := k₁.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₄ := k₁.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h₅ := k₂.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h₆ := k₂.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h₇ := k₂.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₈ := k₂.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε := u.eps_pos
  have hS := H.scales u
  have hε₁ := hS.eps_le_one
  have hα₀ : 0 < 2 / ((u.exponent : ℝ) - 1) := hS.alpha_pos
  have hr₀ : 0 < u.radius := zero_lt_one.trans_le (H.packet u).radius_ge_one
  have hJ₀' : 0 < J := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos hε.le h
    linarith only [this, hJ, hr₀]
  have hεC : u.eps * (3000 * outerChartBudgetConst) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right h₈ (by positivity : 0 ≤ 3000 * outerChartBudgetConst)
    rwa [inv_mul_cancel₀ (by positivity)] at this
  have hε3 : u.eps ≤ 1 / 3000 := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hC₁₀ (by norm_num : (0 : ℝ) ≤ 3000)) hε.le
    linarith only [this, hεC]
  have hpow {i j : ℕ} (h : i ≤ j) : u.eps ^ j ≤ u.eps ^ i := pow_le_pow_of_le_one hε.le hε₁ h
  have hinv {i j : ℕ} (h : i ≤ j) : (u.eps ^ i)⁻¹ ≤ (u.eps ^ j)⁻¹ := inv_anti₀ (pow_pos hε _) (hpow h)
  have hJN' := hJN u.eps hε h₇ u.exponent u.odd_exponent u.abs_exponent_sub_le J hJ.symm hα₀
  have hα' : |u.alpha| ≤ u.eps ^ Nj₁ := by
    rw [abs_of_pos hS.alpha_pos]
    refine (hα u.eps hε h₆ u.exponent u.odd_exponent u.abs_exponent_sub_le).trans ?_
    exact div_le_self (pow_nonneg hε.le _) (by norm_num)
  obtain ⟨Gs, Gl, R, hGse, hP⟩ := hpieces u h₁ hJ ((hinv (le_max_left _ _)).trans hJN') hα' hHs hHp hlink he hep hh hhp hrt heq hsol hbd hk hDs hKD hGi
  refine ⟨Gs, Gl, R, hGse, fun hover hhand ↦ ?_⟩
  intro S Bo μ₁ Hg low a a₂ t₀ s₀ later start low₁ level gap margin₁ time₁ speed₁ Ab N₁' hN₁ hN₁' hgap hAb hplace hinner
  have Pc := hP (A₀ := A₀) hover
  have hgap₀ : 0 ≤ gap := (pow_nonneg hε.le _).trans hinner.gap_ge
  have hgap₁ : gap ≤ u.eps := hgap.trans (pow_le_of_le_one hε.le hε₁ two_ne_zero)
  have hsl : ∀ y ∈ outerExactSlowSet (u.eps * J) (d / 6) (H.packet u).outerFinalCenter, y ∈ (H.packet u).outerFinalWide := by
    intro y hy
    rw [hJ] at hy
    exact (H.packet u).outerFinal_far_subset_wide ((H.packet u).outerFinal_slowSet_subset (by linarith only [hd]) hy)
  have Ss := hslow u.eps hε h₅ (m := m) (α := u.alpha) (L := u.eps ^ 2 * seedTaperEll N Λ aStar) (cb := 1 / (2 * outerChartBudgetConst))
    (Cb := 4 * outerChartBudgetConst) (A := Ab) (ς := 2 * gap) (σ := u.eps ^ (N₃ + 1)) (ref₁ := H.seedInnerReference D.small D.good ⟨u, hu⟩) Pc hJ.symm hJ₀'
    (by
      rw [div_le_iff₀ (by positivity)]
      linarith only [hC₁₀]) (by linarith only [hC₁₀]) (by linarith only [hgap₁, hε3]) (by linarith only [hgap₁, hε3, hAb]) fun y hy θ w hw ↦ hhand y (hsl y hy) θ w hw
  have Sc := hsigns u hu (h₂.trans_lt (half_lt_self hδ₂)) R ((hinv (le_max_right _ _)).trans hJN') hlink heq
    (fun v hv₀ hv t ht θ y ↦ Pc.height_word v hv₀ hv t ht θ y) (ς := 2 * gap) (A := Ab) (by linarith only [hgap₀])
    (by
      have h := mul_le_mul_of_nonneg_left hgap₁ (by positivity : 0 ≤ 16 * outerChartBudgetConst)
      have h' : 0 ≤ u.eps * outerChartBudgetConst := by positivity
      linarith only [h, h', hεC]) hAb
  obtain ⟨Tc, heqs, ⟨c₂, hc₂, hcmp₂⟩, hnS, hnC⟩ := hcomp u.eps hε h₄ u.exponent u.odd_exponent u.abs_exponent_sub_le hα₀ hN₁
    (le_mul_of_one_le_right (sq_nonneg _) hRs) hplace hinner Pc Ss Sc
  refine ⟨Tc, heqs, fun heb heq' htang {U} hU hclose ↦ ?_⟩
  obtain ⟨hTJ, hTh, hTr, hTa, hTs, -⟩ := heqs
  have hfin := H.outerFinal_close_of_data D hu hε3 R hnet Tc hTJ hTh hTr hR₁ (by rw [hTr, hTa]; exact hinner.transition) hinner.margin₁_ge (hpow hN₁')
    hcmp₂ hc₂ le_rfl (fun y hy t ht θ v hv ↦ (hnS y hy t ht θ v (by omega)).trans (hpow (by omega)))
    (fun i y hy t ht θ v hv ↦ (hnC i y hy t ht θ v (by omega)).trans (hpow (by omega))) (by rw [hTa]; exact htang)
    (fun t ht θ y v hv₀ hv ↦ (Pc.height_word v hv₀ (by omega) t (Ioo_subset_Icc_self ht) θ y).trans (hinv (hp₃.trans (Nat.le_succ p))))
    (fun t ht θ y ↦ hrate H hBeH u h₃ hHs he hh heb heq' t (by rwa [hTa] at ht) θ y) hU hclose
  rwa [hTs] at hfin

end NLW
