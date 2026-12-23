module

public import NLW.Acoustic.OuterFinalData
public import NLW.Acoustic.OuterSlowStartSolution
import NLW.Acoustic.OuterSlowStartHandover
import NLW.Acoustic.OuterOverlapFinal
import NLW.Acoustic.OuterDampingRadius
import NLW.Acoustic.SeedTaperFamily
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The comparison data from one transition layer

Section 4.5, Lemma 4.7, Section 6.3 and the limit `δ → 0` in Corollary 6.4. The slow solution of the
comparison starts from the transition layer on the graph `s = ε² Rs`, and it is close to the
transition reference at `s = ε² R₀`. So the comparison data of the exact undamped phase for an
actual history follow from the layer, the inner data and the comparison of the slow and the chart
solutions on the overlaps.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Cover" => Angles × ℝ × Space
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "MixedLetter" => AcousticMixedLetter

/-- **The comparison data of the exact undamped phase from one transition layer, with the closeness to the references.** This is `exists_outerFinal_data` for the slow solution which starts from the layer on the graph `s = ε² Rs`,
`exists_outerSlowStart_solution`, with the handover `exists_outerSlowStart_handover` at `s = ε² R₀`.

The order of the constants is that of `exists_outerFinal_data`. The additional ones are the lower
bound `c ≤ Γ = outerSlowStartGamma N Λ aStar`, the bounds `Ch` of the first slow coefficient, which
are common to the histories of all lengths, and the condition of Lemma 4.7 on the start `Rs` in
terms of `c₀` and `Γ`; the constant `C₀` of the slow solution follows after `Rs`, before the
exponents and the accuracies. The history satisfies `OuterSlowStartHeat Ch`, and the coefficient
`gap` of its traces is at least `c`.

The comparison of the slow solution and the chart solutions on the overlaps of the cutoffs is `exists_outerFinal_overlap`. The placement of the graphs and the inner data are arguments, as in `exists_outerFinal_data`, and the conclusion is the
same: the family `I` of outgoing data, the references, comparison data `DampingLaterComparisonData`
with the given height and transition reference, whose `a`, `s₀` and `low₁` are the given ones, and
`OuterFinalClose` for every graph with two derivatives which is close to them. -/
theorem exists_outerFinal_layer {N Λ : ℕ} (hN' : 56033280 ≤ N) {hN : 0 < N} {hΛ : 4 ≤ Λ} : ∃ η₀ > (0 : ℝ),
    ∀ {aStar : ℝ}, 0 < seedTaperEll N Λ aStar → ∀ {n₀ : ℕ} {pole : Fin n₀ → UnitSphere} {ρ : Fin n₀ → Space → UnitSphere}, OuterExactNet pole ρ →
    ∀ (m : ℕ) {mc : ℕ}, 4 * m + 27 ≤ mc → ∀ {K : ℝ}, 0 ≤ K → ∀ {Be : ℕ → ℝ}, (∀ j, 0 ≤ Be j) → ∀ (B : ℕ → ℝ) {c : ℝ}, 0 < c → c ≤ outerSlowStartGamma N Λ aStar → ∀ c₀ : ℝ,
    ∀ {Ch : ℕ → ℝ}, (∀ j, 0 ≤ Ch j) →
    ∃ Rm ≥ (1 : ℝ), ∀ n, Rm ≤ outerChartStart n → ∀ {hi : ℝ}, outerChartStart n + 4 ≤ hi → ∀ {Rs : ℝ}, 1 ≤ Rs →
      4 * (4 * (|c₀| + outerSlowStartGamma N Λ aStar * (1 + Real.log Rs)) + 15 * outerSlowStartGamma N Λ aStar + 1) * (1 + Real.log Rs) ≤ Rs - 1 →
      Rs < outerChartStart n → ∃ C₀ ≥ (0 : ℝ), ∃ C₁ ≥ (0 : ℝ), ∃ q₁ : ℕ, ∀ (M₁ : ℝ) {R₁ : ℝ}, outerChartStart n < R₁ →
      ∃ C₂ > (0 : ℝ), ∃ p₀ : ℕ, ∀ p ≥ p₀, ∀ N₁ N₂ N₃ : ℕ, ∃ A₁ : ℕ,
      ∀ {d : ℝ} {r : ℕ} {H : SeedTaperHistory hN hΛ aStar d r}, 600 ≤ d → H.HasTraces Be → H.OuterSlowStartHeat Ch → ∀ {T : SeedTaperTraces H.family.atlas},
      T.inward = H.potential → T.outgoing = H.family.outgoing → H.OuterChartShiftLE T.shift → T.shift = c₀ → H.OuterExactQuietTraces T 0 →
      T.SeedInnerBounds B c → (∀ k, ∀ q ∈ H.family.atlas.dom k, c ≤ T.gap k q) → ∀ {m' : ℕ}, A₁ ≤ m' → OuterChartInwardResidual T (seedTaperEll N Λ aStar) m' →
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
      ∃ (Gs : Phys → ℝ) (Gl : Fin (H.packet u).count → Phys → ℝ),
        H.OuterFinalRefs D I (seedTaperEll N Λ aStar) K C₁ Rs C₀ (outerSlowStartGamma N Λ aStar) mc (4 * m + 20) q₁ u J height Gs Gl ∧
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
            ∀ {U : Phys → ℝ}, ContDiff ℝ 2 U → Tc.toDampingComparisonData.Close U → H.OuterFinalClose D u hu s₀ height Gs Gl U) := by
  obtain ⟨ηd, hηd, hdata⟩ := exists_outerFinal_data hN' (hN := hN) (hΛ := hΛ)
  obtain ⟨ηh, hηh, hhand⟩ := SeedTaperHistory.exists_outerSlowStart_handover hN' hΛ
  refine ⟨min ηd ηh, lt_min hηd hηh, ?_⟩
  intro aStar hℓ n₀ pole ρ hnet m mc hmc K hK Be hBe B c hc hcΓ c₀ Ch hCh
  obtain ⟨Rm, hRm, hdata⟩ := hdata hℓ hnet m hmc hK hBe B hc c₀
  obtain ⟨Ro, hRo, hover⟩ := exists_outerFinal_overlap hN' hΛ (4 * m + 18) mc K
  refine ⟨max Rm Ro, hRm.trans (le_max_left _ _), fun n hn {hi} hhi {Rs} hRs hmass hRsn ↦ ?_⟩
  obtain ⟨C₀, hC₀, hsol⟩ := SeedTaperHistory.exists_outerSlowStart_solution (hN := hN) (hΛ := hΛ) hCh hc hcΓ hℓ c₀ hRs hmass (m := 4 * m + 27) (by omega)
  obtain ⟨C₁, hC₁, q₁, q, hq₁, hq₂, hdata⟩ := hdata n ((le_max_left _ _).trans hn) hhi hC₀ hRs hRsn
  refine ⟨C₀, hC₀, C₁, hC₁, q₁, fun M₁ {R₁} hR₁ ↦ ?_⟩
  obtain ⟨C₂, hC₂, p₀, hdata⟩ := hdata (Λo := max (9 / 2 * C₁) C₀) (hC₀.trans (le_max_right _ _)) M₁ hR₁
  refine ⟨C₂, hC₂, p₀, fun p hp N₁ N₂ N₃ ↦ ?_⟩
  obtain ⟨A₀, A₁, hdata⟩ := hdata p hp N₁ N₂ N₃
  obtain ⟨Nj, A₃, hover⟩ := hover n ((le_max_right _ _).trans hn) hC₁ hC₀ hRs hRsn c₀ q₁ q hq₁ hq₂ B hc hi hhi A₀
  obtain ⟨A₂, hhand⟩ := hhand (4 * m + 20) (max (N₃ + 1) (A₀ + 1)) B hc hRs hRsn hhi hC₀ (hc.le.trans hcΓ) c₀
  refine ⟨max A₁ (max A₂ A₃), ?_⟩
  intro d r H hd hBeH hheat T hin hout hshift hc₀ hq hT hgap m' hm' hres J₀ D hDhi hJ₀ hmatch
  subst hc₀
  obtain ⟨ε₂, hε₂, I, hI, hdata⟩ := hdata hd hBeH hin hout hshift rfl hq hT ((le_max_left _ _).trans hm') hres D hDhi hJ₀ hmatch
  refine ⟨ε₂, hε₂, I, hI, fun {η} hη hηη ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, hdata⟩ := hdata hη (hηη.trans (min_le_left _ _))
  obtain ⟨δ₂, hδ₂, hhand⟩ := hhand H (by linarith only [hd]) hℓ hin hq rfl hT (((le_max_left _ _).trans (le_max_right _ _)).trans hm') hres D hDhi hJ₀ hη (hηη.trans (min_le_right _ _))
  obtain ⟨δ₃, hδ₃, hsol⟩ := hsol H (by linarith only [hd]) hheat hin hq rfl hgap D.small D.good hη (by rw [hDhi]; linarith only [hhi, hRsn])
  obtain ⟨δ₄, hδ₄, hover⟩ := hover hd hℓ hin hout rfl hq hT (((le_max_right _ _).trans (le_max_right _ _)).trans hm') hres D hDhi hJ₀
  obtain ⟨δ₅, hδ₅, hJN⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (eventually_pow_inv_le_dampingRadius hℓ Nj)
  have hδ₅ : (0 : ℝ) < δ₅ := hδ₅
  have hR₂ := two_le_outerChartStart n
  have hhi₀ : 0 < hi := by linarith only [hhi, hR₂]
  refine ⟨min (min (min δ₁ δ₂) (min δ₃ hi⁻¹)) (min δ₄ (δ₅ / 2)), by positivity, ?_⟩
  intro u hu huε' J Hs e height hJ hHs hHp hlink he hep hh hhp hrt heq
  have hε := u.eps_pos
  have hε₁ := (H.scales u).eps_le_one
  have huε := huε'.trans (min_le_left _ _)
  have h₅ := huε'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₆ := huε'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h₁ := huε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h₂ := huε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h₃ := huε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₄ := huε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hhiε : u.eps ^ 2 * hi ≤ 1 := by
    have h : u.eps * hi ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h₄ hhi₀.le
      rwa [inv_mul_cancel₀ hhi₀.ne'] at this
    calc u.eps ^ 2 * hi = u.eps * (u.eps * hi) := by ring
      _ ≤ 1 * 1 := mul_le_mul hε₁ h (by positivity) zero_le_one
      _ = 1 := one_mul 1
  obtain ⟨V, P, hV, hbd, hGi⟩ := hsol ⟨u, hu⟩ h₃ hlink hh hhp (fun r hr θ y ↦ heq _ ⟨mul_pos (pow_pos hε 2) hr.1, by
    have h := mul_lt_mul_of_pos_left hr.2 (pow_pos hε 2)
    have h' := pow_pos hε 2
    rw [hDhi] at h
    linarith only [h, h', hhiε]⟩ θ y)
  have hwide : (H.packet u).outerFinalWide ⊆ outerSlowNear u.radius 18 (H.packet u).outerFinalWide := fun y hy ↦
    ⟨y, hy, by rw [sub_self, norm_zero, mul_zero]; norm_num⟩
  have hinv : (1 : ℝ) ≤ (u.eps ^ (3 * (4 * m + 22)))⁻¹ := (one_le_inv₀ (pow_pos hε _)).mpr (pow_le_one₀ hε.le hε₁)
  obtain ⟨Gs, Gl, R, hGse, hfin⟩ := hdata u hu h₁ hJ hHs hHp hlink he hep hh hhp hrt heq hV hbd (by omega)
    (isOpen_outerSlowNear _ _ _) hwide (fun y hy ↦ (hGi y (hwide hy)).trans hinv)
  have hh₁ := hhand u hu h₂ hJ hHs hHp hlink he hep hh hhp hrt heq hV hbd (by omega) hGi R.slow.angles hGse
  have hpow {i j : ℕ} (h : i ≤ j) : u.eps ^ j ≤ u.eps ^ i := pow_le_pow_of_le_one hε.le hε₁ h
  have hJ' := hJN ⟨hε, by linarith only [h₆, hδ₅]⟩ u.exponent u.odd_exponent u.abs_exponent_sub_le J hJ.symm (H.scales u).alpha_pos
  have hov := hover u hu h₅ hJ' R fun w hw θ y hy ↦ (hh₁ y hy θ w (by omega)).trans (hpow (le_max_right _ _))
  exact ⟨Gs, Gl, R, hfin hov fun y hy θ w hw ↦ (hh₁ y hy θ w hw).trans (hpow (le_max_left _ _))⟩

/-- The height `low₁` of the placement of the graphs, for the first graph at `a = -M log (1 / ε)`: for all small `ε` and all constants `c₀` with `|c₀| ≤ b` it is larger than one, and `(low₁ - 1) / ε²` is at most
`M log (1 / ε) + b`. -/
theorem eventually_outerFinal_low {M : ℝ} (hM : 0 < M) (Mg b : ℝ) (hMg : 0 ≤ Mg) : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ c₀ : ℝ, |c₀| ≤ b →
    let a := -(M * Real.log (1 / ε))
    let low := 1 + ε ^ 2 * (c₀ - a - 6 * Mg - 7)
    1 < low ∧ (low - 1) / ε ^ 2 ≤ M * Real.log (1 / ε) + b := by
  have hlog : Tendsto (fun ε : ℝ ↦ Real.log (1 / ε)) (𝓝[>] 0) atTop := by
    simp only [one_div]
    exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  filter_upwards [self_mem_nhdsWithin, hlog.eventually (eventually_ge_atTop ((b + 6 * Mg + 8) / M))] with ε hε h c₀ hc₀ a low
  have hε2 : 0 < ε ^ 2 := pow_pos hε 2
  have h₁ : b + 6 * Mg + 8 ≤ M * Real.log (1 / ε) := by
    have := (div_le_iff₀ hM).mp h
    linarith only [this]
  have h₂ := abs_le.mp hc₀
  have h₃ : (low - 1) / ε ^ 2 = c₀ - a - 6 * Mg - 7 := by
    simp only [low]
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hε2.ne']
  constructor
  · have h₄ : 0 < ε ^ 2 * (c₀ - a - 6 * Mg - 7) := mul_pos hε2 (by linarith only [h₁, h₂.1])
    linarith only [h₄]
  · rw [h₃]
    linarith only [h₂.2, hMg]

end NLW
