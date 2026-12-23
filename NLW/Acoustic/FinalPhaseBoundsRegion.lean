module

public import NLW.Acoustic.FinalPhaseBoundsPacket
public import NLW.Acoustic.FinalPhasePrimitiveRegion
public import NLW.Acoustic.OuterFinalRefs
import NLW.Acoustic.FinalPhasePrimitiveSlowRef
import NLW.Acoustic.OuterChartBudgetGraph
import NLW.Acoustic.OuterChartBudgetHeight
import NLW.Acoustic.OuterDampingTime
import NLW.Acoustic.SeedInnerFinalTransition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The references of the exact phase at every point below the first graph

Section 6.4 and Theorem 2. A function which is close to the references of the final composition
along the graphs is, at every height from `-1/4` to the first graph, close to one of the references
of `FinalPhaseRegionAt`: the comparison potential of the transition up to `s = ε² R₀`, and after it
the slow reference over the set `𝒪` and a chart reference outside of it.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint

/-- For `0 ≤ s ≤ 3/2` the height of the graphs depends neither on the length of the extension of the outgoing profile
nor on the correction for negative `s`. -/
private theorem height_indep {N Λ : ℕ} {aStar J D d : ℝ} (P : InwardPacketData N Λ aStar J D d) {ε c₀ η η' s : ℝ}
    (hε : ε ≠ 0) (hη : 0 < η) (hη' : 0 < η') (hs : s ∈ Icc (0 : ℝ) (3 / 2)) (Hs : Angles × Space → ℝ) (e e' : Phys → ℝ)
    (θ : Angles) (x : Space) :
    outerExactGraphHeight ε c₀ (outerGlobalPrimitive P ε η hη) Hs e (s, (θ, x)) =
      outerExactGraphHeight ε c₀ (outerGlobalPrimitive P ε η' hη') Hs e' (s, (θ, x)) := by
  rw [outerExactGraphHeight_eq hs.1, outerExactGraphHeight_eq hs.1]
  unfold baseFamilyOuterHeight
  rw [outerGlobalPrimitive_eq P hη hε hs θ x, outerGlobalPrimitive_eq P hη' hε hs θ x]

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r)
  {T : SeedTaperTraces H.family.atlas}

/-- **The regions below the first graph.** Let a history with `N ≥ 2457600` and `d ≥ 85` be given, its traces `T` with the bounds
`BB` and the outgoing primitive of the history, and a transition layer `D` with the right end `hi ≥ R₀ + 2 X + 3`, `X = 2 |BB 0| + 1`.
Let `I` be a family of outgoing data with `OuterChartLayerInput` for the scales at most `t₁`, and `μ` the functions of its correction of the
mean. Let `K ≥ 0` be the constant of the outgoing solutions, `R₀ ≥ K + 1`, `R₀ ≥ |BB 0| + 2` and `R₀ ≥ Rs + 1`, let the constants of the slow
solution satisfy `Γ₀ ≤ Γ` and `9 Γ ≤ 8 ρ Rs`, and let `M₁ < D.M` and `Cg` be real numbers. For all small `ε` depending on these data let `U`
be a function with `OuterFinalClose` for references with `OuterFinalRefs`. Then at every point with `-1/4 ≤ κ`, below the first graph
`s₀` and with `(κ - 1) / ε² ≤ M₁ log (1/ε) + Cg` there is a function `ref` which satisfies `FinalPhaseRegionAt` there, for the family `I`
restricted to the scales at most `t₁`, the order `m` and the constants `K` and `1 + K`, and to which `U` is close. The angles `θ` have the period
`2 π`. -/
theorem exists_finalPhaseBounds_region (hN' : 2457600 ≤ N) (hd : 85 ≤ d) (hTo : T.outgoing = H.family.outgoing) {J₀ n₀ : ℕ}
    (D : OuterChartLayer T J₀ n₀) {BB : ℕ → ℝ} {c : ℝ} (hB : T.SeedInnerBounds BB c)
    (hhi : outerChartStart n₀ + 2 * (2 * |BB 0| + 1) + 3 ≤ D.hi) {ℓ t₁ : ℝ} (ht₁ : 0 < t₁)
    {I : H.OuterChartPackets → OuterChartInput} {μ : H.OuterChartPackets → ℝ × ℝ → ℝ}
    (hI : OuterChartLayerInput H.family.atlas (outerChartPacketEnvelope H.family) H.outerChartMean H.outerChartIndex
      H.outerChartRadiusOf ℓ t₁ I)
    (hμ : ∀ i, outerChartScale H.family.atlas (H.outerChartIndex i) ≤ t₁ →
      ∀ y ∈ outerChartInner (3 / 4) H.outerChartRadiusOf i, (I i).mean y =
        H.outerChartMean (H.outerChartIndex i) y + outerChartScale H.family.atlas (H.outerChartIndex i) ^ 3 * μ i y)
    {K Rs C₀ Γ Γ₀ ρ : ℝ} (hK : 0 ≤ K) (hKR : K + 1 ≤ outerChartStart n₀) (hBR : |BB 0| + 2 ≤ outerChartStart n₀)
    (hRs : Rs + 1 ≤ outerChartStart n₀) (hΓ : Γ₀ ≤ Γ) (hΓR : 9 * Γ ≤ 8 * ρ * Rs) {M₁ : ℝ} (hM₁ : M₁ < D.M) (Cg : ℝ) :
    ∃ δ₀ > (0 : ℝ), ∀ (u : H.Index) (hu : H.family.atlas.eps u ≤ D.ε₀), u.eps < δ₀ →
      ∀ {C₁ J s₀ : ℝ} {m M q : ℕ} {height Gs : Phys → ℝ} {Gl : Fin (H.packet u).count → Phys → ℝ} {U : Phys → ℝ},
        H.OuterFinalRefs D I ℓ K C₁ Rs C₀ Γ m M q u J height Gs Gl → H.OuterFinalClose D u hu s₀ height Gs Gl U →
        ∀ (θ : Angles) (κ : ℝ) (n : UnitSphere), -(1 / 4 : ℝ) ≤ κ →
          κ ≤ height (s₀, ((2 * Real.pi)⁻¹ • θ, (n : Space))) →
          (u.eps ^ 2)⁻¹ * (κ - 1) ≤ M₁ * Real.log u.eps⁻¹ + Cg →
          ∃ ref : Phys → ℝ, OuterPhaseExpandClose u.radius u.eps U ref (κ, ((2 * Real.pi)⁻¹ • θ, (n : Space))) ∧
            H.FinalPhaseRegionAt D.small D.good BB
              (P := {i : H.OuterChartPackets // outerChartScale H.family.atlas (H.outerChartIndex i) ≤ t₁})
              (fun i ↦ I i.1) Subtype.val (fun i ↦ μ i.1) m K (1 + K) (outerChartStart n₀) C₀ Rs Γ₀ ρ u hu ref θ κ n := by
  set X := 2 * |BB 0| + 1 with hX
  have hX₀ : 0 ≤ |BB 0| := abs_nonneg _
  have hR₀ : 2 ≤ outerChartStart n₀ := two_le_outerChartStart n₀
  -- The range of the heights of the graphs, for one extension and no correction.
  obtain ⟨ε₁, hε₁, hrange⟩ := H.exists_seedInnerFinal_height_range D.small hTo hN (by omega) hB one_pos
    (e := fun _ _ ↦ 0) ⟨1, one_pos, fun i _ r _ θ y ↦ by
      have h₁ : 0 ≤ (i.1.eps)⁻¹ := inv_nonneg.mpr i.1.eps_pos.le
      refine ⟨by rwa [abs_zero], ?_⟩
      rw [fderiv_fun_const]
      simpa using h₁⟩
  -- The logarithm absorbs the constants.
  obtain ⟨ε₂, hε₂, hlog⟩ : ∃ ε₂ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < ε₂ →
      M₁ * Real.log ε⁻¹ + Cg ≤ D.M * Real.log ε⁻¹ - 1 - X := by
    have h₁ : Tendsto (fun ε : ℝ ↦ Real.log ε⁻¹) (𝓝[>] 0) atTop :=
      Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
    obtain ⟨ε₂, hε₂, h₂⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (h₁.eventually (eventually_ge_atTop ((Cg + 1 + X) / (D.M - M₁))))
    refine ⟨ε₂, hε₂, fun ε h₃ h₄ ↦ ?_⟩
    have h₅ : (Cg + 1 + X) / (D.M - M₁) ≤ Real.log ε⁻¹ := h₂ ⟨h₃, h₄⟩
    rw [div_le_iff₀ (sub_pos.mpr hM₁)] at h₅
    linarith only [h₅]
  refine ⟨min (min ε₁ ε₂) (min (min t₁ (1 / (2 * (K + 1)))) (min (1 / (4 * outerChartStart n₀))
    (((8 * K + 7) ^ 256)⁻¹))), by positivity, ?_⟩
  intro u hu huδ C₁ J s₀ m M q height Gs Gl U hrefs hclose θ κ n hκ hκs hκu
  have h₁ := huδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have h₂ := huδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have h₃ := huδ.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have h₄ := huδ.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have h₅ := huδ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h₆ := huδ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hε := u.eps_pos
  have hs := H.scales u
  have hεle := hs.eps_le_one
  have hε₂' : 0 < u.eps ^ 2 := pow_pos hε 2
  have hsq : u.eps ^ 2 ≤ u.eps := by
    rw [sq]
    exact mul_le_of_le_one_left hε.le hεle
  have hεR : u.eps * outerChartStart n₀ ≤ 1 / 4 := by
    rw [lt_div_iff₀ (by positivity)] at h₅
    linarith only [h₅]
  have hεR₂ : u.eps ^ 2 * outerChartStart n₀ ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_right hsq (by linarith only [hR₀])).trans hεR
  set φ := (2 * Real.pi)⁻¹ • θ with hφ
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  have hφθ : (2 * Real.pi) • φ = θ := by rw [hφ, smul_smul, mul_inv_cancel₀ hπ, one_smul]
  obtain ⟨η, hη, Hs, e, hHs, hHp, hlink, he, hheight⟩ := hrefs.height_eq
  obtain ⟨t, ht, htκ⟩ := hclose.cover φ n κ hκ hκs
  rcases le_or_gt t (u.eps ^ 2 * outerChartStart n₀) with htR | htR
  · -- The transition.
    refine ⟨H.seedInnerReference D.small D.good ⟨u, hu⟩, ?_, Or.inr (Or.inl ⟨rfl, ?_, ?_⟩)⟩
    · have h₇ := hclose.transition t ⟨ht.1, htR⟩ φ n (by rwa [htκ])
      rwa [htκ] at h₇
    · have hanti := (strictAnti_damping_height hrefs.height_smooth hrefs.height_rate (φ, (n : Space))).antitone htR
      have h₇ : height (u.eps ^ 2 * outerChartStart n₀, (φ, (n : Space))) ≤ κ := by rwa [← htκ]
      have hmem : u.eps ^ 2 * outerChartStart n₀ ∈ Ioo (0 : ℝ) (3 / 2) :=
        ⟨by positivity, lt_of_le_of_lt hεR₂ (by norm_num)⟩
      have hr : outerChartStart n₀ ∈ Ioo (-D.M * Real.log u.eps⁻¹ - 1 + 1) (D.hi - 1) := by
        have hl : 0 ≤ Real.log u.eps⁻¹ := Real.log_nonneg ((one_le_inv₀ hε).mpr hεle)
        have h₈ := mul_nonneg D.M_pos.le hl
        constructor
        · linarith only [h₈, hR₀]
        · linarith only [hhi, hX, hX₀]
      have h₈ := hrange ⟨u, hu⟩ h₁.le hlink (outerChartStart n₀) hr φ n
      have h₉ := hheight _ hmem φ n
      rw [height_indep (H.packet u) hε.ne' hη one_pos ⟨hmem.1.le, hmem.2.le⟩ Hs e (fun _ ↦ 0)] at h₉
      have h₁₀ : |(u.eps ^ 2)⁻¹ * (height (u.eps ^ 2 * outerChartStart n₀, (φ, (n : Space))) - 1) +
          outerChartStart n₀| ≤ 2 * |BB 0| + 2 := by
        rw [h₉]
        exact h₈
      have h₁₁ : (u.eps ^ 2)⁻¹ * (height (u.eps ^ 2 * outerChartStart n₀, (φ, (n : Space))) - 1) ≤
          (u.eps ^ 2)⁻¹ * (κ - 1) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right h₇ 1) (inv_nonneg.mpr hε₂'.le)
      linarith only [(abs_le.mp h₁₀).1, h₁₁, hhi, hX]
    · exact hκu.trans (hlog u.eps hε h₂)
  · have htI : t ∈ Ioo (u.eps ^ 2 * outerChartStart n₀) (3 / 2) := ⟨htR, ht.2⟩
    have ht₀ : 0 < t := lt_trans (by positivity) htR
    have hdJ : 2 * d ≤ u.radius := by
      have h₇ := hs.packet_le.trans hs.loss_le
      linarith only [h₇, hs.d_le, hs.twenty_le]
    have hshift : |T.shift| ≤ |BB 0| := hB.shift.trans (le_abs_self _)
    by_cases hn : n ∈ outerSlowCenters (H.packet u)
    · -- The slow reference over `𝒪`.
      have hslow := (H.packet u).outerFinal_centers_subset hd hdJ hn
      have hwide : n ∈ (H.packet u).outerFinalWide :=
        (H.packet u).outerFinal_far_subset_wide ((H.packet u).outerFinal_slowSet_subset hd hslow)
      have h₇ := hclose.slow t htI φ n hslow (by rwa [htκ])
      rw [htκ] at h₇
      have h₈ := abs_le.mp (hrefs.height_simple t ht₀ ht.2.le φ n hwide)
      rw [htκ] at h₈
      have hε₇ : u.eps ^ 7 ≤ u.eps ^ 2 / 2 := by
        have h₉ : u.eps ≤ 1 / 2 := by
          have h₁₀ := mul_le_mul_of_nonneg_left hR₀ hε.le
          linarith only [h₁₀, hεR]
        calc u.eps ^ 7 = u.eps ^ 2 * (u.eps ^ 4 * u.eps) := by ring
          _ ≤ u.eps ^ 2 * (1 * (1 / 2)) := by
            gcongr
            exact pow_le_one₀ hε.le hεle
          _ = _ := by ring
      have h₉ := mul_le_mul_of_nonneg_left hRs hε₂'.le
      have h₁₀ := mul_le_mul_of_nonneg_left hBR hε₂'.le
      have h₁₁ := mul_le_mul_of_nonneg_left ((abs_le.mp hshift).2) hε₂'.le
      refine ⟨Gs, h₇, Or.inr (Or.inr (Or.inl ⟨?_, hn, ?_⟩))⟩
      · linarith only [h₈.2, h₁₀, h₁₁, htR, hε₇, hε₂']
      · refine hrefs.slow.finalPhaseSlowAt hε ?_ hΓ hΓR θ hκ hwide ?_
        · have h₁₂ : u.eps ^ 2 * |T.shift| ≤ u.eps ^ 2 * outerChartStart n₀ :=
            mul_le_mul_of_nonneg_left (by linarith only [hshift, hBR]) hε₂'.le
          exact h₁₂.trans hεR₂
        · change u.eps ^ 2 * Rs < 1 + u.eps ^ 2 * T.shift - κ
          linarith only [h₈.2, h₉, htR, hε₇, hε₂']
    · -- A chart reference outside of `𝒪`.
      obtain ⟨k, hk⟩ := (H.packet u).exists_outerFinal_disk hd hn
      have h₇ := hclose.chart t htI φ n k hk (by rwa [htκ])
      rw [htκ] at h₇
      have hdist : u.radius * ‖(n : Space) - (H.packet u).centers k.1‖ ≤ 2 * u.packetScale :=
        outerChartBudget_dist_le (zero_le_one.trans (H.packet u).radius_ge_one) (by linarith only [hd])
          (H.outerFinal_disk_le (by linarith only [hd]) u k) hk
      obtain ⟨C, Q, O, G, w₀, g₀, W, w, p, g, ⟨hC, hCK, -, hQK⟩, hsol, hg₀, -, -, hg, hGl⟩ := hrefs.chart k.1
      obtain ⟨hκO, -, -⟩ := outerChartBudget_height hN' k.1 hsol (by linarith only [hKR]) hrefs.radius hη hlink
        (fun t ht θ y ↦ hheight t ⟨lt_trans (by positivity) ht.1, ht.2⟩ θ y) htI φ hdist
      rw [htκ, hφθ] at hκO
      have hscale : 8 * K + 6 < u.packetScale := by
        have h₈ : (8 * K + 7) ^ 256 ≤ u.packetScale ^ 256 := by
          have h₉ : u.packetScale ^ 256 = u.eps⁻¹ := by
            rw [SeedTaperIndex.packetScale, ← Real.rpow_natCast, ← Real.rpow_mul hε.le, ← Real.rpow_neg_one]
            norm_num
          rw [h₉, le_inv_comm₀ (by positivity) hε]
          exact h₆.le
        have h₉ : 8 * K + 7 ≤ u.packetScale :=
          le_of_pow_le_pow_left₀ (by norm_num) (by linarith only [hs.twenty_le]) h₈
        linarith only [h₉]
      have hεK : u.eps * (K + 1) ≤ 1 / 2 := by
        rw [lt_div_iff₀ (by positivity)] at h₄
        linarith only [h₄]
      refine ⟨Gl k.1, h₇, Or.inr (Or.inr (Or.inr ⟨?_, hn, ?_⟩))⟩
      · -- The height is below `1 - ε²`, since `Q ≤ K ≤ R₀ - 1`.
        have h₈ := hsol.profile.Q [] (Nat.zero_le _)
          (outerPhaseExpandOutPoint N Λ u.radius u.eps ((H.packet u).centers k.1) θ (0, t, (n : Space)))
          ⟨lt_of_le_of_lt (le_mul_of_one_le_right hε₂'.le (by linarith only [hR₀])) htR, ht.2.trans (by norm_num)⟩
        have h₉ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h₈) hε₂'.le
        have h₁₀ := mul_le_mul_of_nonneg_left hKR hε₂'.le
        rw [hκO]
        change 1 - t + u.eps ^ 2 * _ < _
        refine lt_of_le_of_lt (add_le_add le_rfl h₉) ?_
        linarith only [h₁₀, htR]
      · refine H.finalPhaseBounds_chartData_of_solution hN' hI hμ h₃.le hC hCK hQK hKR hεK hscale hsol hg₀
          (fun ζ h₈ h₉ ↦ (hg ζ h₈ h₉).1) hdist ⟨htR.le, ht.2.le⟩ hκO
            (Filter.Eventually.of_forall fun z _ ↦ ?_)
        rw [hGl, hrefs.radius]

end SeedTaperHistory

end NLW
