module

public import NLW.Acoustic.OuterChartDataStartWord
public import NLW.Acoustic.OuterChartDataLayerStart
public import NLW.Acoustic.OuterChartDataChartSolves
public import NLW.Acoustic.OuterChartDataSeedFinal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The exact outgoing solution started from the transition layer

Section 4.4, Proposition 4.6, on the large charts of the layer construction. The Cauchy data on the
section `s₀ = ε² R₀` are those of the transition layer. The exact solution up to `s = 3 / 2` with
these data and the bounds (4.23) are obtained under the hypotheses of
`OuterChartSeedLink.exists_exact_of_solves`. What these use of the inward potential are the traces
at `κ = 1`, a bound for its residual and polynomial bounds for its mean. The existence theorem for
the flat equation enters as the property `OuterChartSolves` of a single chart.
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

variable {ι K P : Type*} {S : SeedTaperAtlas ι K} {T : SeedTaperTraces S} {N Λ : ℕ}
  {lam mean heat : K → ℝ × ℝ → ℝ} {rest : K → InwardTraceParameters → ℝ}

/-- The relative velocity of a transition which is given near `R₀ = n + 2` by a transition layer is
periodic in the angles on the initial section. -/
theorem OuterChartHasLayer.layer_turn {J n : ℕ} {D : OuterChartLayer T J n} {X : OuterChartTransition K}
    (hX : OuterChartHasLayer D X) (k : K) (hk : outerChartScale S k ≤ X.threshold n)
    {z : InwardTraceParameters} (hz : z ∈ outerChartSlab (S.disk k)) (a : Fin 2) :
    X.layer n k (outerChartStart n, z + (outerChartTurn a).2) =
      X.layer n k (outerChartStart n, z) := by
  obtain ⟨hle, -, hlay, -⟩ := hX
  have hk' : S.eps (S.base k) ≤ D.ε₀ := hk.trans hle
  have hd := outerChartBand_mem_layer (k := ⟨k, hk'⟩) (hM := D.M_pos)
    (hhi := D.hi_pos) (hε₀ := D.lt_one) (two_le_outerChartStart n) D.start_lt
      (q := (outerChartStart n, z)) ⟨⟨by linarith, by linarith⟩, hz⟩
  have h₁ := (D.small.coeff.root_good.mul D.good).reg.outerChart_turn ⟨k, hk'⟩ hd a
  have h₂ : ((outerChartStart n, z) : OutgoingJetPoint) + outerChartTurn a =
      (outerChartStart n, z + (outerChartTurn a).2) := Prod.ext (add_zero _) rfl
  rw [h₂] at h₁
  rw [hlay, outerChartSeedAt_eq hk', outerChartSeedAt_eq hk']
  exact h₁

/-- Section 4.4, Proposition 4.6, started from a transition layer of Section 4.2, on the charts `j
i`, which are disks of radius `r i ≥ 1` with `r²/J²` smaller than every power of `ε`. The hypotheses
are: the link `h` of the traces at `κ = 1` to the outgoing profiles; the angular speed of the atlas;
polynomial growth of the derivatives of the mean of the inward potential at `κ = 1`; the residual
`O(ε^q)`, `q > m + 3`, of the inward potential near `κ = 1`; a scene `Z` with transition layers `D
n` with residual of order `J ≥ q - 2`; bounds `γ₀ ≤ Γ ≤ Γmax` over the charts; and a bound `C₂` of
the function `β` of (4.16) over the charts. For the initial radius `R₀ = n + 2` there are numbers
`T₁` and `ε₁`, which may depend on all these data. For a chart with `ε ≤ ε₁` suppose that `Dm ≥ 1`
bounds the derivatives of the comparison functions of the chart, and that the chart has the property
`OuterChartSolves` with the constants `T₁`, `Γmax`, `Dm` and `|Γmax| + C₂ + 1`. Then for all disks
of radius `ρ ≥ 5 + 4 C` about `o` inside the disk of radius `r i / 2` there is an exact flat
solution `G` over the shrinking disks of initial radius `ρ - 2` up to `s = 3 / 2`. On the section
`s₀ = ε² R₀` its potential and its velocity are those of the transition layer, and the differences
to the outgoing fields satisfy (4.23) of order `m`. The initial potential `g₀` of the difference is
at most `ε³` in all words of coordinate derivatives of length at most two. -/
theorem OuterChartSeedLink.exists_exact_of_solves (h : OuterChartSeedLink T N Λ lam mean heat rest)
    (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) (hsh : S.shear = (Λ : ℝ) / ((10 * N : ℕ) : ℝ))
    {j : P → K} {r : P → ℝ} (hr : ∀ i, 1 ≤ r i) (hdisk : ∀ i, S.disk (j i) = outerChartDisk (r i))
    (hscale : OuterChartFlatScale S j r)
    (hmean : OuterChartMeanGrowth (fun i ↦ outerChartScale S (j i)) (fun i ↦ S.disk (j i))
      fun i ↦ mean (j i)) {ℓ : ℝ} {J m q : ℕ} (hq : m + 3 < q) (hqJ : q ≤ J + 2)
    (hin : OuterChartInwardResidual T ℓ q) {D : ∀ n, OuterChartLayer T J n}
    {Z : OuterChartScene N Λ T lam mean heat rest j r ℓ} (hZ : Z.Facts D) {χ₂ : P → ℝ × ℝ → ℝ}
    (hχ₂ : OuterChartCutoffs (outerChartInner (1 / 2) r) (outerChartInner (3 / 4) r) χ₂)
    (h₀₁ : ∀ i y, χ₂ i y ∈ Icc (0 : ℝ) 1) {γ₀ Γmax C₂ : ℝ} (hγ : γ₀ ≤ Γmax)
    (hΓ : OuterChartDensity (outerChartInner (3 / 4) r) (fun i ↦ outerChartSeedDensity T (j i)) γ₀ Γmax)
    (hC₂ : 0 ≤ C₂) (hCb : ∀ i, ∀ z ∈ outerChartSlab (S.disk (j i)),
      |outerChartMatchConstant N Λ (fun i ↦ outerChartScale S (j i))
        ((outerChartSeedEntry T mean rest).reindex j) (outerChartFirstInput N Λ
          (fun i ↦ outerChartScale S (j i)) (fun i ↦ lam (j i)) (outerChartInner (3 / 4) r) Z.χ
            (fun i ↦ heat (j i)) ((outerChartSeedEntry T mean rest).reindex j) Z.f ℓ fun _ _ ↦ 0)
              (fun i ↦ outerChartSeedShape T (j i)) T.shift i z| ≤ C₂) (n : ℕ) :
    ∃ T₁, 0 ≤ T₁ ∧ ∃ ε₁ > (0 : ℝ),
      ∀ i (hi : outerChartScale S (j i) ≤ Z.e n), outerChartScale S (j i) ≤ ε₁ →
      ∀ {Dm : ℝ}, 1 ≤ Dm → (∀ k, 1 ≤ k → k ≤ m + 1 + 1 → ∀ z, ‖iteratedFDeriv ℝ k
        (outerChartExtendedDensity γ₀ χ₂ (fun i ↦ outerChartSeedDensity T (j i)) i) z‖ ≤ Dm) →
      (∀ k ≤ m + 1, ∀ z, ‖iteratedFDeriv ℝ k (outerChartCut (χ₂ i) (outerChartMatchConstant N Λ
        (fun i ↦ outerChartScale S (j i)) ((outerChartSeedEntry T mean rest).reindex j)
          (outerChartFirstInput N Λ (fun i ↦ outerChartScale S (j i)) (fun i ↦ lam (j i))
            (outerChartInner (3 / 4) r) Z.χ (fun i ↦ heat (j i))
              ((outerChartSeedEntry T mean rest).reindex j) Z.f ℓ fun _ _ ↦ 0)
                (fun i ↦ outerChartSeedShape T (j i)) T.shift i)) z‖ ≤ Dm) →
      ∀ {χ' : ℝ → ℝ} {C Q : ℝ}, OuterChartSolves N Λ m (outerChartScale S (j i))
        (outerChartScale S (j i) ^ 2) (Z.input ⟨(n, i), hi⟩) (Z.shift ⟨(n, i), hi⟩) χ' C Q Γmax Dm
          (|Γmax| + C₂ + 1) (outerChartStart n) T₁ →
      ∀ {ρ : ℝ} {o : ℝ × ℝ}, 5 + 4 * C ≤ ρ →
        (∀ y, bootRadius o y < ρ → y ∈ outerChartInner (1 / 2) r i) →
        let ε := outerChartScale S (j i)
        let I := Z.input ⟨(n, i), hi⟩
        let O := outerChartActual N Λ ε I (Z.shift ⟨(n, i), hi⟩) χ'
        let F := outerChartActualFrame N Λ
        let s₀ := ε ^ 2 * outerChartStart n
        ∃ w₀ g₀ G W w p, IsExactOutgoing O F ε (ε ^ 2 * ℓ) C (outerChartStart n) o (ρ - 2)
            (ε ^ 2) (13 / 8) (3 / 2) (outerChartPhysical N Λ ε I) w₀ g₀ G W w p ∧
          (∀ Y : InwardTraceParameters, bootRadius o Y.1 < ρ - 2 →
            G (O.graphPoint ε (s₀, Y)) = outerChartLayerPotential (outerChartScale S)
              (outerChartSeedEntry T mean rest) Z.X n (j i) (outerChartStart n, Y) ∧
            OuterProfile.radialVelocity G (O.graphPoint ε (s₀, Y)) =
              outerChartLayerVelocity (outerChartScale S) (outerChartSeedEntry T mean rest) Z.X
                (fun k z ↦ outerChartSeedDensity T k z.1) n (j i) (outerChartStart n, Y)) ∧
          (∀ t ∈ Icc s₀ (3 / 2), ∀ Y : InwardTraceParameters,
            Y.1 ∈ slowDisk C ε (outerChartStart n) (ρ - 2) o t → |w (t, Y)| ≤ 1 / 4) ∧
          (∀ t ∈ Icc s₀ (3 / 2), (O.jetSystem F ε (10 * N) w p).IsOutControl Q ε C
            (outerChartStart n) (ρ - 2) o m t) ∧
          ∀ (Y : InwardTraceParameters) (u : List BootLetter), u.length ≤ 2 →
            |outerChartWord outerChartDirection u g₀ Y| ≤ ε ^ 3 := by
  obtain ⟨hdesc, hX, H, hI, hg, hG⟩ := hZ
  have hYY (i : P) : outerChartInner (1 / 2) r i ⊆ outerChartInner (3 / 4) r i := by
    have h₀ : 0 ≤ r i := zero_le_one.trans (hr i)
    exact outerChartDisk_subset (mul_nonneg (by norm_num) h₀)
      (mul_le_mul_of_nonneg_right (by norm_num) h₀)
  have hX' := hX.reindex j
  have hQ : OuterChartSlabBounded (fun i ↦ S.disk (j i)) fun i ↦ outerChartSeedShape T (j i) :=
    fun k ↦ (outerChartSeedShape_bounded T k).reindex j
  obtain ⟨T₀, hT₀, ε₂, hε₂, hclose⟩ := h.exists_closeAt hN hΛ hsh hr hdisk hscale hmean hin
    hqJ (m := m + 1) (by omega) (hdesc n)
  obtain ⟨T₁, hT₁, hsol⟩ := H.exists_matched_of_solves hN hΛ hX' Z.e_le hI hG hQ
    (fun i ↦ isOpen_outerChartDisk _) hYY hχ₂ h₀₁ hΓ hγ hg m n hT₀
  obtain ⟨Cg, hCg, hword⟩ := H.startPotential_word_le hN hΛ hX' Z.e_le hχ₂ ℓ n 2
  obtain ⟨ε₃, hε₃, hsize'⟩ := H.startVelocity_le_of_bound hN hΛ hX' Z.e_le hI hχ₂ hΓ hC₂ hCb n
  have hR₀ : 0 < outerChartStart n := by linarith [two_le_outerChartStart n]
  refine ⟨T₁, hT₁, min (min (outerChartStart n)⁻¹ (Cg + 1)⁻¹) (min ε₂ ε₃),
    lt_min (lt_min (inv_pos.mpr hR₀) (by positivity)) (lt_min hε₂ hε₃), ?_⟩
  intro i hi hi₁ Dm hDm hD₁ hD₂ χ' C Q hsolves ρ o hρ hin' ε I O F s₀
  let p : OuterChartIndexed Z.e (fun i ↦ outerChartScale S (j i)) := ⟨(n, i), hi⟩
  have hlay : ∀ n i, outerChartScale S (j i) ≤ (Z.X.reindex j).threshold n →
      ∀ z ∈ outerChartSlab (S.disk (j i)), ∀ k, (Z.X.reindex j).layer n i
        (outerChartStart n, z + (outerChartTurn k).2) =
          (Z.X.reindex j).layer n i (outerChartStart n, z) :=
    fun n i hi z hz k ↦ (hdesc n).layer_turn (j i) hi hz k
  have hstart {ρ' s : ℝ} (hρ' : ρ' ≤ ρ) {G : OuterChartPoint → ℝ} {W : Set OuterChartPoint}
      {w : OuterChartPoint → ℝ} {π : Fin 2 → OuterChartPoint → ℝ} (hs : s₀ < s) (hs' : s ≤ 3 / 2)
      (hE : IsExactOutgoing O F ε (ε ^ 2 * ℓ) C (outerChartStart n) o ρ' (ε ^ 2) (13 / 8) s
        (outerChartPhysical N Λ ε I) _ _ G W w π) {x : InwardTraceParameters}
      (hx : bootRadius o x.1 < ρ') :=
    H.startsFrom_of_exact (Γ := fun i ↦ outerChartSeedDensity T (j i)) hN hΛ hX' Z.e_le hI hχ₂ hYY
      hG χ' p hs hs' (fun y hy ↦ hin' y (hy.trans_le hρ')) hE hx
  obtain ⟨G, W, w, π, hE, hsmall, hctrl⟩ := hsol i hi hDm hD₁ hD₂ hsolves hρ hin'
    (H.startVelocity_smooth hN hΛ hX' Z.e_le hI hχ₂ hQ hΓ p)
    (H.startVelocity_periodic hN hΛ hX' Z.e_le hI hχ₂ hlay p)
    (H.startPotential_smooth hN hΛ hX' Z.e_le hI hχ₂ p)
    (H.startPotential_periodic hN hΛ hX' Z.e_le hI hχ₂ p)
    (fun Y hY ↦ hsize' i hi (hi₁.trans ((min_le_right _ _).trans (min_le_right _ _))) Y
      (hin' _ hY)) (by
    intro s G W w π hs hs' hE x hx
    have hxr : bootRadius o x.2 < ρ - 1 := by
      rw [bootSlabDisk_eq] at hx
      have k : bootRadius o x.2 < ρ - 1 - outgoingReach C ε (outerChartStart n)
        (ε ^ 2 * outerChartStart n) := mem_chartDisk.mp hx
      rwa [outgoingReach_initial, sub_zero] at k
    have hxY : (outerChartSection x).1 ∈ outerChartInner (3 / 4) r i :=
      hYY i (hin' _ (hxr.trans (sub_one_lt ρ)))
    exact hclose i (hi₁.trans ((min_le_right _ _).trans (min_le_left _ _))) (hi.trans (Z.e_le n))
      (H.subset i hxY) (H.graphPoint_eventually hX' Z.e_le hG χ' p hxY)
      (hstart (sub_le_self ρ zero_le_one) hs hs' hE hxr))
  refine ⟨_, _, G, W, w, π, hE, fun Y hY ↦ ?_, hsmall, hctrl, fun Y u hu ↦ ?_⟩
  swap
  · have hε := outerChartScale_mem S (j i)
    have h₁ : ε * (Cg + 1) ≤ 1 := by
      have h₂ : ε ≤ (Cg + 1)⁻¹ := hi₁.trans ((min_le_left _ _).trans (min_le_right _ _))
      have h₃ := mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ Cg + 1)
      rwa [inv_mul_cancel₀ (by positivity)] at h₃
    refine (hword i hi Y u hu).trans ?_
    have h₄ : 0 ≤ ε ^ 3 := pow_nonneg hε.1.le 3
    calc Cg * ε ^ 4 = (ε * Cg) * ε ^ 3 := by ring
      _ ≤ 1 * ε ^ 3 := mul_le_mul_of_nonneg_right (by linarith [show 0 < ε from hε.1]) h₄
      _ = _ := one_mul _
  have hs : s₀ < 3 / 2 := by
    have hε := outerChartScale_mem S (j i)
    have h₂ : ε * outerChartStart n ≤ 1 := by
      have h₃ : ε ≤ (outerChartStart n)⁻¹ :=
        hi₁.trans ((min_le_left _ _).trans (min_le_left _ _))
      have h₄ := mul_le_mul_of_nonneg_right h₃ hR₀.le
      rwa [inv_mul_cancel₀ hR₀.ne'] at h₄
    have h₅ : s₀ = ε * (ε * outerChartStart n) := by
      change ε ^ 2 * outerChartStart n = _
      ring
    have h₆ : ε * (ε * outerChartStart n) ≤ ε * 1 := mul_le_mul_of_nonneg_left h₂ hε.1.le
    have h₇ : ε ≤ 1 := hε.2
    rw [h₅]
    linarith
  have h₁ := hstart (sub_le_self ρ zero_le_two) hs le_rfl hE hY
  exact ⟨h₁.potential.self_of_nhds, h₁.velocity.self_of_nhds⟩

end NLW
