module

public import NLW.Acoustic.OuterChartDataComparison

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Matching of the transition layer and the outgoing data

Section 4.4: the comparison of `OuterInitialLayer.Matches` for the transition layer. The coefficient
`Γ`, the function `β` of (4.16), the remaining gap `ε⁴ mean + ε⁵ rest` and the remainder of (4.16)
are those constructed from the inward and the outgoing profiles. The arrival data and the layer
bounds are assumed, and the agreement of the unknowns with the layer is a hypothesis.
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

variable {P : Type*} {N Λ : ℕ} {ε : P → ℝ} {lam : P → ℝ × ℝ → ℝ}
  {Y₂ Y₁ Y : P → Set (ℝ × ℝ)} {χ χ₂ heat Γ : P → ℝ × ℝ → ℝ} {E : OuterChartEntry P}
  {f Q₀ : P → InwardTraceParameters → ℝ} {c₀ γ₀ Γmax ℓ : ℝ} {X : OuterChartTransition P}
  {e : ℕ → ℝ}

/-- The initial point is a collar point. -/
private theorem start_mem {n : ℕ} {d : ℝ} (hd : d ≠ 0) {S : Set (ℝ × ℝ)}
    {x : InwardTraceParameters} (hx : x.1 ∈ S) :
    ((d ^ 2 * outerChartStart n, x) : OuterChartPoint) ∈
      outerChartCollarSet (outerChartStart n) d S := by
  refine ⟨?_, hx⟩
  change d ^ 2 * outerChartStart n / d ^ 2 ∈ _
  rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hd)]
  exact ⟨by linarith, by linarith⟩

private theorem collar_band {R d : ℝ} {S S' : Set (ℝ × ℝ)} (hS : S ⊆ S') {q : OuterChartPoint}
    (hq : q ∈ outerChartCollarSet R d S) :
    ((q.1 / d ^ 2, q.2) : OuterChartPoint) ∈ outerChartBand R S' :=
  ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hS hq.2⟩

/-- A function on the slab as a function near the initial section. -/
private theorem slab_smooth {S : Set (ℝ × ℝ)} {R : ℝ} {g : InwardTraceParameters → ℝ}
    (hg : ContDiffOn ℝ ∞ g (outerChartSlab S)) :
    ContDiffOn ℝ ∞ (fun q : OuterChartPoint ↦ g q.2) (outerChartBand R S) :=
  hg.comp contDiff_snd.contDiffOn fun _ hq ↦ hq.2

namespace OuterChartArrival

variable (H : OuterChartArrival N Λ ε lam Y₁ Y χ heat E f) (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ)
  (hX : OuterChartTransitionBounds ε Y Q₀ c₀ X) (he : ∀ n, e n ≤ X.threshold n)
  (hI : OuterChartInputBounds (fun p : OuterChartIndexed e ε ↦ ε p.1.2)
    (outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e))
  (hQ : OuterChartSlabBounded Y Q₀) (hY₂ : ∀ i, IsOpen (Y₂ i)) (hYY : ∀ i, Y₂ i ⊆ Y₁ i)
  (h₂ : OuterChartCutoffs Y₂ Y₁ χ₂) (h₀₁ : ∀ i y, χ₂ i y ∈ Icc (0 : ℝ) 1)
  (hΓ : OuterChartDensity Y₁ Γ γ₀ Γmax) (hγ : γ₀ ≤ Γmax)
include H hN hΛ hX he hI hQ hY₂ hYY h₂ h₀₁ hΓ hγ

/-- Section 4.4, the matching at `s₀ = ε² R₀` with `R₀ = n + 2`, with the bounds of the comparison
functions as hypotheses. The constant `T` may depend on `R₀` and on the family. For every chart with
`ε ≤ e n` and all smooth unknowns `w` and `π` of the difference system there are comparison
functions with these unknowns. They match in the sense of `OuterInitialLayer.Matches`, with a
constant `D ≥ 1`, at every slow position in `Y₂ i` where the derivatives of the unknowns through
order `m` agree with those of the transition layer up to `T₀ ε³` for `w` and `T₀ ε⁴` for `π`. This
agreement is a hypothesis, and so are the bounds by `D` of the derivatives of the extended
coefficient `Γ` of the orders `1` to `m + 1` and of those of the function `β` of (4.16), cut off in
the slow position, through order `m`, for the chart. -/
theorem exists_matches_of_bounds (m n : ℕ) {T₀ : ℝ} (hT₀ : 0 ≤ T₀) : ∃ T, 0 ≤ T ∧
    ∀ i (hi : ε i ≤ e n) {w : OuterChartPoint → ℝ} {π : Fin 2 → OuterChartPoint → ℝ},
      ContDiff ℝ ∞ w → (∀ v, ContDiff ℝ ∞ (π v)) → ∃ L : OuterInitialLayer,
        L.w = w ∧ L.p (outerChartActualFrame N Λ) (ε i) = π ∧ ∀ D, 1 ≤ D →
        (∀ k, 1 ≤ k → k ≤ m + 1 → ∀ z,
          ‖iteratedFDeriv ℝ k (outerChartExtendedDensity γ₀ χ₂ Γ i) z‖ ≤ D) →
        (∀ k ≤ m, ∀ z, ‖iteratedFDeriv ℝ k (outerChartCut (χ₂ i) (outerChartMatchConstant N Λ ε E
          (outerChartFirstInput N Λ ε lam Y₁ χ heat E f ℓ fun _ _ ↦ 0) Q₀ c₀ i)) z‖ ≤ D) →
        ∀ x : InwardTraceParameters, x.1 ∈ Y₂ i →
          (∀ u : List (Option BootLetter), u.length ≤ m →
            |outerChartWord (outerChartLetter (ε i)) u (fun q ↦ w q -
              outerChartVelocityGap N Λ ε lam Y₁ χ heat Γ E f ℓ X e ⟨(n, i), hi⟩
                (q.1 / ε i ^ 2, q.2)) (ε i ^ 2 * outerChartStart n, x)| ≤ T₀ * ε i ^ 3) →
          (∀ v, ∀ u : List BootLetter, u.length ≤ m →
            |outerChartWord (outerChartLetter (ε i)) (u.map some) (fun q ↦ π v q -
              (ε i)⁻¹ * outerDir ((outerChartActualFrame N Λ).Y (ε i) v) (fun q ↦
                outerChartPotentialGap N Λ ε lam Y₁ χ heat E f ℓ X e ⟨(n, i), hi⟩
                  (q.1 / ε i ^ 2, q.2)) q) (ε i ^ 2 * outerChartStart n, x)| ≤ T₀ * ε i ^ 4) →
          L.Matches m (ε i) (outerChartStart n) T Γmax D x := by
  have hY₁ := H.isOpen
  let Cc := outerChartMatchConstant N Λ ε E
    (outerChartFirstInput N Λ ε lam Y₁ χ heat E f ℓ fun _ _ ↦ 0) Q₀ c₀
  have hC : OuterChartSlabBounded Y₁ Cc := fun k ↦
    (H.matchConstant_bounded hN hΛ hQ c₀ ℓ k).mono_set (fun i _ hz ↦ H.subset i hz)
      fun i _ hz ↦ H.subset i hz
  have hCs (i : P) : ContDiff ℝ ∞ (outerChartCut (χ₂ i) (Cc i)) :=
    h₂.contDiff_cut hY₁ i ((hC 0).1 i)
  let G := outerChartExtendedDensity γ₀ χ₂ Γ
  have hGs (i : P) : ContDiff ℝ ∞ (G i) := hΓ.extended_smooth h₂ hY₁ i
  have hGp (i : P) (z) : 0 < G i z := hΓ.pos.trans_le (hΓ.extended_mem h₂ hγ h₀₁ i z).1
  obtain ⟨r, hr, hmatch⟩ := H.full_match hN hΛ hX (fun i z ↦ Γ i z.1) ℓ he hI n
  obtain ⟨μ, ρ, hμ, hμb, hρ, hgap⟩ := H.full_gap hN hΛ hX ℓ he n
  let v : {i // ε i ≤ X.threshold n} → P := Subtype.val
  have h₂' := h₂.reindex v
  have hY₁' (i : {i // ε i ≤ X.threshold n}) : IsOpen (Y₁ i.1) := hY₁ i.1
  have hρ₁ : OuterChartSlabBounded (fun i : {i // ε i ≤ X.threshold n} ↦ Y₁ i.1) ρ := fun k ↦
    (hρ k).mono_set (fun i _ hz ↦ H.subset i.1 hz) fun i _ hz ↦ H.subset i.1 hz
  have hμs (i : {i // ε i ≤ X.threshold n}) :
      ContDiff ℝ ∞ fun z : InwardTraceParameters ↦ μ i z.1 := (hμ i).comp contDiff_fst
  have hμ₁ : OuterChartSlabBounded (fun i : {i // ε i ≤ X.threshold n} ↦ Y₁ i.1)
      fun i z ↦ μ i z.1 := fun k ↦
    (outerChart_jetBounded_univ hμs (fun k ↦ by
      obtain ⟨C, hC⟩ := hμb k
      refine ⟨C, fun i z ↦ ?_⟩
      have h := outerChart_norm_iteratedFDeriv_affine_le (hμ i)
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)) (ContinuousLinearMap.opNorm_le_bound _
          zero_le_one fun q ↦ by
            rw [one_mul]
            exact norm_fst_le q) 0 k z
      simp only [add_zero, ContinuousLinearMap.coe_fst'] at h
      exact h.trans (hC i z.1)) k).mono_set (fun _ ↦ subset_univ _) fun _ ↦ subset_univ _
  obtain ⟨Cr, hCr⟩ := (hr m).2
  obtain ⟨Cm, hCm, hCmb⟩ := outerChart_word_bounded
    (fun i ↦ h₂'.contDiff_cut hY₁' i ((hμ₁ 0).1 i)) (h₂'.cut_bounded hY₁' hμ₁) (m + 1)
  obtain ⟨Cq, hCq, hCqb⟩ := outerChart_word_bounded
    (fun i ↦ h₂'.contDiff_cut hY₁' i ((hρ₁ 0).1 i)) (h₂'.cut_bounded hY₁' hρ₁) (m + 1)
  refine ⟨T₀ + |Cr| + Cm + Cq, by positivity, fun i hi {w π} hw hπ ↦ ?_⟩
  have hε := H.entry.small i
  let i₀ : {i // ε i ≤ X.threshold n} := ⟨i, hi.trans (he n)⟩
  let p : OuterChartIndexed e ε := ⟨(n, i), hi⟩
  let F := outerChartActualFrame N Λ
  obtain ⟨φ, hφ, hφ₁, hφ₀⟩ := exists_outerChartRadialCutoff (outerChartStart n)
  let F₀ : OuterChartPoint → ℝ := fun q ↦
    ε i ^ 2 * (outerLayerDefect (G i) q + Cc i q.2) + ε i ^ 3 * r i₀ q
  have hF₀ : ContDiffOn ℝ ∞ F₀ (outerChartBand (outerChartStart n) (Y₁ i)) :=
    (contDiffOn_const.mul ((contDiff_outerLayerDefect (hGs i) (hGp i)).contDiffOn.add
      (slab_smooth ((hC 0).1 i)))).add (contDiffOn_const.mul (((hr 0).1 i₀).mono
        fun q hq ↦ ⟨hq.1, H.subset i hq.2⟩))
  let g : OuterChartPoint → ℝ := outerChartPotentialGap N Λ ε lam Y₁ χ heat E f ℓ X e p
  have hg : ContDiffOn ℝ ∞ g (outerChartBand (outerChartStart n) (Y₁ i)) :=
    (H.contDiffOn_potentialGap hN hΛ hX he hI p).mono fun q hq ↦ ⟨hq.1, H.subset i hq.2⟩
  let layer := outerChartCollar φ (χ₂ i) (ε i) F₀
  let gap := outerChartCollar φ (χ₂ i) (ε i) g
  have hlayer : ContDiff ℝ ∞ layer := contDiff_outerChartCollar h₂ hφ hφ₀ i _ (hY₁ i) hF₀
  have hgaps : ContDiff ℝ ∞ gap := contDiff_outerChartCollar h₂ hφ hφ₀ i _ (hY₁ i) hg
  have hU := isOpen_outerChartCollarSet (outerChartStart n) (ε i) (hY₂ i)
  let L : OuterInitialLayer :=
    { Γ := G i
      C₂ := outerChartCut (χ₂ i) (Cc i)
      velocity := fun q ↦ w q - layer q
      layer := layer
      gradient := fun v q ↦ π v q - (ε i)⁻¹ * outerDir (F.Y (ε i) v) gap q
      gap := gap
      mean := fun y ↦ χ₂ i y * μ i₀ y
      rest := outerChartCut (χ₂ i) (ρ i₀) }
  have hdiv (a : ℝ) : ε i ^ 2 * a / ε i ^ 2 = a :=
    mul_div_cancel_left₀ _ (pow_ne_zero 2 hε.1.ne')
  have hdefect {q : OuterChartPoint} (hq : q.2.1 ∈ Y₂ i) :
      outerLayerDefect (G i) q = outerLayerDefect (fun z ↦ Γ i z.1) q := by
    have h₃ : G i q.2 = Γ i q.2.1 := OuterChartDensity.extended_eq h₂ i hq
    unfold outerLayerDefect
    rw [h₃]
  refine ⟨L, funext fun q ↦ sub_add_cancel _ _, funext fun v ↦ funext fun q ↦
    sub_add_cancel _ _, fun D hD hD₁ hD₂ x hx hw₁ hπ₁ ↦ ?_⟩
  have hx₀ := start_mem (n := n) hε.1.ne' hx
  exact
    { smooth_Γ := hGs i
      smooth_C₂ := hCs i
      smooth_velocity := hw.sub hlayer
      smooth_layer := hlayer
      smooth_gradient := fun v ↦ (hπ v).sub (contDiff_const.mul (contDiff_outerDir hgaps _))
      smooth_gap := hgaps
      smooth_mean := (h₂.smooth i).mul (hμ i₀)
      smooth_rest := h₂'.contDiff_cut hY₁' i₀ ((hρ₁ 0).1 i₀)
      pos_Γ := hGp i
      le_Γ := (hΓ.extended_mem h₂ hγ h₀₁ i x).2
      jet_Γ := fun k h₁ hk ↦ (hD₁ k h₁ hk x).trans (le_self_pow₀ hD (by omega))
      jet_C₂ := fun k hk ↦ hD₂ k hk x
      velocity_word := fun u hu ↦ by
        have h₁ : EqOn (fun q ↦ w q - layer q) (fun q ↦ w q - outerChartVelocityGap N Λ ε lam Y₁
            χ heat Γ E f ℓ X e p (q.1 / ε i ^ 2, q.2))
              (outerChartCollarSet (outerChartStart n) (ε i) (Y₂ i)) := fun q hq ↦ by
          have h₃ := hmatch i hi (q.1 / ε i ^ 2, q.2)
            (collar_band ((hYY i).trans (H.subset i)) hq)
          have h₄ : layer q = F₀ (q.1 / ε i ^ 2, q.2) :=
            outerChartCollar_eq h₂ hφ₁ i (ε i) F₀ hq
          have h₅ : F₀ (q.1 / ε i ^ 2, q.2) = outerChartVelocityGap N Λ ε lam Y₁ χ heat Γ E f ℓ
              X e p (q.1 / ε i ^ 2, q.2) := by
            refine Eq.trans ?_ h₃.symm
            change ε i ^ 2 * (outerLayerDefect (G i) _ + _) + _ = _
            rw [hdefect (q := (q.1 / ε i ^ 2, q.2)) hq.2]
          dsimp only
          rw [h₄, h₅]
        change |outerChartWord (outerChartLetter (ε i)) u (fun q ↦ w q - layer q) _| ≤ _
        rw [outerChartWord_congr_of_isOpen hU h₁ u hx₀]
        refine (hw₁ u hu).trans (mul_le_mul_of_nonneg_right ?_ (pow_pos hε.1 3).le)
        linarith [abs_nonneg Cr]
      match_layer := fun k hk ↦ by
        have hq₀ : ((outerChartStart n, x) : OuterChartPoint) ∈
            outerChartBand (outerChartStart n) (Y i) :=
          ⟨⟨by linarith, by linarith⟩, H.subset i (hYY i hx)⟩
        have h₁ : (fun q : OuterChartPoint ↦ layer (ε i ^ 2 * q.1, q.2) - ε i ^ 2 *
            (outerLayerDefect (G i) q + outerChartCut (χ₂ i) (Cc i) q.2)) =ᶠ[𝓝
              ((outerChartStart n, x) : OuterChartPoint)] fun q ↦ ε i ^ 3 • r i₀ q := by
          have h₃ : {q : OuterChartPoint | q.1 ∈ Ioo (outerChartStart n - 1 / 2)
              (outerChartStart n + 1 / 2) ∧ q.2.1 ∈ Y₂ i} ∈
                𝓝 ((outerChartStart n, x) : OuterChartPoint) :=
            ((isOpen_Ioo.preimage continuous_fst).inter
              ((hY₂ i).preimage continuous_snd.fst)).mem_nhds
                ⟨⟨by linarith, by linarith⟩, hx⟩
          filter_upwards [h₃] with q hq
          have h₄ : ((ε i ^ 2 * q.1, q.2) : OuterChartPoint) ∈
              outerChartCollarSet (outerChartStart n) (ε i) (Y₂ i) := by
            refine ⟨?_, hq.2⟩
            change ε i ^ 2 * q.1 / ε i ^ 2 ∈ _
            rw [hdiv]
            exact hq.1
          have h₅ : layer (ε i ^ 2 * q.1, q.2) = F₀ (ε i ^ 2 * q.1 / ε i ^ 2, q.2) :=
            outerChartCollar_eq h₂ hφ₁ i (ε i) F₀ h₄
          rw [h₅, hdiv, h₂.cut_eq i (Cc i) hq.2, smul_eq_mul]
          exact add_sub_cancel_left _ _
        have h₆ := iteratedFDeriv_const_smul_apply' (i := k) (a := ε i ^ 3)
          (x := ((outerChartStart n, x) : OuterChartPoint)) (((hr 0).1 i₀).contDiffAt
            ((isOpen_outerChartBand (H.entry.isOpen i)).mem_nhds hq₀) |>.of_le
              (show (k : ℕ∞ω) ≤ ∞ by simp))
        change ‖iteratedFDeriv ℝ k (fun q : OuterChartPoint ↦ layer (ε i ^ 2 * q.1, q.2) -
          ε i ^ 2 * (outerLayerDefect (G i) q + outerChartCut (χ₂ i) (Cc i) q.2)) _‖ ≤ _
        rw [(h₁.iteratedFDeriv ℝ k).eq_of_nhds, h₆, norm_smul, Real.norm_of_nonneg
          (pow_pos hε.1 3).le, mul_comm]
        refine mul_le_mul_of_nonneg_right (((hCr k hk i₀ _ hq₀).trans (le_abs_self _)).trans ?_)
          (pow_pos hε.1 3).le
        linarith
      gradient_word := fun v u hu ↦ by
        have h₀ : EqOn gap (fun q ↦ g (q.1 / ε i ^ 2, q.2))
            (outerChartCollarSet (outerChartStart n) (ε i) (Y₂ i)) :=
          outerChartCollar_eq h₂ hφ₁ i (ε i) g
        have h₁ : EqOn (fun q ↦ π v q - (ε i)⁻¹ * outerDir (F.Y (ε i) v) gap q)
            (fun q ↦ π v q - (ε i)⁻¹ * outerDir (F.Y (ε i) v)
              (fun q ↦ g (q.1 / ε i ^ 2, q.2)) q)
                (outerChartCollarSet (outerChartStart n) (ε i) (Y₂ i)) := fun q hq ↦ by
          have h₃ : gap =ᶠ[𝓝 q] fun q ↦ g (q.1 / ε i ^ 2, q.2) :=
            h₀.eventuallyEq_of_mem (hU.mem_nhds hq)
          dsimp only
          unfold outerDir inwardTraceDirectional
          rw [h₃.fderiv_eq]
        change |outerChartWord (outerChartLetter (ε i)) (u.map some) (fun q ↦ π v q -
          (ε i)⁻¹ * outerDir (F.Y (ε i) v) gap q) _| ≤ _
        rw [outerChartWord_congr_of_isOpen hU h₁ _ hx₀]
        refine (hπ₁ v u hu).trans (mul_le_mul_of_nonneg_right ?_ (pow_pos hε.1 4).le)
        linarith [abs_nonneg Cr]
      gap_eq := fun y ↦ by
        change φ (ε i ^ 2 * outerChartStart n / ε i ^ 2) * χ₂ i y.1 *
          g (ε i ^ 2 * outerChartStart n / ε i ^ 2, y) =
            ε i ^ 4 * (χ₂ i y.1 * μ i₀ y.1) + ε i ^ 5 * (χ₂ i y.1 * ρ i₀ y)
        rw [hdiv, hφ₁ _ ⟨by linarith, by linarith⟩, one_mul]
        by_cases hy : y.1 ∈ Y₁ i
        · have h₁ : g (outerChartStart n, y) = _ := hgap i hi y hy
          rw [h₁]
          ring
        · rw [(h₂.eq_zero i _ hy).eq_of_nhds]
          ring
      mean_word := fun u hu ↦ (hCmb i₀ x u hu).trans (by linarith [abs_nonneg Cr])
      rest_word := fun u hu ↦ (hCqb i₀ x u hu).trans (by linarith [abs_nonneg Cr]) }

/-- Section 4.4, the matching at `s₀ = ε² R₀` with `R₀ = n + 2`. The constant `D` depends on `m` and
on the family, through the bounds of `Γ`, of the cutoffs and of `C₂`, but not on `n`, `T₀` or the
chart; the constant `T` may depend on `R₀`. For every chart with `ε ≤ e n` and all smooth unknowns
`w` and `π` of the difference system there are comparison functions with these unknowns which match
in the sense of `OuterInitialLayer.Matches` at every slow position in `Y₂ i` where the derivatives
of the unknowns through order `m` agree with those of the transition layer up to `T₀ ε³` for `w` and
`T₀ ε⁴` for `π`. This agreement is a hypothesis. -/
theorem exists_matches (m : ℕ) : ∃ D, 0 ≤ D ∧ ∀ n T₀, 0 ≤ T₀ → ∃ T, 0 ≤ T ∧
    ∀ i (hi : ε i ≤ e n) {w : OuterChartPoint → ℝ} {π : Fin 2 → OuterChartPoint → ℝ},
      ContDiff ℝ ∞ w → (∀ v, ContDiff ℝ ∞ (π v)) → ∃ L : OuterInitialLayer,
        L.w = w ∧ L.p (outerChartActualFrame N Λ) (ε i) = π ∧
        ∀ x : InwardTraceParameters, x.1 ∈ Y₂ i →
          (∀ u : List (Option BootLetter), u.length ≤ m →
            |outerChartWord (outerChartLetter (ε i)) u (fun q ↦ w q -
              outerChartVelocityGap N Λ ε lam Y₁ χ heat Γ E f ℓ X e ⟨(n, i), hi⟩
                (q.1 / ε i ^ 2, q.2)) (ε i ^ 2 * outerChartStart n, x)| ≤ T₀ * ε i ^ 3) →
          (∀ v, ∀ u : List BootLetter, u.length ≤ m →
            |outerChartWord (outerChartLetter (ε i)) (u.map some) (fun q ↦ π v q -
              (ε i)⁻¹ * outerDir ((outerChartActualFrame N Λ).Y (ε i) v) (fun q ↦
                outerChartPotentialGap N Λ ε lam Y₁ χ heat E f ℓ X e ⟨(n, i), hi⟩
                  (q.1 / ε i ^ 2, q.2)) q) (ε i ^ 2 * outerChartStart n, x)| ≤ T₀ * ε i ^ 4) →
          L.Matches m (ε i) (outerChartStart n) T Γmax D x := by
  have hC : OuterChartSlabBounded Y₁ (outerChartMatchConstant N Λ ε E
      (outerChartFirstInput N Λ ε lam Y₁ χ heat E f ℓ fun _ _ ↦ 0) Q₀ c₀) := fun k ↦
    (H.matchConstant_bounded hN hΛ hQ c₀ ℓ k).mono_set (fun i _ hz ↦ H.subset i hz)
      fun i _ hz ↦ H.subset i hz
  obtain ⟨D₁, hD₁, hD₁b⟩ := outerChart_finite_orders (m + 1) fun k hk ↦
    hΓ.extended_jets h₂ H.isOpen k hk
  choose D₂ hD₂ using h₂.cut_bounded H.isOpen hC
  let D := 1 + D₁ + ∑ k ∈ Finset.range (m + 1), |D₂ k|
  have hS₂ : 0 ≤ ∑ k ∈ Finset.range (m + 1), |D₂ k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hD : 1 ≤ D := by linarith
  refine ⟨D, by linarith, fun n T₀ hT₀ ↦ ?_⟩
  obtain ⟨T, hT, hL⟩ := H.exists_matches_of_bounds hN hΛ hX he hI hQ hY₂ hYY h₂ h₀₁ hΓ hγ m n hT₀
  refine ⟨T, hT, fun i hi {w π} hw hπ ↦ ?_⟩
  obtain ⟨L, hLw, hLp, hLm⟩ := hL i hi hw hπ
  refine ⟨L, hLw, hLp, fun x hx ↦ hLm D hD (fun k h₁ hk z ↦
    (hD₁b k h₁ hk i z).trans (by linarith)) (fun k hk z ↦ ?_) x hx⟩
  refine ((hD₂ k i z).trans (le_abs_self _)).trans ((Finset.single_le_sum
    (f := fun k ↦ |D₂ k|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans ?_)
  linarith

end OuterChartArrival

end NLW
