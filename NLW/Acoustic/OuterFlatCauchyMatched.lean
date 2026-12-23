module

public import NLW.Acoustic.OuterFlatCauchyActual
public import NLW.Acoustic.OuterChartDataMatchedControl

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact outgoing solution with data close to the transition layer

Section 4.4, Proposition 4.6, with data matched to the transition layer, for the outgoing potential
built from an arrival. This is conditional: smooth periodic data with a size bound are given, and it
is assumed that every exact solution with these data on a short interval is close to the layer at
`s₀ = ε² R₀`. Then there is an exact solution up to `s = 3 / 2` with these data and with the bounds
(4.23).
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

variable {P : Type*} {N Λ : ℕ} {ε : P → ℝ} {lam : P → ℝ × ℝ → ℝ}
  {Y₂ Y₁ Y : P → Set (ℝ × ℝ)} {χ χ₂ heat Γ : P → ℝ × ℝ → ℝ} {E : OuterChartEntry P}
  {f Q₀ : P → InwardTraceParameters → ℝ} {c₀ γ₀ Γmax ℓ : ℝ} {X : OuterChartTransition P}
  {e : ℕ → ℝ} {g : OuterChartIndexed e ε → OuterChartShift}

namespace OuterChartArrival

variable (H : OuterChartArrival N Λ ε lam Y₁ Y χ heat E f) (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ)
  (hX : OuterChartTransitionBounds ε Y Q₀ c₀ X) (he : ∀ n, e n ≤ X.threshold n)
  (hI : OuterChartInputBounds (fun p : OuterChartIndexed e ε ↦ ε p.1.2)
    (outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e))
  (hG : OuterChartGraphsAgree N Λ ε Y₁ X e (outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e) g)
  (hQ : OuterChartSlabBounded Y Q₀) (hY₂ : ∀ i, IsOpen (Y₂ i)) (hYY : ∀ i, Y₂ i ⊆ Y₁ i)
  (h₂ : OuterChartCutoffs Y₂ Y₁ χ₂) (h₀₁ : ∀ i y, χ₂ i y ∈ Icc (0 : ℝ) 1)
  (hΓ : OuterChartDensity Y₁ Γ γ₀ Γmax) (hγ : γ₀ ≤ Γmax)
  (hg : OuterChartShiftBounds N Λ (fun p : OuterChartIndexed e ε ↦ ε p.1.2)
    (fun p ↦ ε p.1.2 ^ 2) (outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e) g)
include H hN hΛ hX he hI hG hQ hY₂ hYY h₂ h₀₁ hΓ hγ hg

/-- Section 4.4, Proposition 4.6, with the exact solution constructed and with data matched to the
transition layer. The order of the constants is: the clamp and the transport bound `κ`; the reach
constant `C`; `Q` and `Rmin`, after the constant `B₀` of the size of the data; the initial radius
`R₀ = n + 2`; the closeness constant `T₀`; and then `ε₁`. The chart, the envelope and the scale come
last. The data are the differences `w₀`, `g₀` at `s₀ = ε² R₀` of the velocity and of the potential
to the outgoing ones. The hypothesis `hclose` says that every exact solution with these data on a
short interval is close to the transition layer through order `j + 1` on the initial disk, including
the derivatives in `s`. The existence up to `s = 3 / 2` is proved. The properties of the profiles
with the clamp `χ'` are part of the conclusion. -/
theorem exists_matched_exact_bounds (j : ℕ) (hj : 22 ≤ j) : ∃ χ' : ℝ → ℝ, ∃ κ : ℝ,
    (∃ ε₂, OuterChartActualProfile N Λ (fun p : OuterChartIndexed e ε ↦ ε p.1.2) (fun p ↦ ε p.1.2 ^ 2)
      (outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e) g χ' ε₂) ∧
    ∀ C, 4 ≤ C → 3 * κ ≤ C → ∀ B₀ ≥ (0 : ℝ), ∃ Q ≥ (0 : ℝ), ∃ Rmin ≥ (1 : ℝ),
      ∀ n, Rmin ≤ outerChartStart n → ∀ T₀ ≥ (0 : ℝ), ∃ ε₁ > (0 : ℝ),
        ∀ i (hi : ε i ≤ e n), ε i ≤ ε₁ → ∀ {r : ℝ} {o : ℝ × ℝ}, 5 + 4 * C ≤ r →
        (∀ y, bootRadius o y < r → y ∈ Y₂ i) →
        let I := outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e ⟨(n, i), hi⟩
        let O := outerChartActual N Λ (ε i) I (g ⟨(n, i), hi⟩) χ'
        let F := outerChartActualFrame N Λ
        let Gout := outerChartPhysical N Λ (ε i) I
        let s₀ := ε i ^ 2 * outerChartStart n
        ∀ {w₀ g₀ : InwardTraceParameters → ℝ}, ContDiff ℝ ∞ w₀ →
        (OuterChartPeriodic fun z ↦ w₀ z.2) → ContDiff ℝ ∞ g₀ → (OuterChartPeriodic fun z ↦ g₀ z.2) →
        (∀ Y : InwardTraceParameters, bootRadius o Y.1 < r →
          |w₀ Y| ≤ B₀ * (ε i ^ 2 * ChartSystem.layerLog (outerChartStart n))) →
        (∀ {s : ℝ} {G : OuterChartPoint → ℝ} {W : Set OuterChartPoint} {w : OuterChartPoint → ℝ}
          {p : Fin 2 → OuterChartPoint → ℝ}, s₀ < s → s ≤ 3 / 2 →
          IsExactOutgoing O F (ε i) (ε i ^ 2 * ℓ) C (outerChartStart n) o (r - 1) (ε i ^ 2) (13 / 8) s
            Gout w₀ g₀ G W w p →
          ∀ x ∈ bootSlabDisk C (ε i) (outerChartStart n) (r - 1) o s₀,
            OuterChartCloseAt N Λ ε E X Γ O G (j + 1) T₀ n i (outerChartSection x)) →
        ∃ G W w p, IsExactOutgoing O F (ε i) (ε i ^ 2 * ℓ) C (outerChartStart n) o (r - 2) (ε i ^ 2)
            (13 / 8) (3 / 2) Gout w₀ g₀ G W w p ∧
          (∀ t ∈ Icc s₀ (3 / 2), ∀ Y : InwardTraceParameters,
            Y.1 ∈ slowDisk C (ε i) (outerChartStart n) (r - 2) o t → |w (t, Y)| ≤ 1 / 4) ∧
          ∀ t ∈ Icc s₀ (3 / 2), (O.jetSystem F (ε i) (10 * N) w p).IsOutControl Q (ε i) C
            (outerChartStart n) (r - 2) o j t := by
  obtain ⟨χ', κ, hprof, hex⟩ := exists_outerChartActual_exact_bounds hI hN hΛ hg j hj
  obtain ⟨D, hD, hm⟩ := H.exists_matches hN hΛ hX he hI hQ hY₂ hYY h₂ h₀₁ hΓ hγ (j + 1)
  refine ⟨χ', κ, hprof, fun C hC hCκ B₀ hB₀ ↦ ?_⟩
  obtain ⟨Q, hQ₀, Rmin, hRmin, hR⟩ := hex C hC hCκ (hΓ.pos.trans_le hγ) hD hB₀
  refine ⟨Q, hQ₀, Rmin, hRmin, fun n hn T₀ hT₀ ↦ ?_⟩
  obtain ⟨T, hT, hL⟩ := hm n T₀ hT₀
  obtain ⟨ε₁, hε₁, hc⟩ := hR (outerChartStart n) hn T hT
  refine ⟨ε₁, hε₁, ?_⟩
  intro i hi hi₁ r o hr hdisk I O F Gout s₀ w₀ g₀ hw₀ hw₀p hg₀ hg₀p hsize hclose
  let p : OuterChartIndexed e ε := ⟨(n, i), hi⟩
  have hε := H.entry.small i
  have hε2 : 0 < ε i ^ 2 := pow_pos hε.1 2
  have hstart : 1 < outerChartStart n := by
    unfold outerChartStart
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hs₀ : ε i ^ 2 < s₀ := lt_mul_of_one_lt_right hε2 hstart
  refine hc p hi₁ hs₀ hr (fun y hy ↦ hYY i (hdisk y hy)) hw₀ hw₀p hg₀ hg₀p hsize ?_
  intro s G W w π hs hs' hE
  obtain ⟨L, hLw, hLp, hLm⟩ := hL i hi hE.smooth_w hE.smooth_p
  refine ⟨L, hLw, hLp, fun x hx ↦ ?_⟩
  -- The neighborhood of the initial point.
  have hxr : bootRadius o x.2 < r - 1 := by
    rw [bootSlabDisk_eq] at hx
    have k : bootRadius o x.2 < r - 1 - outgoingReach C (ε i) (outerChartStart n)
      (ε i ^ 2 * outerChartStart n) := mem_chartDisk.mp hx
    rwa [outgoingReach_initial, sub_zero] at k
  have hxY : x.2 ∈ Y₂ i := hdisk _ (hxr.trans (sub_one_lt r))
  let S : Set OuterChartPoint := (outerChartSlowPoint ⁻¹' slowCylinder o (r - 1) (ε i ^ 2) (13 / 8)) ∩
    outerChartCollarSet (outerChartStart n) (ε i) (Y₂ i)
  have hS : IsOpen S := ((isOpen_slowCylinder o _ _ _).preimage
    contDiff_outerChartSlowPoint.continuous).inter (isOpen_outerChartCollarSet _ _ (hY₂ i))
  have hx₀ : ((s₀, outerChartSection x) : OuterChartPoint) ∈ S := by
    refine ⟨⟨⟨hs₀, (hs.trans_le hs').trans (by norm_num)⟩, hxr⟩, ?_, hxY⟩
    change ε i ^ 2 * outerChartStart n / ε i ^ 2 ∈ _
    rw [mul_div_cancel_left₀ _ hε2.ne']
    exact ⟨by linarith, by linarith⟩
  have hSb (q) (hq : q ∈ S) : ((q.1 / ε i ^ 2, q.2) : OuterChartPoint) ∈
      outerChartBand (outerChartStart n) (Y₁ i) :=
    ⟨⟨by linarith [hq.2.1.1], by linarith [hq.2.1.2]⟩, hYY i hq.2.2⟩
  have hOs : ContDiff ℝ ∞ O.Q := (outerChartRise_bounded (n := 0) hI hN hΛ hg).1 p
  have hcl := hclose hs hs' hE x hx
  refine hLm (outerChartSection x) hxY (fun u hu ↦ ?_) fun v u hu ↦ ?_
  · have h₁ : EqOn (fun q ↦ w q - outerChartVelocityGap N Λ ε lam Y₁ χ heat Γ E f ℓ X e p
        (q.1 / ε i ^ 2, q.2)) (fun q ↦ OuterProfile.radialVelocity G (O.graphPoint (ε i) q) -
          outerChartLayerVelocity ε E X (fun i z ↦ Γ i z.1) n i (q.1 / ε i ^ 2, q.2)) S :=
      fun q hq ↦ by
        have h₃ := H.velocity_difference hN hΛ hX he hI hG (Γ := Γ) χ' p (hSb q hq) G
        dsimp only
        rw [hE.velocity q hq.1]
        exact h₃
    rw [outerChartWord_congr_of_isOpen hS h₁ u hx₀]
    exact hcl.velocity u hu
  · have h₁ : EqOn (fun q ↦ π v q - (ε i)⁻¹ * outerDir ((outerChartActualFrame N Λ).Y (ε i) v)
        (fun q ↦ outerChartPotentialGap N Λ ε lam Y₁ χ heat E f ℓ X e p (q.1 / ε i ^ 2, q.2)) q)
        (fun q ↦ (ε i)⁻¹ * outerDir ((outerChartActualFrame N Λ).Y (ε i) v)
          (fun q ↦ G (O.graphPoint (ε i) q) -
            outerChartLayerPotential ε E X n i (q.1 / ε i ^ 2, q.2)) q) S := fun q hq ↦ by
      have h₃ := H.gradient_difference hN hΛ hX he hI hG χ' p hS hSb hE.exact.isOpen
        hE.exact.smooth hOs (fun q hq ↦ hE.mem q hq.1) ((outerChartActualFrame N Λ).Y (ε i) v) hq
      dsimp only
      rw [hE.gradient q hq.1 v]
      exact h₃
    rw [outerChartWord_congr_of_isOpen hS h₁ _ hx₀]
    exact hcl.gradient v u hu

/-- The conclusion of `exists_matched_exact_bounds` without the properties of the profiles. -/
theorem exists_matched_exact (j : ℕ) (hj : 22 ≤ j) : ∃ χ' : ℝ → ℝ, ∃ κ : ℝ,
    ∀ C, 4 ≤ C → 3 * κ ≤ C → ∀ B₀ ≥ (0 : ℝ), ∃ Q ≥ (0 : ℝ), ∃ Rmin ≥ (1 : ℝ),
      ∀ n, Rmin ≤ outerChartStart n → ∀ T₀ ≥ (0 : ℝ), ∃ ε₁ > (0 : ℝ),
        ∀ i (hi : ε i ≤ e n), ε i ≤ ε₁ → ∀ {r : ℝ} {o : ℝ × ℝ}, 5 + 4 * C ≤ r →
        (∀ y, bootRadius o y < r → y ∈ Y₂ i) →
        let I := outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e ⟨(n, i), hi⟩
        let O := outerChartActual N Λ (ε i) I (g ⟨(n, i), hi⟩) χ'
        let F := outerChartActualFrame N Λ
        let Gout := outerChartPhysical N Λ (ε i) I
        let s₀ := ε i ^ 2 * outerChartStart n
        ∀ {w₀ g₀ : InwardTraceParameters → ℝ}, ContDiff ℝ ∞ w₀ →
        (OuterChartPeriodic fun z ↦ w₀ z.2) → ContDiff ℝ ∞ g₀ → (OuterChartPeriodic fun z ↦ g₀ z.2) →
        (∀ Y : InwardTraceParameters, bootRadius o Y.1 < r →
          |w₀ Y| ≤ B₀ * (ε i ^ 2 * ChartSystem.layerLog (outerChartStart n))) →
        (∀ {s : ℝ} {G : OuterChartPoint → ℝ} {W : Set OuterChartPoint} {w : OuterChartPoint → ℝ}
          {p : Fin 2 → OuterChartPoint → ℝ}, s₀ < s → s ≤ 3 / 2 →
          IsExactOutgoing O F (ε i) (ε i ^ 2 * ℓ) C (outerChartStart n) o (r - 1) (ε i ^ 2) (13 / 8) s
            Gout w₀ g₀ G W w p →
          ∀ x ∈ bootSlabDisk C (ε i) (outerChartStart n) (r - 1) o s₀,
            OuterChartCloseAt N Λ ε E X Γ O G (j + 1) T₀ n i (outerChartSection x)) →
        ∃ G W w p, IsExactOutgoing O F (ε i) (ε i ^ 2 * ℓ) C (outerChartStart n) o (r - 2) (ε i ^ 2)
            (13 / 8) (3 / 2) Gout w₀ g₀ G W w p ∧
          (∀ t ∈ Icc s₀ (3 / 2), ∀ Y : InwardTraceParameters,
            Y.1 ∈ slowDisk C (ε i) (outerChartStart n) (r - 2) o t → |w (t, Y)| ≤ 1 / 4) ∧
          ∀ t ∈ Icc s₀ (3 / 2), (O.jetSystem F (ε i) (10 * N) w p).IsOutControl Q (ε i) C
            (outerChartStart n) (r - 2) o j t := by
  obtain ⟨χ', κ, -, hmain⟩ := H.exists_matched_exact_bounds hN hΛ hX he hI hG hQ hY₂ hYY h₂ h₀₁ hΓ hγ hg j hj
  exact ⟨χ', κ, hmain⟩

end OuterChartArrival

end NLW
