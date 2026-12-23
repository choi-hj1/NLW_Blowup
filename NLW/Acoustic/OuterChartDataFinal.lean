module

public import NLW.Acoustic.OuterChartDataMatchedControl

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The bootstrap bounds with matched initial data

Section 4.4, (4.23). The matching at `s₀ = ε² R₀` is proved for the outgoing data constructed from
the inward potential and the transition layer, assuming the arrival data and the bounds of the
layer. The bootstrap bounds are conditional: the existence of an exact solution of the flat equation
and its closeness to the layer at the initial section are hypotheses.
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

/-- Section 4.4, (4.23), with matched data. The order of the constants is: the clamp and the
transport bound `κ`; the reach constant `C`; `Q` and `Rmin`; the initial radius `R₀ = n + 2`; the
closeness constant `T₀`; and then `ε₁`. The chart, the envelope and the scale come last. For an
exact solution `G` of the flat equation over an open region of `(ε², 13 / 8)` times `Y₂ i` which
contains the closure of the shrinking disks up to `s ≤ 3 / 2`, and which is close to the transition
layer through order `j + 1` on the initial disk, the differences to the outgoing data satisfy the
bounds on these disks. The existence of `G` and its closeness to the layer are hypotheses. -/
theorem exists_matched_control (j : ℕ) (hj : 8 ≤ j) : ∃ χ' : ℝ → ℝ, ∃ κ : ℝ,
    ∀ C, 4 ≤ C → 3 * κ ≤ C → ∃ Q ≥ (0 : ℝ), ∃ Rmin ≥ (1 : ℝ), ∀ n, Rmin ≤ outerChartStart n →
      ∀ T₀ ≥ (0 : ℝ), ∃ ε₁ > (0 : ℝ), ∀ i (hi : ε i ≤ e n), ε i ≤ ε₁ →
        ∀ {U : Set (ℝ × (ℝ × ℝ))} {W : Set OuterChartPoint} {G : OuterChartPoint → ℝ}
          {r s : ℝ} {o : ℝ × ℝ}, IsOpen U →
        (∀ x ∈ U, x.1 ∈ Ioo (ε i ^ 2) (13 / 8) ∧ x.2 ∈ Y₂ i) →
        let I := outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e ⟨(n, i), hi⟩
        let O := outerChartActual N Λ (ε i) I (g ⟨(n, i), hi⟩) χ'
        let F := outerChartActualFrame N Λ
        let s₀ := ε i ^ 2 * outerChartStart n
        OuterChartExact O F (ε i) (ε i ^ 2 * ℓ) U W G →
        s₀ < s → s ≤ 3 / 2 → 3 + 4 * C ≤ r →
        closure {x : ℝ × (ℝ × ℝ) | x.1 ∈ Icc s₀ s ∧
          bootLevel C (ε i) (outerChartStart n) r x.1 < -bootRadius o x.2} ⊆ U →
        (∀ x ∈ bootSlabDisk C (ε i) (outerChartStart n) r o s₀,
          OuterChartCloseAt N Λ ε E X Γ O G (j + 1) T₀ n i (outerChartSection x)) →
        ∃ (w : OuterChartPoint → ℝ) (π : Fin 2 → OuterChartPoint → ℝ) (V : Set (ℝ × (ℝ × ℝ))),
          IsOpen V ∧ (∀ t ∈ Icc s₀ s, ∀ x ∈ bootSlabDisk C (ε i) (outerChartStart n) r o t,
            (t, x.2) ∈ V) ∧
          (∀ z, outerChartSlowPoint z ∈ V →
            w z = O.graphDifference (ε i) (OuterProfile.radialVelocity G)
              (OuterProfile.radialVelocity (outerChartPhysical N Λ (ε i) I)) z ∧
            ∀ v, π v z = outerDir (F.Y (ε i) v) (O.graphDifference (ε i) G
              (outerChartPhysical N Λ (ε i) I)) z / ε i) ∧
          ∀ t ∈ Icc s₀ s, (O.jetSystem F (ε i) (10 * N) w π).IsOutControl Q (ε i) C
            (outerChartStart n) r o j t := by
  obtain ⟨χ', κ, hctrl⟩ := exists_outerChartActual_control hI hN hΛ hg j hj
  obtain ⟨D, hD, hm⟩ := H.exists_matches hN hΛ hX he hI hQ hY₂ hYY h₂ h₀₁ hΓ hγ (j + 1)
  refine ⟨χ', κ, fun C hC hCκ ↦ ?_⟩
  obtain ⟨Q, hQ₀, Rmin, hRmin, hR⟩ := hctrl C hC hCκ (hΓ.pos.trans_le hγ) hD
  refine ⟨Q, hQ₀, Rmin, hRmin, fun n hn T₀ hT₀ ↦ ?_⟩
  obtain ⟨T, hT, hL⟩ := hm n T₀ hT₀
  obtain ⟨ε₁, hε₁, hc⟩ := hR (outerChartStart n) hn T hT
  refine ⟨ε₁, hε₁, ?_⟩
  intro i hi hi₁ U W G r s o hU hUa I O F s₀ hEx hs hs' hr hK hclose
  let p : OuterChartIndexed e ε := ⟨(n, i), hi⟩
  have hε := H.entry.small i
  obtain ⟨w, π, V, hw, hπ, hV, hin, hag, hfin⟩ := hc p hi₁ hU
    (fun x hx ↦ ⟨(hUa x hx).1, hYY i (hUa x hx).2⟩) hEx hs hs' hr hK
  obtain ⟨L, hLw, hLp, hLm⟩ := hL i hi hw hπ
  refine ⟨w, π, V, hV, hin, hag, hfin L hLw hLp fun x hx ↦ ?_⟩
  have hxU : ((s₀, x.2) : ℝ × (ℝ × ℝ)) ∈ U := hK (subset_closure ⟨⟨le_rfl, hs.le⟩, hx⟩)
  have hxV : ((s₀, x.2) : ℝ × (ℝ × ℝ)) ∈ V := hin s₀ ⟨le_rfl, hs.le⟩ x hx
  let S : Set OuterChartPoint := (outerChartSlowPoint ⁻¹' (V ∩ U)) ∩
    outerChartCollarSet (outerChartStart n) (ε i) (Y₂ i)
  have hS : IsOpen S := ((hV.inter hU).preimage contDiff_outerChartSlowPoint.continuous).inter
    (isOpen_outerChartCollarSet _ _ (hY₂ i))
  have hx₀ : ((s₀, outerChartSection x) : OuterChartPoint) ∈ S := by
    refine ⟨⟨hxV, hxU⟩, ?_, (hUa _ hxU).2⟩
    change ε i ^ 2 * outerChartStart n / ε i ^ 2 ∈ _
    rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hε.1.ne')]
    exact ⟨by linarith, by linarith⟩
  have hSb (q) (hq : q ∈ S) : ((q.1 / ε i ^ 2, q.2) : OuterChartPoint) ∈
      outerChartBand (outerChartStart n) (Y₁ i) :=
    ⟨⟨by linarith [hq.2.1.1], by linarith [hq.2.1.2]⟩, hYY i hq.2.2⟩
  have hOs : ContDiff ℝ ∞ O.Q := (outerChartRise_bounded (n := 0) hI hN hΛ hg).1 p
  refine hLm (outerChartSection x) (hUa _ hxU).2 (fun u hu ↦ ?_) fun v u hu ↦ ?_
  · have h₁ : EqOn (fun q ↦ w q - outerChartVelocityGap N Λ ε lam Y₁ χ heat Γ E f ℓ X e p
        (q.1 / ε i ^ 2, q.2)) (fun q ↦ OuterProfile.radialVelocity G (O.graphPoint (ε i) q) -
          outerChartLayerVelocity ε E X (fun i z ↦ Γ i z.1) n i (q.1 / ε i ^ 2, q.2)) S :=
      fun q hq ↦ by
        have h₃ := H.velocity_difference hN hΛ hX he hI hG (Γ := Γ) χ' p (hSb q hq) G
        dsimp only
        rw [(hag q hq.1.1).1]
        exact h₃
    rw [outerChartWord_congr_of_isOpen hS h₁ u hx₀]
    exact (hclose x hx).velocity u hu
  · have h₁ : EqOn (fun q ↦ π v q - (ε i)⁻¹ * outerDir ((outerChartActualFrame N Λ).Y (ε i) v)
        (fun q ↦ outerChartPotentialGap N Λ ε lam Y₁ χ heat E f ℓ X e p (q.1 / ε i ^ 2, q.2)) q)
        (fun q ↦ (ε i)⁻¹ * outerDir ((outerChartActualFrame N Λ).Y (ε i) v)
          (fun q ↦ G (O.graphPoint (ε i) q) -
            outerChartLayerPotential ε E X n i (q.1 / ε i ^ 2, q.2)) q) S := fun q hq ↦ by
      have h₃ := H.gradient_difference hN hΛ hX he hI hG χ' p hS hSb hEx.isOpen hEx.smooth hOs
        (fun q hq ↦ hEx.mem q hq.1.2) ((outerChartActualFrame N Λ).Y (ε i) v) hq
      dsimp only
      rw [(hag q hq.1.1).2 v]
      exact h₃
    rw [outerChartWord_congr_of_isOpen hS h₁ _ hx₀]
    exact (hclose x hx).gradient v u hu

end OuterChartArrival

end NLW
