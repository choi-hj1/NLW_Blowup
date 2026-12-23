module

public import NLW.Acoustic.OuterChartDataLayerClose
public import NLW.Acoustic.OuterChartDataLayerData
public import NLW.Acoustic.OuterFlatCauchyExact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact solutions with the layer data start from the transition layer

Section 4.4. For an exact outgoing solution over the shrinking disks whose data at `s₀` are the
differences of the transition layer to the outgoing fields, cut off in the slow position, the
potential and the velocity on the section `s = s₀` are those of the transition layer over the
initial disk. The assumptions are those of `startsFrom_of_exact`.
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

variable {P : Type*} {N Λ : ℕ} {ε : P → ℝ} {lam : P → ℝ × ℝ → ℝ}
  {Y₂ Y₁ Y : P → Set (ℝ × ℝ)} {χ χ₂ heat Γ : P → ℝ × ℝ → ℝ} {E : OuterChartEntry P}
  {f Q₀ : P → InwardTraceParameters → ℝ} {c₀ ℓ : ℝ} {X : OuterChartTransition P}
  {e : ℕ → ℝ} {g : OuterChartIndexed e ε → OuterChartShift}

/-- The points of the shrinking disks just after the initial time. -/
private theorem slowCone_eventually {C e R₀ r s : ℝ} {o : ℝ × ℝ} (he : 0 < e) (hR : 0 < R₀)
    (hs : e ^ 2 * R₀ < s) {x : InwardTraceParameters} (hx : bootRadius o x.1 < r) :
    ∀ᶠ q in 𝓝 ((e ^ 2 * R₀, x) : OuterChartPoint), e ^ 2 * R₀ < q.1 →
      outerChartSlowPoint q ∈ slowCone C e R₀ o r s := by
  have h₀ : 0 < e ^ 2 * R₀ := by positivity
  have h₁ : ContinuousAt (outgoingReach C e R₀) (e ^ 2 * R₀) :=
    (hasDerivAt_outgoingReach he hR h₀).continuousAt
  have h₂ : ContinuousAt (fun q : OuterChartPoint ↦ outgoingReach C e R₀ q.1)
      ((e ^ 2 * R₀, x) : OuterChartPoint) :=
    ContinuousAt.comp (g := outgoingReach C e R₀) (f := fun q : OuterChartPoint ↦ q.1)
      (x := ((e ^ 2 * R₀, x) : OuterChartPoint)) h₁ continuousAt_fst
  have h₃ : ContinuousAt (fun q : OuterChartPoint ↦
      r - outgoingReach C e R₀ q.1 - bootRadius o q.2.1) ((e ^ 2 * R₀, x) : OuterChartPoint) :=
    (h₂.const_sub r).sub ((continuous_bootRadius o).comp continuous_snd.fst).continuousAt
  have h₄ : 0 < r - outgoingReach C e R₀ (e ^ 2 * R₀) - bootRadius o x.1 := by
    rw [outgoingReach_initial]
    linarith
  filter_upwards [h₃.eventually (lt_mem_nhds h₄),
    continuousAt_fst.eventually (gt_mem_nhds hs)] with q hq hq' hlt
  refine ⟨⟨hlt, hq'⟩, ?_⟩
  change bootRadius o q.2.1 < r - outgoingReach C e R₀ q.1
  linarith

namespace OuterChartArrival

variable (H : OuterChartArrival N Λ ε lam Y₁ Y χ heat E f) (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ)
  (hX : OuterChartTransitionBounds ε Y Q₀ c₀ X) (he : ∀ n, e n ≤ X.threshold n)
  (hI : OuterChartInputBounds (fun p : OuterChartIndexed e ε ↦ ε p.1.2)
    (outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e)) (h₂ : OuterChartCutoffs Y₂ Y₁ χ₂)
  (hYY : ∀ i, Y₂ i ⊆ Y₁ i)
  (hG : OuterChartGraphsAgree N Λ ε Y₁ X e (outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e) g)
include H hN hΛ hX he hI h₂ hYY hG

/-- An exact outgoing solution over the shrinking disks of initial radius `r`, on which the slow
positions lie in `Y₂ i`, with the data `outerChartStartVelocity` and `outerChartStartPotential`,
starts from the transition layer at every point of the initial disk. -/
theorem startsFrom_of_exact (χ' : ℝ → ℝ) (p : OuterChartIndexed e ε) {C r s : ℝ} {o : ℝ × ℝ}
    {G : OuterChartPoint → ℝ} {W : Set OuterChartPoint} {w : OuterChartPoint → ℝ}
    {π : Fin 2 → OuterChartPoint → ℝ} (hs : ε p.1.2 ^ 2 * outerChartStart p.1.1 < s)
    (hs' : s ≤ 3 / 2) (hdisk : ∀ y, bootRadius o y < r → y ∈ Y₂ p.1.2)
    (hE : IsExactOutgoing (outerChartActual N Λ (ε p.1.2)
        (outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e p) (g p) χ') (outerChartActualFrame N Λ)
          (ε p.1.2) (ε p.1.2 ^ 2 * ℓ) C (outerChartStart p.1.1) o r (ε p.1.2 ^ 2) (13 / 8) s
            (outerChartPhysical N Λ (ε p.1.2) (outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e p))
              (outerChartStartVelocity N Λ ε lam Y₁ χ χ₂ heat Γ E f ℓ X e p)
                (outerChartStartPotential N Λ ε lam Y₁ χ χ₂ heat E f ℓ X e p) G W w π)
    {x : InwardTraceParameters} (hx : bootRadius o x.1 < r) :
    OuterChartStartsFrom N Λ ε E X Γ ℓ (outerChartActual N Λ (ε p.1.2)
      (outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e p) (g p) χ') G p.1.1 p.1.2 x := by
  have hε := H.entry.small p.1.2
  have hε2 : 0 < ε p.1.2 ^ 2 := pow_pos hε.1 2
  have hR : 1 < outerChartStart p.1.1 := by
    unfold outerChartStart
    linarith only [Nat.cast_nonneg (α := ℝ) p.1.1]
  have hmem (y : InwardTraceParameters) (hy : bootRadius o y.1 < r) : outerChartSlowPoint
      ((ε p.1.2 ^ 2 * outerChartStart p.1.1, y) : OuterChartPoint) ∈
        slowCylinder o r (ε p.1.2 ^ 2) (13 / 8) :=
    ⟨⟨lt_mul_of_one_lt_right hε2 hR, (hs.trans_le hs').trans (by norm_num)⟩, hy⟩
  have hun : ε p.1.2 ^ 2 * outerChartStart p.1.1 / ε p.1.2 ^ 2 = outerChartStart p.1.1 :=
    mul_div_cancel_left₀ _ hε2.ne'
  have hband (y : InwardTraceParameters) (hy : bootRadius o y.1 < r) :
      ((ε p.1.2 ^ 2 * outerChartStart p.1.1 / ε p.1.2 ^ 2, y) : OuterChartPoint) ∈
        outerChartBand (outerChartStart p.1.1) (Y₁ p.1.2) := by
    rw [hun]
    exact ⟨⟨by linarith, by linarith⟩, hYY _ (hdisk _ hy)⟩
  have hnear : ∀ᶠ y : InwardTraceParameters in 𝓝 x, bootRadius o y.1 < r :=
    ((continuous_bootRadius o).comp continuous_fst).continuousAt.eventually (gt_mem_nhds hx)
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [hE.exact.isOpen.mem_nhds (hE.mem _ (hmem x hx))] with q hq
    exact hE.exact.smooth.contDiffAt (hE.exact.isOpen.mem_nhds hq)
  · filter_upwards [slowCone_eventually hε.1 (zero_lt_one.trans hR) hs hx] with q hq hlt
    exact hE.exact.flat q (hq hlt)
  · filter_upwards [hnear] with y hy
    have h₃ := hE.start_potential y hy
    have h₄ := H.physical_graphPoint hX he hG χ' p
      (q := (ε p.1.2 ^ 2 * outerChartStart p.1.1, y)) (hband y hy)
    have h₅ : outerChartStartPotential N Λ ε lam Y₁ χ χ₂ heat E f ℓ X e p y =
        outerChartPotentialGap N Λ ε lam Y₁ χ heat E f ℓ X e p (outerChartStart p.1.1, y) :=
      h₂.cut_eq _ _ (hdisk _ hy)
    unfold OuterProfile.graphDifference at h₃
    rw [h₄, h₅, hun] at h₃
    linarith
  · filter_upwards [hnear] with y hy
    have h₃ := hE.start_velocity y hy
    have h₄ := H.velocity_difference hN hΛ hX he hI hG (Γ := Γ) χ' p
      (q := (ε p.1.2 ^ 2 * outerChartStart p.1.1, y)) (hband y hy) G
    have h₅ : outerChartStartVelocity N Λ ε lam Y₁ χ χ₂ heat Γ E f ℓ X e p y =
        outerChartVelocityGap N Λ ε lam Y₁ χ heat Γ E f ℓ X e p (outerChartStart p.1.1, y) :=
      h₂.cut_eq _ _ (hdisk _ hy)
    rw [← hE.velocity _ (hmem y hy), h₃, h₅, hun, sub_self] at h₄
    linarith

omit hN hΛ hI h₂ hYY in
/-- Near the initial section the graphs of the outgoing problem are those of the layer. -/
theorem graphPoint_eventually (χ' : ℝ → ℝ) (p : OuterChartIndexed e ε)
    {x : InwardTraceParameters} (hx : x.1 ∈ Y₁ p.1.2) :
    ∀ᶠ q in 𝓝 ((ε p.1.2 ^ 2 * outerChartStart p.1.1, x) : OuterChartPoint),
      (outerChartActual N Λ (ε p.1.2) (outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e p) (g p)
        χ').graphPoint (ε p.1.2) q = outerChartHeightPoint (ε p.1.2) (X.graph p.1.1 p.1.2)
          (outerChartUnscaleTime (ε p.1.2) q) := by
  have hε := (H.entry.small p.1.2).1.ne'
  have h₁ : ∀ᶠ q in 𝓝 ((ε p.1.2 ^ 2 * outerChartStart p.1.1, x) : OuterChartPoint),
      outerChartUnscaleTime (ε p.1.2) q ∈ outerChartBand (outerChartStart p.1.1) (Y₁ p.1.2) :=
    OuterChartGerms.unscale_mem (isOpen_outerChartBand (H.isOpen _))
      ⟨⟨by linarith, by linarith⟩, hx⟩ hε
  filter_upwards [h₁] with q hq
  have h₃ := congrArg Prod.fst (H.unscale_graphPoint hX he hG χ' p hq).1
  refine Prod.ext ?_ rfl
  change (((outerChartActual N Λ (ε p.1.2) (outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e p)
    (g p) χ').graphPoint (ε p.1.2) q).1 - 1) / ε p.1.2 = ε p.1.2 * X.graph p.1.1 p.1.2
      (outerChartUnscaleTime (ε p.1.2) q) at h₃
  rw [div_eq_iff hε] at h₃
  change _ = 1 + ε p.1.2 ^ 2 * X.graph p.1.1 p.1.2 (outerChartUnscaleTime (ε p.1.2) q)
  linear_combination h₃

end OuterChartArrival

end NLW
