module

public import NLW.Acoustic.OuterChartDataStage
public import NLW.Acoustic.OuterChartDataFirst
import NLW.Acoustic.OuterChartDataEdge
import NLW.Angular.OutgoingApproximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The first free trace for a sequence of histories

Section 4.3. The function of the first free trace is determined by the inward potential at the
reference radius `κ = 1 - ε²`. It is the sum of the term of order `ε³` of the potential at `κ = 1`,
of the average of the scaled inward velocity between the two radii with the factor `-1/2`, and of
functions of the envelopes. For a sequence of histories with the same bounds of the traces,
restricted to small `ε`, its derivatives are bounded over all charts of the family which the
sequence forms.
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

universe u

/-- The outgoing potential without mean, source and traces at the reference radius. -/
private theorem bare_reference {N Λ : ℕ} (l : ℝ × ℝ → ℝ) (e : ℝ) (z : InwardTraceParameters) :
    outerChartPotential N Λ e (outerChartBare l) (-e, z) = -(e ^ 2 / 2) +
      e ^ 2 * outerChartPrimitiveSum N Λ l e (1 - e ^ 2) z +
        e ^ 3 * outgoingMixedPotential N Λ l e (1 - e ^ 2) z.1 z.2 := by
  have h₀ (b : Bool) : outerChartTrace (10 * N) Λ e ((outerChartBare l).c b) (-e, z) = 0 := by
    change (outgoingTraceSeries _ _ _ _ _ fun _ ↦ (0 : ℂ)).re = 0
    simp [outgoingTraceSeries]
  have hr : 1 + e * -e = 1 - e ^ 2 := by ring
  rw [outerChartPotential_eq]
  dsimp only
  rw [h₀, h₀, hr]
  change e / 2 * -e + 0 + 0 + e ^ 2 * outerChartPrimitiveSum N Λ l e (1 - e ^ 2) z +
    e ^ 3 * outgoingMixedPotential N Λ l e (1 - e ^ 2) z.1 z.2 + _ = _
  ring

/-- The interaction potential of a family of envelopes at the reference radius is bounded with all
derivatives. -/
private theorem mixed_reference {P : Type*} {N Λ : ℕ} {ε : P → ℝ} {lam : P → ℝ × ℝ → ℝ}
    (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1) (hl : OuterChartEnvelopes lam) (n : ℕ) :
    OuterChartJetBounded n (fun _ ↦ univ) (fun _ ↦ univ) fun i (z : InwardTraceParameters) ↦
      outgoingMixedPotential N Λ (lam i) (ε i) (1 - ε i ^ 2) z.1 z.2 := by
  have hb := (outerChartBare_bounds hε hl).mixed_bounded (n := n) hN hΛ
  have hs : OuterChartJetSlope n (fun _ : P ↦ (univ : Set InwardTraceParameters))
      (fun _ ↦ univ) fun i z ↦ ((-ε i, z) : OutgoingJetPoint) :=
    (OuterChartJetSlope.const fun i ↦ -ε i).prodMk (OuterChartJetSlope.linear (fun _ : P ↦
      ContinuousLinearMap.id ℝ InwardTraceParameters) fun _ ↦ le_rfl) (fun _ ↦ isOpen_univ)
        fun _ ↦ subset_rfl
  have hm (i : P) (z : InwardTraceParameters) :
      ((-ε i, z) : OutgoingJetPoint) ∈ outerChartJetDomain (ε i) := by
    have h₁ := hε i
    constructor <;> dsimp only <;> nlinarith
  refine (hb.comp_slope hs (fun _ ↦ isOpen_outerChartJetDomain _) (fun _ ↦ subset_rfl)
    (fun _ ↦ isOpen_univ) (fun _ ↦ subset_rfl) (fun i z _ ↦ hm i z) fun i z _ ↦ hm i z).congr
      (fun _ ↦ isOpen_univ) (fun _ ↦ subset_rfl) fun i z _ ↦ ?_
  have hr : 1 + ε i * -ε i = 1 - ε i ^ 2 := by ring
  change _ = outgoingMixedPotential N Λ (lam i) (ε i) (1 + ε i * -ε i) z.1 z.2
  rw [hr]

/-- The function `f` of the first free trace on one chart. The number `e` is the difference of the leading
primitives at the two radii divided by `ε`. -/
theorem OuterChartEntryBounds.first_eq {P : Type*} {N Λ : ℕ} {ε : P → ℝ} {lam : P → ℝ × ℝ → ℝ}
    {Y : P → Set (ℝ × ℝ)} {E : OuterChartEntry P} (h : OuterChartEntryBounds N Λ ε lam Y E) (i : P)
    {z : InwardTraceParameters} (hz : z ∈ outerChartSlab (Y i)) {f e : ℝ}
    (hf : E.inward i (-ε i, z) = outerChartPotential N Λ (ε i) (outerChartBare (lam i)) (-ε i, z) +
      E.mean i z.1 + ε i ^ 3 * f)
    (he : outerChartPrimitiveSum N Λ (lam i) (ε i) 1 z =
      outerChartPrimitiveSum N Λ (lam i) (ε i) (1 - ε i ^ 2) z + ε i * e) :
    f = ((E.rest i z + -(1 / 2) * ∫ t in (0 : ℝ)..1, E.wave i (((-ε i, z) : OutgoingJetPoint) +
      (t * ε i) • outgoingFlatRadial)) + e) +
        -1 * outgoingMixedPotential N Λ (lam i) (ε i) (1 - ε i ^ 2) z.1 z.2 := by
  have h₁ := h.inward_ref i hz
  rw [h.one i z hz, he, hf, bare_reference] at h₁
  refine mul_left_cancel₀ (pow_ne_zero 3 (h.small i).1.ne') ?_
  linear_combination h₁

variable {N Λ : ℕ} {ℓ : ℝ} {q : ℕ} {B : ℕ → ℝ} {c : ℝ} {A : ℕ → OuterChartStage.{u} N Λ ℓ q B c}

namespace OuterChartStage

/-- The envelopes of a sequence of histories as one family. -/
theorem envelopes_sigma (A : ℕ → OuterChartStage.{u} N Λ ℓ q B c) :
    OuterChartEnvelopes fun p : Σ n, (A n).P ↦ (A p.1).lam ((A p.1).j p.2) :=
  ⟨fun p ↦ (A p.1).link.envelopes.smooth _, fun p ↦ (A p.1).link.envelopes.range _,
    fun m ↦ ⟨B m, fun p ↦ (A p.1).bounds.envelopes m _⟩⟩

/-- For a sequence of histories, restricted such that the bounds through order `n` hold on the charts of the member
`n`, the functions of the first free trace form one family with bounded derivatives. -/
theorem first_bounded (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) (hA : ∀ n, (A n).Normal n)
    {f : ∀ n, (A n).P → InwardTraceParameters → ℝ}
    (hf : ∀ n i, ∀ z ∈ outerChartSlab ((A n).disk i), (A n).entry.inward i (-(A n).scale i, z) =
      outerChartPotential N Λ ((A n).scale i) (outerChartBare ((A n).lam ((A n).j i)))
        (-(A n).scale i, z) + (A n).entry.mean i z.1 + (A n).scale i ^ 3 * f n i z) :
    OuterChartSlabBounded (fun p : Σ n, (A n).P ↦ (A p.1).disk p.2) fun p ↦ f p.1 p.2 := fun m ↦ by
  have hε (p : Σ n, (A n).P) := (A p.1).scale_mem p.2
  have hY (p : Σ n, (A n).P) := (A p.1).isOpen_disk p.2
  have ho (p : Σ n, (A n).P) := isOpen_outerChartSlab (hY p)
  have hs (p : Σ n, (A n).P) :
      outerChartSlab ((A p.1).disk p.2) ⊆ outerChartSlab ((A p.1).disk p.2) := subset_rfl
  obtain ⟨e, he, he₁⟩ := exists_outerChartEdge (envelopes_sigma A) hN hΛ hε
  have hrest : OuterChartJetBounded m (fun p : Σ n, (A n).P ↦ outerChartSlab ((A p.1).disk p.2))
      (fun p ↦ outerChartSlab ((A p.1).disk p.2)) fun p ↦ (A p.1).rest ((A p.1).j p.2) :=
    OuterChartJetBounded.sigma (V := fun n i ↦ outerChartSlab ((A n).disk i))
      (K := fun n i ↦ outerChartSlab ((A n).disk i)) (g := fun n i ↦ (A n).rest ((A n).j i))
        (fun n ↦ ((A n).link.rest_bounded m).reindex (A n).j) (hC := fun n hn i z hz l hl ↦
          (hA n).rest m hn i z hz l hl)
  have hwave := window_bounded (fun n ↦ (A n).T.wave_good) (fun n ↦ (hA n).wave) m
  have hedge (p : Σ n, (A n).P) {z : InwardTraceParameters}
      (hz : z ∈ outerChartSlab ((A p.1).disk p.2)) :
      (((-(A p.1).scale p.2, z), (A p.1).scale p.2) : OutgoingJetPoint × ℝ) ∈
        outerChartSegmentDomain outgoingFlatRadial (outerChartNear ((A p.1).disk p.2)) := by
    have h₁ := hε p
    refine ⟨⟨⟨by linarith, by linarith⟩, hz⟩, ?_⟩
    have h₂ : ((-(A p.1).scale p.2, z) : OutgoingJetPoint) +
        (A p.1).scale p.2 • outgoingFlatRadial = (0, z) := by simp [outgoingFlatRadial]
    change ((-(A p.1).scale p.2, z) : OutgoingJetPoint) + (A p.1).scale p.2 • outgoingFlatRadial ∈ _
    rw [h₂]
    exact ⟨⟨by norm_num, by norm_num⟩, hz⟩
  have havg := (hwave.segment (fun p ↦ isOpen_outerChartNear (hY p))
    (fun p ↦ convex_outerChartNear ((A p.1).S.disk_convex _)) outgoingFlatRadial).comp_slope
      (((OuterChartJetSlope.const fun p : Σ n, (A n).P ↦ -(A p.1).scale p.2).prodMk
        (OuterChartJetSlope.linear (fun _ ↦ ContinuousLinearMap.id ℝ InwardTraceParameters)
          fun _ ↦ le_rfl) ho hs).prodMk (OuterChartJetSlope.const
          fun p : Σ n, (A n).P ↦ (A p.1).scale p.2) ho hs)
      (fun p ↦ isOpen_outerChartSegmentDomain _ (isOpen_outerChartNear (hY p))) (fun _ ↦ subset_rfl)
        ho hs (fun p _ hz ↦ hedge p hz) fun p _ hz ↦ hedge p hz
  refine (((hrest.add (havg.const_mul ho hs (c := fun _ ↦ -(1 / 2)) fun _ ↦ le_rfl) ho hs).add
    ((he m).mono_set (fun _ ↦ subset_univ _) fun _ ↦ subset_univ _) ho hs).add
      (((mixed_reference hN hΛ hε (envelopes_sigma A) m).mono_set (fun _ ↦ subset_univ _)
        fun _ ↦ subset_univ _).const_mul ho hs (c := fun _ ↦ -1) fun _ ↦ le_rfl) ho hs).congr ho hs
          fun p z hz ↦ ?_
  exact ((A p.1).entry_bounds hN hΛ).first_eq p.2 hz (hf p.1 p.2 z hz) (he₁ p z)

end OuterChartStage

end NLW
