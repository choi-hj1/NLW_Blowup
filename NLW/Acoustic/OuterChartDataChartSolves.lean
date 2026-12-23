module

public import NLW.Acoustic.OuterChartDataLayerMatch
public import NLW.Acoustic.OuterChartDataLayerData
public import NLW.Acoustic.OuterFlatCauchyMatched
import Mathlib.Tactic.Linarith

/-! # The exact solution on one chart

Section 4.4, Proposition 4.6. The existence of the exact outgoing solution on one chart, for all
data which match a transition layer with given constants, is a property of the profile, of the graph
and of these constants. Under this property the exact solution which starts from the transition
layer of a family of charts exists on this chart. The family enters the constants of the property
only through the bounds of the comparison functions, which are hypotheses for the chart.
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

/-- Section 4.4, Proposition 4.6, on one chart with the scale `e`, the profile data `I`, the graph
data `g` and the clamp `χ`. For all disks of radius `r ≥ 5 + 4 C` inside the disk of `I`, and for
smooth periodic data `w₀`, `g₀` at `s₀ = e² R₀` with `|w₀| ≤ B₀ e² (1 + log R₀)`, suppose that every
exact solution with these data on a short interval matches a transition approximation at `s₀`
through order `j + 1` with the constants `T`, `Γmax` and `D`. Then there is an exact solution over
the shrinking disks up to `s = 3 / 2` with these data, with `|w| ≤ 1 / 4` and with the bounds (4.23)
of order `j` and constant `Q`. -/
@[expose] def OuterChartSolves (N Λ j : ℕ) (e a : ℝ) (I : OuterChartInput) (g : OuterChartShift)
    (χ : ℝ → ℝ) (C Q Γmax D B₀ R₀ T : ℝ) : Prop :=
  ∀ (r : ℝ) (o : ℝ × ℝ), a < e ^ 2 * R₀ → 5 + 4 * C ≤ r →
    (∀ y, bootRadius o y < r → y ∈ I.disk) →
    let O := outerChartActual N Λ e I g χ
    let F := outerChartActualFrame N Λ
    let Gout := outerChartPhysical N Λ e I
    ∀ (w₀ g₀ : InwardTraceParameters → ℝ), ContDiff ℝ ∞ w₀ →
    (OuterChartPeriodic fun z ↦ w₀ z.2) → ContDiff ℝ ∞ g₀ → (OuterChartPeriodic fun z ↦ g₀ z.2) →
    (∀ Y : InwardTraceParameters, bootRadius o Y.1 < r →
      |w₀ Y| ≤ B₀ * (e ^ 2 * ChartSystem.layerLog R₀)) →
    (∀ {s : ℝ} {G : OuterChartPoint → ℝ} {W : Set OuterChartPoint} {w : OuterChartPoint → ℝ}
      {p : Fin 2 → OuterChartPoint → ℝ}, e ^ 2 * R₀ < s → s ≤ 3 / 2 →
      IsExactOutgoing O F e (e ^ 2 * I.source) C R₀ o (r - 1) a (13 / 8) s Gout w₀ g₀ G W w p →
      ∃ L : OuterInitialLayer, L.w = w ∧ L.p F e = p ∧
        ∀ x ∈ bootSlabDisk C e R₀ (r - 1) o (e ^ 2 * R₀),
          L.Matches (j + 1) e R₀ T Γmax D (outerChartSection x)) →
    ∃ G W w p, IsExactOutgoing O F e (e ^ 2 * I.source) C R₀ o (r - 2) a (13 / 8) (3 / 2)
        Gout w₀ g₀ G W w p ∧
      (∀ t ∈ Icc (e ^ 2 * R₀) (3 / 2), ∀ Y : InwardTraceParameters,
        Y.1 ∈ slowDisk C e R₀ (r - 2) o t → |w (t, Y)| ≤ 1 / 4) ∧
      ∀ t ∈ Icc (e ^ 2 * R₀) (3 / 2),
        (O.jetSystem F e (10 * N) w p).IsOutControl Q e C R₀ (r - 2) o j t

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

/-- Section 4.4, Proposition 4.6, with data matched to the transition layer near `R₀ = n + 2`, on
one chart `i` of a family. The number `T` depends on the family, on `n`, on the order `j` and on the
closeness constant `T₀`. The hypotheses for the chart are: `D ≥ 1` bounds the derivatives of the
extended coefficient `Γ` of the orders `1` to `j + 2` and those of the function `β` of (4.16), cut
off in the slow position, through order `j + 1`; the property `OuterChartSolves` with the constants
`T`, `Γmax` and `D`; the size of the data by `B₀`; and that every exact solution with these data on
a short interval is close to the transition layer through order `j + 1` on the initial disk. -/
theorem exists_matched_of_solves (j n : ℕ) {T₀ : ℝ} (hT₀ : 0 ≤ T₀) : ∃ T, 0 ≤ T ∧
    ∀ i (hi : ε i ≤ e n) {D : ℝ}, 1 ≤ D →
      (∀ k, 1 ≤ k → k ≤ j + 1 + 1 → ∀ z,
        ‖iteratedFDeriv ℝ k (outerChartExtendedDensity γ₀ χ₂ Γ i) z‖ ≤ D) →
      (∀ k ≤ j + 1, ∀ z, ‖iteratedFDeriv ℝ k (outerChartCut (χ₂ i) (outerChartMatchConstant N Λ ε E
        (outerChartFirstInput N Λ ε lam Y₁ χ heat E f ℓ fun _ _ ↦ 0) Q₀ c₀ i)) z‖ ≤ D) →
      ∀ {χ' : ℝ → ℝ} {C Q B₀ : ℝ}, OuterChartSolves N Λ j (ε i) (ε i ^ 2)
        (outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e ⟨(n, i), hi⟩) (g ⟨(n, i), hi⟩) χ' C Q Γmax D B₀
          (outerChartStart n) T →
      ∀ {r : ℝ} {o : ℝ × ℝ}, 5 + 4 * C ≤ r → (∀ y, bootRadius o y < r → y ∈ Y₂ i) →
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
  obtain ⟨T, hT, hL⟩ := H.exists_matches_of_bounds hN hΛ hX he hI hQ hY₂ hYY h₂ h₀₁ hΓ hγ (j + 1) n hT₀
  refine ⟨T, hT, ?_⟩
  intro i hi D hD hD₁ hD₂ χ' C Q B₀ hc r o hr hdisk I O F Gout s₀ w₀ g₀ hw₀ hw₀p hg₀ hg₀p hsize hclose
  let p : OuterChartIndexed e ε := ⟨(n, i), hi⟩
  have hε := H.entry.small i
  have hε2 : 0 < ε i ^ 2 := pow_pos hε.1 2
  have hstart : 1 < outerChartStart n := by
    unfold outerChartStart
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hs₀ : ε i ^ 2 < s₀ := lt_mul_of_one_lt_right hε2 hstart
  refine hc r o hs₀ hr (fun y hy ↦ hYY i (hdisk y hy)) w₀ g₀ hw₀ hw₀p hg₀ hg₀p hsize ?_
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
  refine hLm D hD hD₁ hD₂ (outerChartSection x) hxY (fun u hu ↦ ?_) fun v u hu ↦ ?_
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

end OuterChartArrival

end NLW
