module

public import NLW.Acoustic.OuterChartDataMatch

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The matching of the velocities with its error

Section 4.3, (4.16), with fixed derivatives in `r`, in the slow position and in the angles.
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

variable {P : Type*} {N Λ : ℕ} {ε : P → ℝ} {lam : P → ℝ × ℝ → ℝ}
  {Y₁ Y : P → Set (ℝ × ℝ)} {χ heat : P → ℝ × ℝ → ℝ} {E : OuterChartEntry P} {M ℓ R c₀ : ℝ}
  {f v Q₀ : P → InwardTraceParameters → ℝ} {A A₁ u₁ : P → OuterChartPoint → ℝ}
  {Γ : P → InwardTraceParameters → ℝ}

/-- The second trace changes the velocity correction by `ε` times twice its
radial derivative. -/
private theorem correction_second (i : P) (x : OutgoingJetPoint) :
    outerChartCorrection N Λ (ε i) (outerChartFirstInput N Λ ε lam Y₁ χ heat E f ℓ v i) x =
      outerChartCorrection N Λ (ε i)
          (outerChartFirstInput N Λ ε lam Y₁ χ heat E f ℓ (fun _ _ ↦ 0) i) x +
        ε i * (2 * outgoingFlatD outgoingFlatRadial (outerChartTrace (10 * N) Λ (ε i)
          (outerChartRefCoeff (10 * N) Λ (ε i) (v i))) x) := by
  have h₀ : outgoingFlatD outgoingFlatRadial (outerChartTrace (10 * N) Λ (ε i)
      (outerChartRefCoeff (10 * N) Λ (ε i) fun _ ↦ 0)) x = 0 := by
    have h₁ : outerChartTrace (10 * N) Λ (ε i)
        (outerChartRefCoeff (10 * N) Λ (ε i) fun _ ↦ 0) = fun _ ↦ 0 :=
      funext fun x ↦ outerChartTrace_ref_zero _ _ x
    rw [h₁]
    unfold outgoingFlatD
    rw [(hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).fderiv]
    rfl
  have key (u : P → InwardTraceParameters → ℝ) : outerChartCorrection N Λ (ε i)
      (outerChartFirstInput N Λ ε lam Y₁ χ heat E f ℓ u i) x =
      2 * ((∑ a : AngularIndex N, deriv (fun t ↦ outgoingAngularPrimitive N Λ (lam i) a
          (t, x.2.1, outgoingAngularPhase N Λ (ε i) a (1 + ε i * x.1) x.2.2)) (1 + ε i * x.1)) +
        outgoingFlatD outgoingFlatRadial (fun p ↦ outgoingMixedPotential N Λ (lam i) (ε i)
          (1 + ε i * p.1) p.2.1 p.2.2) x +
        outgoingFlatD outgoingFlatRadial (outerChartTrace (10 * N) Λ (ε i)
          (outerChartRefCoeff (10 * N) Λ (ε i) (outerChartFirstValue χ f i))) x +
        ε i * outgoingFlatD outgoingFlatRadial (outerChartTrace (10 * N) Λ (ε i)
          (outerChartRefCoeff (10 * N) Λ (ε i) (u i))) x) := rfl
  rw [key v, key fun _ _ ↦ 0, h₀]
  ring

namespace OuterChartArrival

variable (H : OuterChartArrival N Λ ε lam Y₁ Y χ heat E f) (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ)
  (hM : ∀ i, ε i * M ≤ 2) (hB : OuterChartMoving ε M R c₀ Y Q₀ A A₁ u₁)
  (hv : OuterChartTraces fun i ↦ outerChartRefCoeff (10 * N) Λ (ε i) (v i))
include H hN hΛ hM hB hv

/-- Section 4.3, (4.16). On the graphs over `|r - R₀| < 1` the transition velocity `R^in - ε² (R̂₀ +
ε u₁)` minus the outgoing velocity with both traces is `ε² (r - R̂₀ + β)` plus `ε³` times a function
with bounded derivatives of every order. The bounds for this function may depend on `R₀`. The
function `β` does not depend on the graph near `R₀` or on the second trace. -/
theorem exists_match (Γ : P → InwardTraceParameters → ℝ) : ∃ r : P → OuterChartPoint → ℝ,
    OuterChartBandBounded R Y r ∧ ∀ i, ∀ q ∈ outerChartBand R (Y i),
      1 + ε i * E.wave i (ε i * A i q, q.2) -
          ε i ^ 2 * (layerRoot (Γ i q.2) q.1 + ε i * u₁ i q) -
        outerChartVelocity N Λ (ε i) (outerChartFirstInput N Λ ε lam Y₁ χ heat E f ℓ v i)
          (ε i * A i q, q.2) =
      ε i ^ 2 * (outerLayerDefect (Γ i) q + outerChartMatchConstant N Λ ε E
        (outerChartFirstInput N Λ ε lam Y₁ χ heat E f ℓ fun _ _ ↦ 0) Q₀ c₀ i q.2) +
          ε i ^ 3 * r i q := by
  have hI := H.input_bounds ℓ hv
  have hε := H.entry.small
  have hb : ∀ i, |ε i| ≤ 1 := hI.abs_le
  have hY := H.entry.isOpen
  have hA := hB.graph_bounded hY hb
  have ho (i : P) := isOpen_outerChartBand (R := R) (hY i)
  have hs (i : P) : outerChartBand R (Y i) ⊆ outerChartBand R (Y i) := subset_rfl
  let I := outerChartFirstInput N Λ ε lam Y₁ χ heat E f ℓ v
  let K : P → OutgoingJetPoint → ℝ := fun i ↦ outerChartCorrection N Λ (ε i) (I i)
  let T : P → OutgoingJetPoint → ℝ := fun i ↦
    outerChartTrace (10 * N) Λ (ε i) (outerChartRefCoeff (10 * N) Λ (ε i) (v i))
  have hmem (i : P) {q : OuterChartPoint} (hq : q ∈ outerChartBand R (Y i)) :
      ((A i q, q.2) : OutgoingJetPoint) ∈ outerChartStrip M (Y i) := ⟨hB.graph_mem i q hq, hq.2⟩
  have hnear (i : P) {q : OuterChartPoint} (hq : q ∈ outerChartBand R (Y i)) :
      ((ε i * A i q, q.2) : OutgoingJetPoint) ∈ outerChartNear (Y i) :=
    (H.entry.stretch_near hM i (hmem i hq)).1
  have hjet (i : P) {q : OuterChartPoint} (hq : q ∈ outerChartBand R (Y i)) :
      ((ε i * A i q, q.2) : OutgoingJetPoint) ∈ outerChartJetDomain (ε i) :=
    H.entry.stretch_jet hM i (hmem i hq)
  have href (i : P) (z : InwardTraceParameters) :
      ((-ε i, z) : OutgoingJetPoint) ∈ outerChartJetDomain (ε i) := by
    have h₁ := hε i
    constructor <;> dsimp only <;> nlinarith
  have hend (i : P) (q : OuterChartPoint) : ((-ε i, q.2) : OutgoingJetPoint) +
      (ε i * (A i q + 1)) • outgoingFlatRadial = (ε i * A i q, q.2) := by
    refine Prod.ext ?_ (by simp [outgoingFlatRadial])
    change -ε i + ε i * (A i q + 1) * 1 = _
    ring
  have hseg (i : P) {q : OuterChartPoint} (hq : q ∈ outerChartBand R (Y i)) :
      ((((-ε i, q.2) : OutgoingJetPoint), ε i * (A i q + 1)) : OutgoingJetPoint × ℝ) ∈
        outerChartSegmentDomain outgoingFlatRadial (outerChartJetDomain (ε i)) := by
    refine ⟨href i q.2, ?_⟩
    change ((-ε i, q.2) : OutgoingJetPoint) + (ε i * (A i q + 1)) • outgoingFlatRadial ∈ _
    rw [hend]
    exact hjet i hq
  let w : P → OuterChartPoint → ℝ := fun i q ↦ ∫ t in (0 : ℝ)..1,
    fderiv ℝ (K i) (((-ε i, q.2) : OutgoingJetPoint) +
      (t * (ε i * (A i q + 1))) • outgoingFlatRadial) outgoingFlatRadial
  let d : P → OuterChartPoint → ℝ := fun i q ↦
    outgoingFlatD outgoingFlatRadial (T i) (-ε i, q.2)
  refine ⟨fun i q ↦ ((((A i q * E.slope i q.2 + A i q * A i q *
    E.bow i (ε i * A i q, q.2)) + -1 * A₁ i q) + -1 * u₁ i q) + -1 * ((A i q + 1) * w i q)) +
      -2 * d i q, fun n ↦ ?_, fun i q hq ↦ ?_⟩
  · have h₁ : ∀ _ : P, |(-1 : ℝ)| ≤ 1 := fun _ ↦ by simp
    have hbow := (H.entry.bow n).comp_slope (outerChart_band_point hY hA hb n)
      (fun i ↦ isOpen_outerChartNear (hY i)) (fun _ ↦ subset_rfl) ho hs
        (fun i _ hq ↦ hnear i hq) fun i _ hq ↦ hnear i hq
    have hK : OuterChartScaledBounded n ε fun i ↦ outgoingFlatD outgoingFlatRadial (K i) :=
      (hI.correction_bounded (n := n + 1) hN hΛ).dir (fun _ ↦ outgoingFlatRadial) fun _ ↦ le_rfl
    have hw := (hK.segment (fun _ ↦ isOpen_outerChartJetDomain _)
      (fun _ ↦ convex_outerChartJetDomain _) outgoingFlatRadial).comp_slope
        (outerChart_band_ray hY hA hb n)
        (fun _ ↦ isOpen_outerChartSegmentDomain _ (isOpen_outerChartJetDomain _))
        (fun _ ↦ subset_rfl) ho hs (fun i _ hq ↦ hseg i hq) fun i _ hq ↦ hseg i hq
    have hT : OuterChartScaledBounded n ε fun i ↦ outgoingFlatD outgoingFlatRadial (T i) :=
      (scaledBounded_outerChartTrace (n := n + 1) (Λ := Λ) hv (by omega) hε).dir
        (fun _ ↦ outgoingFlatRadial) fun _ ↦ le_rfl
    have hz : OuterChartJetSlope n (fun i ↦ outerChartBand R (Y i))
        (fun i ↦ outerChartBand R (Y i)) fun i (q : OuterChartPoint) ↦
          ((-ε i, q.2) : OutgoingJetPoint) :=
      (OuterChartJetSlope.const fun i ↦ -ε i).prodMk (OuterChartJetSlope.linear (fun _ : P ↦
        ContinuousLinearMap.snd ℝ ℝ InwardTraceParameters) fun _ ↦ le_rfl) ho hs
    have hd := hT.comp_slope hz (fun _ ↦ isOpen_outerChartJetDomain _) (fun _ ↦ subset_rfl) ho hs
      (fun i q _ ↦ href i q.2) fun i q _ ↦ href i q.2
    exact (((((((hA n).mul (H.entry.slope.band hY n) ho hs).add
      (((hA n).mul (hA n) ho hs).mul hbow ho hs) ho hs).add
        ((hB.lower n).const_mul ho hs h₁) ho hs).add ((hB.layer n).const_mul ho hs h₁) ho hs).add
          ((((hA n).add (OuterChartJetBounded.const (c := fun _ ↦ 1) fun _ ↦ abs_one.le)
            ho hs).mul hw ho hs).const_mul ho hs h₁) ho hs).add
              (hd.const_mul ho hs (c := fun _ ↦ -2) (C := 2) fun _ ↦ by simp) ho hs)
  · have h₁ := H.entry.phi_eq (I := I) (fun _ ↦ rfl) hM i (hmem i hq)
    have h₂ := outerChart_sub_eq_segment (isOpen_outerChartJetDomain (ε i))
      (convex_outerChartJetDomain (ε i)) ((hI.correction_bounded (n := 0) hN hΛ).1 i)
        outgoingFlatRadial (hseg i hq)
    dsimp only at h₂
    rw [hend] at h₂
    have h₃ := correction_second (N := N) (Λ := Λ) (ε := ε) (lam := lam) (Y₁ := Y₁) (χ := χ)
      (heat := heat) (E := E) (f := f) (ℓ := ℓ) (v := v) i (-ε i, q.2)
    have h₄ := hB.graph_eq i q hq
    have h₅ : K i (ε i * A i q, q.2) - K i (-ε i, q.2) = ε i * (A i q + 1) * w i q := h₂
    have h₆ : outerChartStretch (ε i) (A i q, q.2) = (ε i * A i q, q.2) := rfl
    unfold outerChartPhi at h₁
    rw [h₆] at h₁
    change K i (-ε i, q.2) = _ at h₃
    change 1 + ε i * E.wave i (ε i * A i q, q.2) -
      outerChartVelocity N Λ (ε i) (I i) (ε i * A i q, q.2) = ε i ^ 2 *
        (E.value i q.2 - A i q + ε i * (A i q * E.slope i q.2 + A i q ^ 2 *
          E.bow i (ε i * A i q, q.2)) - K i (ε i * A i q, q.2)) at h₁
    unfold outerLayerDefect outerChartMatchConstant
    dsimp only
    linear_combination h₁ - ε i ^ 2 * h₅ - ε i ^ 2 * h₃ - ε i ^ 2 * h₄

end OuterChartArrival

end NLW
