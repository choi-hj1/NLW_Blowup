module

public import NLW.Acoustic.OuterChartDataFirst
public import NLW.Acoustic.OuterChartDataResidual

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The difference of the inward and the outgoing velocity near the matching radius

Section 4.3, for the proof of (4.16). In the variable `ξ = (κ - 1) / ε²`, for `-M < ξ < 0`, the
inward velocity minus the outgoing velocity is `ε²` times a function which is bounded with all
derivatives; the constants depend on `M`. The difference of the potentials changes between `ξ = a`
and `ξ = b` by `ε⁴ (b - a) / 2` times the average of this function over the segment.
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

variable {P : Type*} {n N Λ : ℕ} {ε : P → ℝ} {lam : P → ℝ × ℝ → ℝ} {Y : P → Set (ℝ × ℝ)}
  {E : OuterChartEntry P} {I : P → OuterChartInput} {M : ℝ}

/-- The points `(ξ, y, θ)` with `-M < ξ < 0` over a set of slow positions. -/
@[expose] def outerChartStrip (M : ℝ) (Y : Set (ℝ × ℝ)) : Set OutgoingJetPoint :=
  {x | x.1 ∈ Ioo (-M) 0 ∧ x.2.1 ∈ Y}

theorem isOpen_outerChartStrip {Y : Set (ℝ × ℝ)} (hY : IsOpen Y) :
    IsOpen (outerChartStrip M Y) :=
  (isOpen_Ioo.preimage continuous_fst).inter (hY.preimage continuous_snd.fst)

theorem convex_outerChartStrip {Y : Set (ℝ × ℝ)} (hY : Convex ℝ Y) :
    Convex ℝ (outerChartStrip M Y) := by
  have h₁ := (convex_Ioo (-M) (0 : ℝ)).is_linear_preimage
    (ContinuousLinearMap.fst ℝ ℝ ((ℝ × ℝ) × (ℝ × ℝ))).toLinearMap.isLinear
  have h₂ := hY.is_linear_preimage ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).comp
    (ContinuousLinearMap.snd ℝ ℝ ((ℝ × ℝ) × (ℝ × ℝ)))).toLinearMap.isLinear
  exact h₁.inter h₂

/-- The scaled radius `x = ε ξ`. -/
@[expose] def outerChartStretch (e : ℝ) (x : OutgoingJetPoint) : OutgoingJetPoint := (e * x.1, x.2)

/-- The difference of the inward and the outgoing velocity divided by `ε²`, in the
variable `ξ = (κ - 1) / ε²`. -/
@[expose] noncomputable def outerChartPhi (N Λ : ℕ) (ε : P → ℝ) (E : OuterChartEntry P)
    (I : P → OuterChartInput) (i : P) (x : OutgoingJetPoint) : ℝ :=
  E.value i x.2 - x.1 + ε i * (x.1 * E.slope i x.2 + x.1 ^ 2 *
    E.bow i (outerChartStretch (ε i) x)) -
      outerChartCorrection N Λ (ε i) (I i) (outerChartStretch (ε i) x)

namespace OuterChartEntryBounds

variable (h : OuterChartEntryBounds N Λ ε lam Y E) (hI : OuterChartInputBounds ε I)
  (hl : ∀ i, (I i).lam = lam i) (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) (hM : ∀ i, ε i * M ≤ 2)
include h hM

theorem stretch_near (i : P) {x : OutgoingJetPoint} (hx : x ∈ outerChartStrip M (Y i)) :
    outerChartStretch (ε i) x ∈ outerChartNear (Y i) ∧ ε i * x.1 < 0 := by
  have h₁ := (h.small i).1
  have h₂ : ε i * x.1 < 0 := mul_neg_of_pos_of_neg h₁ hx.1.2
  have h₃ : ε i * -M < ε i * x.1 := mul_lt_mul_of_pos_left hx.1.1 h₁
  refine ⟨⟨⟨?_, ?_⟩, hx.2⟩, h₂⟩
  · change -2 < ε i * x.1
    linarith [hM i]
  · change ε i * x.1 < 2
    linarith

theorem stretch_jet (i : P) {x : OutgoingJetPoint} (hx : x ∈ outerChartStrip M (Y i)) :
    outerChartStretch (ε i) x ∈ outerChartJetDomain (ε i) := by
  obtain ⟨h₁, h₂⟩ := h.stretch_near hM i hx
  have h₃ := h.small i
  have h₄ : -2 < ε i * x.1 := h₁.1.1
  change 1 + ε i * (ε i * x.1) ∈ Ioo (-1 : ℝ) 1
  constructor <;> nlinarith

omit hM in
private theorem stretch_slope : OuterChartJetSlope n (fun i ↦ outerChartStrip M (Y i))
    (fun i ↦ outerChartStrip M (Y i)) fun i ↦ outerChartStretch (ε i) := by
  let L (i : P) : OutgoingJetPoint →L[ℝ] OutgoingJetPoint :=
    (ε i • ContinuousLinearMap.fst ℝ ℝ ((ℝ × ℝ) × (ℝ × ℝ))).prod
      (ContinuousLinearMap.snd ℝ ℝ ((ℝ × ℝ) × (ℝ × ℝ)))
  refine OuterChartJetSlope.linear L (C := 1) fun i ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  refine max_le ?_ (norm_snd_le x)
  change ‖ε i * x.1‖ ≤ ‖x‖
  rw [norm_mul, Real.norm_of_nonneg (h.small i).1.le]
  exact (mul_le_of_le_one_left (norm_nonneg _) (h.small i).2).trans (norm_fst_le x)

include hI hN hΛ

/-- The function `Φ` is bounded with all derivatives on the strip. The constants
depend on `M`. -/
theorem phi_bounded (n : ℕ) : OuterChartJetBounded n (fun i ↦ outerChartStrip M (Y i))
    (fun i ↦ outerChartStrip M (Y i)) (outerChartPhi N Λ ε E I) := by
  have ho (i : P) := isOpen_outerChartStrip (M := M) (h.isOpen i)
  have hs (i : P) : outerChartStrip M (Y i) ⊆ outerChartStrip M (Y i) := subset_rfl
  have hb : ∀ i, |ε i| ≤ 1 := hI.abs_le
  have hx : OuterChartJetBounded n (fun i ↦ outerChartStrip M (Y i))
      (fun i ↦ outerChartStrip M (Y i)) fun (_ : P) (x : OutgoingJetPoint) ↦ x.1 := by
    refine (OuterChartJetSlope.linear (fun _ : P ↦ ContinuousLinearMap.fst ℝ ℝ
      ((ℝ × ℝ) × (ℝ × ℝ))) fun _ ↦ le_rfl).bounded (C := |M|) fun i x hx ↦ ?_
    change |x.1| ≤ |M|
    have := hx.1
    exact abs_le_abs_of_nonpos this.2.le (by linarith [this.1, le_abs_self M, neg_abs_le M] : -|M| ≤ x.1)
      |>.trans (by simp)
  have hz : OuterChartJetSlope n (fun i ↦ outerChartStrip M (Y i))
      (fun i ↦ outerChartStrip M (Y i)) fun (_ : P) (x : OutgoingJetPoint) ↦ x.2 :=
    OuterChartJetSlope.linear (fun _ : P ↦ ContinuousLinearMap.snd ℝ ℝ
      ((ℝ × ℝ) × (ℝ × ℝ))) fun _ ↦ le_rfl
  have hv := (h.value n).comp_slope hz h.isOpen_slab (fun _ ↦ subset_rfl) ho hs
    (fun _ _ hx ↦ hx.2) fun _ _ hx ↦ hx.2
  have hw := (h.slope n).comp_slope hz h.isOpen_slab (fun _ ↦ subset_rfl) ho hs
    (fun _ _ hx ↦ hx.2) fun _ _ hx ↦ hx.2
  have hB := (h.bow n).comp_slope (h.stretch_slope (M := M))
    (fun i ↦ isOpen_outerChartNear (h.isOpen i)) (fun _ ↦ subset_rfl) ho hs
      (fun i _ hx ↦ (h.stretch_near hM i hx).1) fun i _ hx ↦ (h.stretch_near hM i hx).1
  have hC := (hI.correction_bounded (n := n) hN hΛ).comp_slope (h.stretch_slope (M := M))
    (fun _ ↦ isOpen_outerChartJetDomain _) (fun _ ↦ subset_rfl) ho hs
      (fun i _ hx ↦ h.stretch_jet hM i hx) fun i _ hx ↦ h.stretch_jet hM i hx
  have h₁ : ∀ _ : P, |(-1 : ℝ)| ≤ 1 := fun _ ↦ by simp
  refine (((hv.add (hx.const_mul ho hs h₁) ho hs).add (((hx.mul hw ho hs).add
    ((hx.mul hx ho hs).mul hB ho hs) ho hs).const_mul ho hs hb) ho hs).add
      (hC.const_mul ho hs h₁) ho hs).congr ho hs fun i x _ ↦ ?_
  unfold outerChartPhi
  ring

include hl

omit hI hN hΛ in
/-- The inward velocity minus the outgoing velocity is `ε² Φ`. -/
theorem phi_eq (i : P) {x : OutgoingJetPoint} (hx : x ∈ outerChartStrip M (Y i)) :
    1 + ε i * E.wave i (outerChartStretch (ε i) x) -
      outerChartVelocity N Λ (ε i) (I i) (outerChartStretch (ε i) x) =
        ε i ^ 2 * outerChartPhi N Λ ε E I i x := by
  obtain ⟨h₁, h₂⟩ := h.stretch_near hM i hx
  have h₃ := h.split i _ h₁ h₂
  have h₄ : outerChartLead N Λ (ε i) (I i) (outerChartStretch (ε i) x) =
      outerChartLead N Λ (ε i) (outerChartBare (lam i)) (outerChartStretch (ε i) x) := by
    unfold outerChartLead
    rw [hl]
    rfl
  have h₅ : (outerChartStretch (ε i) x).1 = ε i * x.1 := rfl
  have h₆ : (outerChartStretch (ε i) x).2 = x.2 := rfl
  rw [h₅, h₆] at h₃
  unfold outerChartVelocity outerChartPhi
  rw [h₄]
  linear_combination ε i * h₃

/-- The difference of the inward and the outgoing potential between two values
of `ξ` at a fixed slow position and fixed angles. -/
theorem potential_step (i : P) {a b : ℝ} (ha : a ∈ Ioo (-M) 0) (hb : b ∈ Ioo (-M) 0)
    {z : InwardTraceParameters} (hz : z ∈ outerChartSlab (Y i)) :
    E.inward i (ε i * b, z) - outerChartPotential N Λ (ε i) (I i) (ε i * b, z) =
      E.inward i (ε i * a, z) - outerChartPotential N Λ (ε i) (I i) (ε i * a, z) +
        ε i ^ 4 / 2 * ((b - a) * ∫ t in (0 : ℝ)..1, outerChartPhi N Λ ε E I i
          (((a, z) : OutgoingJetPoint) + (t * (b - a)) • outgoingFlatRadial)) := by
  have hε := (h.small i).1.ne'
  have hp (t : ℝ) : ((a, z) : OutgoingJetPoint) + (t * (b - a)) • outgoingFlatRadial =
      (a + t * (b - a), z) := by simp [outgoingFlatRadial]
  have hm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ((a + t * (b - a), z) : OutgoingJetPoint) ∈ outerChartStrip M (Y i) := by
    refine ⟨?_, hz⟩
    have h₁ := convex_Ioo (-M) (0 : ℝ) ha hb (sub_nonneg.mpr ht.2) ht.1
      (by ring : (1 - t) + t = 1)
    simp only [smul_eq_mul] at h₁
    have h₂ : (1 - t) * a + t * b = a + t * (b - a) := by ring
    rwa [h₂] at h₁
  let G : ℝ → ℝ := fun t ↦ E.inward i (ε i * (a + t * (b - a)), z) -
    outerChartPotential N Λ (ε i) (I i) (ε i * (a + t * (b - a)), z)
  have hd (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : HasDerivAt G (ε i ^ 4 / 2 * ((b - a) *
      outerChartPhi N Λ ε E I i (a + t * (b - a), z))) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have hx := hm t ht
    have h₁ := h.deriv i _ (h.stretch_near hM i hx).1
    have hj := h.stretch_jet hM i hx
    have h₂ := ((hI.potential_smooth hN hΛ i hj).differentiableAt (by simp)).hasFDerivAt
    have h₃ := h₂.comp_hasDerivAt (ε i * (a + t * (b - a)))
      ((hasDerivAt_id (ε i * (a + t * (b - a)))).prodMk (hasDerivAt_const _ z))
    have h₄ := hI.velocity_eq hN hΛ i (outerChartJetDomain_subset _ hj)
    have h₅ := h.phi_eq hl hM i hx
    have h₆ : HasDerivAt (fun t : ℝ ↦ ε i * (a + t * (b - a))) (ε i * (b - a)) t := by
      simpa using (((hasDerivAt_id t).mul_const (b - a)).const_add a).const_mul (ε i)
    have h₇ := (h₁.sub h₃).comp t h₆
    refine h₇.congr_deriv ?_
    have h₈ : fderiv ℝ (outerChartPotential N Λ (ε i) (I i))
        (outerChartStretch (ε i) (a + t * (b - a), z)) (1, 0) = ε i / 2 *
          outerChartVelocity N Λ (ε i) (I i) (outerChartStretch (ε i) (a + t * (b - a), z)) := by
      rw [← h₄]
      unfold outgoingFlatD outgoingFlatRadial
      field_simp
      rfl
    change (_ - fderiv ℝ (outerChartPotential N Λ (ε i) (I i))
      (outerChartStretch (ε i) (a + t * (b - a), z)) (1, 0)) * _ = _
    rw [h₈]
    linear_combination (ε i ^ 2 / 2 * (b - a)) * h₅
  have hc : ContinuousOn (fun t : ℝ ↦ ε i ^ 4 / 2 * ((b - a) *
      outerChartPhi N Λ ε E I i (a + t * (b - a), z))) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.mul (continuousOn_const.mul
      (((h.phi_bounded hI hN hΛ hM 0).1 i).continuousOn.comp (by fun_prop) fun t ht ↦ hm t ht))
  have h₁ := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h₁
  have h₂ : G 1 = E.inward i (ε i * b, z) - outerChartPotential N Λ (ε i) (I i) (ε i * b, z) := by
    have : a + 1 * (b - a) = b := by ring
    simp only [G, this]
  have h₃ : G 0 = E.inward i (ε i * a, z) - outerChartPotential N Λ (ε i) (I i) (ε i * a, z) := by
    have : a + 0 * (b - a) = a := by ring
    simp only [G, this]
  rw [h₂, h₃] at h₁
  simp only [hp]
  linear_combination -h₁

end OuterChartEntryBounds

end NLW
