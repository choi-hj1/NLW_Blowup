module

public import NLW.Acoustic.OuterChartDataGrowth
public import NLW.Acoustic.OuterChartDataEntry
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The potential of the transition approximation along the graphs

Section 4.3. The sum of the leading primitives at `κ = 1` is bounded with all derivatives. Assume
`OuterChartEntryBounds`, that the graphs `κ = 1 + ε² A` and the layer potential are bounded with all
derivatives, and that the mean of the inward potential at `κ = 1` has derivatives of polynomial
growth in `1 / ε`. Then the potential of the transition approximation along the graphs has
derivatives of polynomial growth (`layerPotential_growth`).
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

variable {P : Type*} {N Λ : ℕ} {ε : P → ℝ} {lam : P → ℝ × ℝ → ℝ} {Y : P → Set (ℝ × ℝ)}

/-- For each order `n` the derivatives through order `n` of the functions `m i` of the slow
position are at most `C ε^(-a)` on `Y i`, with `C` and `a` depending on `n` only. -/
@[expose] def OuterChartMeanGrowth (ε : P → ℝ) (Y : P → Set (ℝ × ℝ)) (m : P → ℝ × ℝ → ℝ) : Prop :=
  ∀ n, ∃ a : ℕ, OuterChartJetBounded n Y Y fun i y ↦ ε i ^ a * m i y

/-- The sum of the leading primitives at `κ = 1` is bounded with all derivatives. -/
theorem outerChartPrimitiveSum_one_bounded (h : OuterChartEnvelopes lam) (hN : 2457600 ≤ N)
    (hΛ : 4 ≤ Λ) (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1) (n : ℕ) :
    OuterChartJetBounded n (fun _ ↦ univ) (fun _ ↦ univ)
      fun i z ↦ outerChartPrimitiveSum N Λ (lam i) (ε i) 1 z := by
  obtain ⟨e, he, hee⟩ := exists_outerChartEdge h hN hΛ hε
  have hI := outerChartBare_bounds hε h
  have h₁ := OuterChartScaledBounded.sum' (Finset.univ : Finset (AngularIndex N)) fun a _ ↦
    (hI.primitive_bounded (n := n) hN hΛ a).on_chart hN hΛ hε a a
  let L : InwardTraceParameters →L[ℝ] OutgoingJetPoint :=
    ContinuousLinearMap.inr ℝ ℝ InwardTraceParameters
  have ho (_ : P) : IsOpen (univ : Set InwardTraceParameters) := isOpen_univ
  have hs (_ : P) : (univ : Set InwardTraceParameters) ⊆ univ := subset_rfl
  have hq : OuterChartJetSlope n (fun _ : P ↦ (univ : Set InwardTraceParameters))
      (fun _ ↦ univ) fun i z ↦ ((-ε i, z) : OutgoingJetPoint) := by
    refine ((OuterChartJetSlope.const fun i ↦ ((-ε i, 0) : OutgoingJetPoint)).add
      (OuterChartJetSlope.linear (fun _ : P ↦ L) fun _ ↦ le_rfl) ho hs).congr ho hs
        fun i z _ ↦ ?_
    change (-ε i, z) = ((-ε i, (0 : InwardTraceParameters)) : OutgoingJetPoint) + (0, z)
    simp
  have hm (i : P) (z : InwardTraceParameters) :
      ((-ε i, z) : OutgoingJetPoint) ∈ outerChartJetDomain (ε i) := by
    change 1 + ε i * -ε i ∈ Ioo (-1 : ℝ) 1
    constructor <;> nlinarith [(hε i).1, (hε i).2]
  have h₂ := h₁.comp_slope hq (fun _ ↦ isOpen_outerChartJetDomain _) (fun _ ↦ subset_rfl) ho hs
    (fun i z _ ↦ hm i z) fun i z _ ↦ hm i z
  refine (h₂.add ((he n).const_mul ho hs (c := ε) (C := 1) fun i ↦ ?_) ho hs).congr ho hs
    fun i z _ ↦ ?_
  · rw [abs_of_pos (hε i).1]
    exact (hε i).2
  · have h₃ : 1 + ε i * -ε i = 1 - ε i ^ 2 := by ring
    refine (hee i z).trans (congrArg (· + ε i * e i z) ?_)
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change _ = outgoingAngularPrimitive N Λ (lam i) a
      (1 + ε i * -ε i, z.1, outgoingAngularPhase N Λ (ε i) a (1 + ε i * -ε i) z.2)
    rw [h₃]

namespace OuterChartEntryBounds

variable {E : OuterChartEntry P} (h : OuterChartEntryBounds N Λ ε lam Y E)
include h

private theorem fderiv_radial (i : P) {p : OutgoingJetPoint} (hp : p ∈ outerChartNear (Y i)) :
    fderiv ℝ (E.inward i) p outgoingFlatRadial = ε i / 2 * (1 + ε i * E.wave i p) := by
  have h₁ := (((h.inward_smooth i).contDiffAt
    ((isOpen_outerChartNear (h.isOpen i)).mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have h₂ : HasDerivAt (fun t : ℝ ↦ ((t, p.2) : OutgoingJetPoint)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (h₁.comp_hasDerivAt p.1 h₂).unique (h.deriv i p hp)

/-- The inward potential along the graphs minus its value at `κ = 1`. -/
private theorem increment_bounded {R : ℝ} {A : P → OuterChartPoint → ℝ}
    (hA : OuterChartBandBounded R Y A)
    (hm : ∀ i, ∀ q ∈ outerChartBand R (Y i), ε i * A i q ∈ Ioo (-2 : ℝ) 2) :
    OuterChartBandBounded R Y fun i q ↦ E.inward i (ε i * A i q, q.2) - E.inward i (0, q.2) := by
  have hY := h.isOpen
  have hn (i : P) := isOpen_outerChartNear (hY i)
  have hc (i : P) := convex_outerChartNear (h.convex i)
  have hs (i : P) : outerChartNear (Y i) ⊆ outerChartNear (Y i) := subset_rfl
  have hε₁ : ∀ i, |ε i| ≤ 1 := fun i ↦ by
    rw [abs_of_pos (h.small i).1]
    exact (h.small i).2
  let D : P → OutgoingJetPoint → ℝ := fun i x ↦ ε i / 2 * (1 + ε i * E.wave i x)
  have hD (n : ℕ) : OuterChartJetBounded n (fun i ↦ outerChartNear (Y i))
      (fun i ↦ outerChartNear (Y i)) D :=
    ((OuterChartJetBounded.const (c := fun _ : P ↦ (1 : ℝ)) (C := 1) fun _ ↦ by simp).add
      ((h.wave n).const_mul hn hs hε₁) hn hs).const_mul hn hs (c := fun i ↦ ε i / 2) (C := 1)
        fun i ↦ by
          rw [abs_of_pos (half_pos (h.small i).1)]
          linarith [(h.small i).2]
  let k : P → OuterChartPoint → OutgoingJetPoint × ℝ := fun i q ↦ ((0, q.2), ε i * A i q)
  have hk (i : P) (q : OuterChartPoint) (hq : q ∈ outerChartBand R (Y i)) :
      k i q ∈ outerChartSegmentDomain outgoingFlatRadial (outerChartNear (Y i)) := by
    refine ⟨⟨⟨by norm_num, by norm_num⟩, hq.2⟩, ?_⟩
    have h₁ : (k i q).1 + (k i q).2 • outgoingFlatRadial = (ε i * A i q, q.2) := by
      simp [k, outgoingFlatRadial]
    change (k i q).1 + (k i q).2 • outgoingFlatRadial ∈ _
    rw [h₁]
    exact ⟨hm i q hq, hq.2⟩
  have hband (i : P) := isOpen_outerChartBand (R := R) (hY i)
  have hbs (i : P) : outerChartBand R (Y i) ⊆ outerChartBand R (Y i) := subset_rfl
  have hslope (n : ℕ) : OuterChartJetSlope n (fun i ↦ outerChartBand R (Y i))
      (fun i ↦ outerChartBand R (Y i)) k := by
    let L : OuterChartPoint →L[ℝ] OutgoingJetPoint :=
      (0 : OuterChartPoint →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ InwardTraceParameters)
    exact (OuterChartJetSlope.linear (fun _ : P ↦ L) fun _ ↦ le_rfl).prodMk
      ((hA n).const_mul hband hbs hε₁).slope hband hbs
  have hseg : OuterChartBandBounded R Y fun i q ↦ ∫ t in (0 : ℝ)..1,
      D i ((k i q).1 + (t * (k i q).2) • outgoingFlatRadial) := fun n ↦
    ((hD n).segment hn hc outgoingFlatRadial).comp_slope (hslope n)
      (fun i ↦ isOpen_outerChartSegmentDomain _ (hn i)) (fun _ ↦ subset_rfl) hband hbs hk hk
  refine ((hA.const_mul hY hε₁).mul hY hseg).congr hY fun i q hq ↦ ?_
  have h₁ := outerChart_sub_eq_segment (hn i) (hc i) (h.inward_smooth i) outgoingFlatRadial
    (hk i q hq)
  have h₂ : (k i q).1 + (k i q).2 • outgoingFlatRadial = (ε i * A i q, q.2) := by
    simp [k, outgoingFlatRadial]
  rw [h₂] at h₁
  refine h₁.trans (congrArg (ε i * A i q * ·) (intervalIntegral.integral_congr fun t ht ↦ ?_))
  rw [uIcc_of_le zero_le_one] at ht
  have h₃ : (k i q).1 + (t * (k i q).2) • outgoingFlatRadial ∈ outerChartNear (Y i) := by
    have h₄ := (hc i).add_smul_sub_mem (hk i q hq).1 (hk i q hq).2 ht
    have h₅ : (k i q).1 + t • ((k i q).1 + (k i q).2 • outgoingFlatRadial - (k i q).1) =
        (k i q).1 + (t * (k i q).2) • outgoingFlatRadial := by
      rw [add_sub_cancel_left, smul_smul]
    rwa [h₅] at h₄
  exact h.fderiv_radial i h₃

/-- Along the graphs `κ = 1 + ε² A` with `|ε A| < 2` the potential of the transition
approximation has derivatives of polynomial growth in `1 / ε`, if this holds for the mean
of the inward potential at `κ = 1` and if `A` and the layer potential `pot` are bounded with
all derivatives. -/
theorem layerPotential_growth (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ)
    (hmean : OuterChartMeanGrowth ε Y E.mean) {R : ℝ} {A pot : P → OuterChartPoint → ℝ}
    (hA : OuterChartBandBounded R Y A) (hpot : OuterChartBandBounded R Y pot)
    (hm : ∀ i, ∀ q ∈ outerChartBand R (Y i), ε i * A i q ∈ Ioo (-2 : ℝ) 2) :
    OuterChartBandGrowth R ε Y fun i q ↦
      E.inward i (ε i * A i q, q.2) + ε i ^ 4 * pot i q := by
  have hY := h.isOpen
  have hε := h.small
  have hband (i : P) := isOpen_outerChartBand (R := R) (hY i)
  have hbs (i : P) : outerChartBand R (Y i) ⊆ outerChartBand R (Y i) := subset_rfl
  have hpow (k : ℕ) : ∀ i, |ε i ^ k| ≤ 1 := fun i ↦ by
    rw [abs_of_nonneg (pow_nonneg (hε i).1.le _)]
    exact pow_le_one₀ (hε i).1.le (hε i).2
  have h₁ : OuterChartBandGrowth R ε Y fun i q ↦ E.mean i q.2.1 := fun n ↦ by
    obtain ⟨a, ha⟩ := hmean n
    let L : OuterChartPoint →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ InwardTraceParameters)
    exact ⟨a, ha.comp_slope (OuterChartJetSlope.linear (fun _ : P ↦ L) fun _ ↦ le_rfl) hY
      (fun _ ↦ subset_rfl) hband hbs (fun i q hq ↦ hq.2) fun i q hq ↦ hq.2⟩
  have h₂ : OuterChartSlabBounded Y fun i z ↦ outerChartPrimitiveSum N Λ (lam i) (ε i) 1 z :=
    fun n ↦ (outerChartPrimitiveSum_one_bounded h.envelopes hN hΛ hε n).mono_set
      (fun _ ↦ subset_univ _) fun _ ↦ subset_univ _
  refine (((h₁.add hY hε ((h₂.band hY).const_mul hY (hpow 2)).growth).add hY hε
    ((h.rest.band hY).const_mul hY (hpow 3)).growth).add hY hε
      ((h.increment_bounded hA hm).add hY (hpot.const_mul hY (hpow 4))).growth).congr hY
        fun i q hq ↦ ?_
  have h₃ := h.one i q.2 hq.2
  change E.inward i (ε i * A i q, q.2) + ε i ^ 4 * pot i q = _
  linear_combination h₃

end OuterChartEntryBounds

end NLW
