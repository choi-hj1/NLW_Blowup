module

public import NLW.Acoustic.OuterChartDataGap

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The gap after the two trace adjustments

Section 4.3: the two sums (4.18). With both traces, on the initial section the transition potential
minus the outgoing potential is `ε⁴` times a function of the slow position plus `ε⁵` times a bounded
function. The entry bounds, the input bounds and the bounds for the graph and `h` on the section are
hypotheses.
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

variable {P : Type*} {N Λ : ℕ} {ε : P → ℝ} {lam : P → ℝ × ℝ → ℝ}
  {Y₁ Y : P → Set (ℝ × ℝ)} {χ heat : P → ℝ × ℝ → ℝ} {E : OuterChartEntry P} {M ℓ : ℝ}
  {f A h : P → InwardTraceParameters → ℝ}

/-- The function of zero torus mean which is prescribed as the second trace. -/
@[expose] noncomputable def outerChartSecondValue (N Λ : ℕ) (ε : P → ℝ) (lam : P → ℝ × ℝ → ℝ)
    (Y₁ : P → Set (ℝ × ℝ)) (χ heat : P → ℝ × ℝ → ℝ) (E : OuterChartEntry P)
    (f : P → InwardTraceParameters → ℝ) (ℓ : ℝ) (A h : P → InwardTraceParameters → ℝ) :
    P → InwardTraceParameters → ℝ :=
  outerChartFirstValue χ (outerChartSectionValue N Λ ε E
    (outerChartFirstInput N Λ ε lam Y₁ χ heat E f ℓ fun _ _ ↦ 0) A h)

/-- The hypotheses on the charts, the cutoffs and the heat trace which do not
involve the initial section. The function `f` is the one of the first trace. -/
structure OuterChartArrival (N Λ : ℕ) (ε : P → ℝ) (lam : P → ℝ × ℝ → ℝ)
    (Y₁ Y : P → Set (ℝ × ℝ)) (χ heat : P → ℝ × ℝ → ℝ) (E : OuterChartEntry P)
    (f : P → InwardTraceParameters → ℝ) : Prop where
  entry : OuterChartEntryBounds N Λ ε lam Y E
  isOpen : ∀ i, IsOpen (Y₁ i)
  subset : ∀ i, Y₁ i ⊆ Y i
  cutoffs : OuterChartCutoffs Y₁ Y χ
  heat : OuterChartHeat ε Y E.mean heat
  first : OuterChartSlabBounded Y f
  first_turn : ∀ i, ∀ z ∈ outerChartSlab (Y i), ∀ k, f i (z + (outerChartTurn k).2) = f i z
  first_eq : ∀ i, ∀ z ∈ outerChartSlab (Y i), E.inward i (-ε i, z) =
    outerChartPotential N Λ (ε i) (outerChartBare (lam i)) (-ε i, z) + E.mean i z.1 +
      ε i ^ 3 * f i z

namespace OuterChartArrival

variable (H : OuterChartArrival N Λ ε lam Y₁ Y χ heat E f)
include H

/-- The outgoing data satisfy the uniform bounds for every admissible second trace. -/
theorem input_bounds (ℓ : ℝ) {v : P → InwardTraceParameters → ℝ}
    (hv : OuterChartTraces fun i ↦ outerChartRefCoeff (10 * N) Λ (ε i) (v i)) :
    OuterChartInputBounds ε (outerChartFirstInput N Λ ε lam Y₁ χ heat E f ℓ v) :=
  outerChartMatched_bounds H.entry.small H.entry.envelopes H.isOpen H.entry.isOpen H.subset
    H.cutoffs H.heat H.first ℓ fun a ↦ match a with
      | false => outerChartFirstValue_traces H.cutoffs H.entry.isOpen H.first H.first_turn N Λ ε
      | true => hv

/-- At the reference radius the inward potential equals the outgoing potential
with the first trace, up to the second trace. -/
theorem reference_eq (ℓ : ℝ) (v : P → InwardTraceParameters → ℝ) (i : P)
    {z : InwardTraceParameters} (hz : z ∈ outerChartSlab (Y₁ i)) :
    E.inward i (-ε i, z) - outerChartPotential N Λ (ε i)
      (outerChartFirstInput N Λ ε lam Y₁ χ heat E f ℓ v i) (-ε i, z) =
        -(ε i ^ 4 * outerChartTrace (10 * N) Λ (ε i)
          (outerChartRefCoeff (10 * N) Λ (ε i) (v i)) (-ε i, z)) := by
  have hY := H.entry.isOpen
  have h₁ := outerChartTrace_ref (10 * N) Λ (ε i)
    (outerChartFirstValue_smooth H.cutoffs hY H.first i)
    (outerChartFirstValue_periodic H.cutoffs H.first_turn i)
    (outerChartFirstValue_mean H.cutoffs hY H.first i z.1) z.2
  have h₂ := outerChartPotential_split (N := N) (Λ := Λ) (ε i)
    (outerChartFirstInput N Λ ε lam Y₁ χ heat E f ℓ v i) (-ε i, z)
  have h₃ : (outerChartFirstInput N Λ ε lam Y₁ χ heat E f ℓ v i).c false =
      outerChartRefCoeff (10 * N) Λ (ε i) (outerChartFirstValue χ f i) := rfl
  have h₄ : (outerChartFirstInput N Λ ε lam Y₁ χ heat E f ℓ v i).c true =
      outerChartRefCoeff (10 * N) Λ (ε i) (v i) := rfl
  have h₅ : (outerChartFirstInput N Λ ε lam Y₁ χ heat E f ℓ v i).mean z.1 =
      E.mean i z.1 + ε i ^ 3 * outerChartShiftMean (χ i) (f i) z.1 := by
    change χ i z.1 * E.mean i z.1 + _ = _
    rw [H.cutoffs.eq_one i _ hz, one_mul]
  have h₆ : outerChartFirstValue χ f i z = f i z - outerChartShiftMean (χ i) (f i) z.1 := by
    change outerChartCut (χ i) (f i) z - _ = _
    rw [H.cutoffs.cut_eq i (f i) hz]
    rfl
  have h₇ : outerChartTrace (10 * N) Λ (ε i) (outerChartRefCoeff (10 * N) Λ (ε i)
      (outerChartFirstValue χ f i)) (-ε i, z) = outerChartFirstValue χ f i z := h₁
  dsimp only at h₂
  rw [h₂, h₃, h₄, h₅, h₇, h₆, H.first_eq i z (H.subset i hz)]
  change _ - (outerChartPotential N Λ (ε i) (outerChartBare (lam i)) (-ε i, z) + _ + _ + _) = _
  ring

variable (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) (hM : ∀ i, ε i * M ≤ 2)
  (hL : OuterChartLanding M Y A h) (ℓ)
include hN hΛ hM hL

omit hN hΛ hM hL in
private theorem zero_bounds : OuterChartInputBounds ε
    (outerChartFirstInput N Λ ε lam Y₁ χ heat E f ℓ fun _ _ ↦ 0) :=
  H.input_bounds ℓ (outerChartTraces_zero _ _ _)

/-- The section value with the first trace only is bounded over the charts. -/
theorem section_bounded : OuterChartSlabBounded Y (outerChartSectionValue N Λ ε E
    (outerChartFirstInput N Λ ε lam Y₁ χ heat E f ℓ fun _ _ ↦ 0) A h) :=
  H.entry.sectionValue_bounded hN hΛ hM hL (H.zero_bounds ℓ)

theorem section_turn (i : P) {z : InwardTraceParameters} (hz : z ∈ outerChartSlab (Y i))
    (k : Fin 2) : outerChartSectionValue N Λ ε E (outerChartFirstInput N Λ ε lam Y₁ χ heat E f ℓ
      fun _ _ ↦ 0) A h i (z + (outerChartTurn k).2) = outerChartSectionValue N Λ ε E
        (outerChartFirstInput N Λ ε lam Y₁ χ heat E f ℓ fun _ _ ↦ 0) A h i z :=
  H.entry.sectionValue_turn hN hΛ hM hL (H.zero_bounds ℓ) (fun _ ↦ rfl) i hz k

/-- The coefficients of the second trace satisfy the bounds for traces. The
constants depend on the bounds on the initial section, so on `R₀`. -/
theorem second_traces : OuterChartTraces fun i ↦ outerChartRefCoeff (10 * N) Λ (ε i)
    (outerChartSecondValue N Λ ε lam Y₁ χ heat E f ℓ A h i) :=
  outerChartFirstValue_traces H.cutoffs H.entry.isOpen (H.section_bounded ℓ hN hΛ hM hL)
    (fun i _ hz k ↦ H.section_turn ℓ hN hΛ hM hL i hz k) N Λ ε

omit H hN hΛ hM hL in
/-- The free trace prescribed by zero vanishes. -/
theorem _root_.NLW.outerChartTrace_ref_zero (J : ℕ) (e : ℝ) (x : OutgoingJetPoint) :
    outerChartTrace J Λ e (outerChartRefCoeff J Λ e fun _ ↦ 0) x = 0 := by
  have h₁ (y : ℝ × ℝ) (m : OutgoingLabel) : outerChartRefCoeff J Λ e (fun _ ↦ 0) y m = 0 := by
    unfold outerChartRefCoeff outgoingPotentialTraceCoeff torusTiltCoeff
    simp [AddCircle.fourierCoeffOn_eq_integral]
  unfold outerChartTrace outgoingTraceSeries
  simp [h₁]

omit H hN hΛ hM hL in
private theorem firstInput_lam (ℓ : ℝ) (u : P → InwardTraceParameters → ℝ) (i : P) :
    (outerChartFirstInput N Λ ε lam Y₁ χ heat E f ℓ u i).lam = lam i := rfl

omit H hN hΛ hM hL in
private theorem firstInput_mean (ℓ : ℝ) (u : P → InwardTraceParameters → ℝ) (i : P) (y : ℝ × ℝ) :
    (outerChartFirstInput N Λ ε lam Y₁ χ heat E f ℓ u i).mean y =
      χ i y * E.mean i y + ε i ^ 3 * outerChartShiftMean (χ i) (f i) y := rfl

omit H hN hΛ hM hL in
/-- The second trace adds one term to the potential. The input enters only through its fields. -/
private theorem firstInput_potential (ℓ : ℝ) (v : P → InwardTraceParameters → ℝ) (i : P)
    (x : OutgoingJetPoint) :
    outerChartPotential N Λ (ε i) (outerChartFirstInput N Λ ε lam Y₁ χ heat E f ℓ v i) x =
      outerChartPotential N Λ (ε i)
        (outerChartFirstInput N Λ ε lam Y₁ χ heat E f ℓ (fun _ _ ↦ 0) i) x +
          ε i ^ 4 * outerChartTrace (10 * N) Λ (ε i)
            (outerChartRefCoeff (10 * N) Λ (ε i) (v i)) x := by
  have h₃ (u : P → InwardTraceParameters → ℝ) :
      (outerChartFirstInput N Λ ε lam Y₁ χ heat E f ℓ u i).c false =
        outerChartRefCoeff (10 * N) Λ (ε i) (outerChartFirstValue χ f i) := rfl
  have h₄ (u : P → InwardTraceParameters → ℝ) :
      (outerChartFirstInput N Λ ε lam Y₁ χ heat E f ℓ u i).c true =
        outerChartRefCoeff (10 * N) Λ (ε i) (u i) := rfl
  rw [outerChartPotential_split (ε i) (outerChartFirstInput N Λ ε lam Y₁ χ heat E f ℓ v i),
    outerChartPotential_split (ε i)
      (outerChartFirstInput N Λ ε lam Y₁ χ heat E f ℓ (fun _ _ ↦ 0) i),
    firstInput_lam, firstInput_lam, firstInput_mean, firstInput_mean, h₃, h₃, h₄, h₄,
    outerChartTrace_ref_zero, mul_zero, add_zero]

/-- Section 4.3. With both traces the transition potential `G^in + ε⁴ h` minus the outgoing
potential on the initial section is `ε⁴` times a function of the slow position plus `ε⁵` times a
function with bounded derivatives. The constants depend on the bounds on the initial section, so on
`R₀`. -/
theorem exists_gap : ∃ r : P → InwardTraceParameters → ℝ, OuterChartSlabBounded Y r ∧
    ∀ i, ∀ z ∈ outerChartSlab (Y₁ i), E.inward i (ε i * A i z, z) + ε i ^ 4 * h i z -
      outerChartPotential N Λ (ε i) (outerChartFirstInput N Λ ε lam Y₁ χ heat E f ℓ
        (outerChartSecondValue N Λ ε lam Y₁ χ heat E f ℓ A h) i) (ε i * A i z, z) =
      ε i ^ 4 * outerChartShiftMean (χ i) (outerChartSectionValue N Λ ε E
        (outerChartFirstInput N Λ ε lam Y₁ χ heat E f ℓ fun _ _ ↦ 0) A h i) z.1 +
          ε i ^ 5 * r i z := by
  let sv := outerChartSectionValue N Λ ε E
    (outerChartFirstInput N Λ ε lam Y₁ χ heat E f ℓ fun _ _ ↦ 0) A h
  let v := outerChartSecondValue N Λ ε lam Y₁ χ heat E f ℓ A h
  let T : P → OutgoingJetPoint → ℝ := fun i ↦
    outerChartTrace (10 * N) Λ (ε i) (outerChartRefCoeff (10 * N) Λ (ε i) (v i))
  have hY := H.entry.isOpen
  have hsv := H.section_bounded ℓ hN hΛ hM hL
  have hb : ∀ i, |ε i| ≤ 1 := (H.zero_bounds ℓ).abs_le
  have hT (n : ℕ) : OuterChartScaledBounded n ε T := scaledBounded_outerChartTrace
    (H.second_traces ℓ hN hΛ hM hL) (by omega) H.entry.small
  have ho := H.entry.isOpen_slab
  have hs (i : P) : outerChartSlab (Y i) ⊆ outerChartSlab (Y i) := subset_rfl
  have hj (i : P) {r : ℝ} (hr : r ∈ Ioo (-M) 0) {z : InwardTraceParameters}
      (hz : z ∈ outerChartSlab (Y i)) :
      ((ε i * r, z) : OutgoingJetPoint) ∈ outerChartJetDomain (ε i) :=
    H.entry.stretch_jet hM i (x := (r, z)) ⟨hr, hz⟩
  have h₁ : (-1 : ℝ) ∈ Ioo (-M) 0 := ⟨by linarith [hL.one_lt], by norm_num⟩
  have hend (i : P) (z : InwardTraceParameters) : ((ε i * -1, z) : OutgoingJetPoint) +
      (ε i * (A i z - -1)) • outgoingFlatRadial = (ε i * A i z, z) := by
    refine Prod.ext ?_ (by simp [outgoingFlatRadial])
    change ε i * -1 + ε i * (A i z - -1) * 1 = _
    ring
  have hseg (i : P) {z : InwardTraceParameters} (hz : z ∈ outerChartSlab (Y i)) :
      ((((ε i * -1, z) : OutgoingJetPoint), ε i * (A i z - -1)) : OutgoingJetPoint × ℝ) ∈
        outerChartSegmentDomain outgoingFlatRadial (outerChartJetDomain (ε i)) := by
    refine ⟨hj i h₁ hz, ?_⟩
    change ((ε i * -1, z) : OutgoingJetPoint) + (ε i * (A i z - -1)) • outgoingFlatRadial ∈ _
    rw [hend]
    exact hj i (hL.graph_mem i z hz) hz
  let w : P → InwardTraceParameters → ℝ := fun i z ↦ ∫ t in (0 : ℝ)..1,
    fderiv ℝ (T i) (((ε i * -1, z) : OutgoingJetPoint) +
      (t * (ε i * (A i z - -1))) • outgoingFlatRadial) outgoingFlatRadial
  refine ⟨fun i z ↦ -1 * ((A i z + 1) * w i z), fun n ↦ ?_, fun i z hz ↦ ?_⟩
  · have h₂ : OuterChartScaledBounded n ε fun i ↦ outgoingFlatD outgoingFlatRadial (T i) :=
      (hT (n + 1)).dir (fun _ ↦ outgoingFlatRadial) fun _ ↦ le_rfl
    have h₃ := (h₂.segment (fun _ ↦ isOpen_outerChartJetDomain _)
      (fun _ ↦ convex_outerChartJetDomain _) outgoingFlatRadial).comp_slope
        (outerChart_ray_slope (a := -1) hY hL.graph ε hb n)
        (fun _ ↦ isOpen_outerChartSegmentDomain _ (isOpen_outerChartJetDomain _))
        (fun _ ↦ subset_rfl) ho hs (fun i _ hz ↦ hseg i hz) fun i _ hz ↦ hseg i hz
    exact (((hL.graph n).add (OuterChartJetBounded.const (c := fun _ ↦ 1)
      fun _ ↦ abs_one.le) ho hs).mul h₃ ho hs).const_mul ho hs (c := fun _ ↦ -1)
        (C := 1) fun _ ↦ by simp
  · have hz' := H.subset i hz
    have h₂ := H.entry.sectionValue_eq hN hΛ hM hL (H.zero_bounds ℓ) (fun _ ↦ rfl) i hz'
    have h₃ := H.reference_eq ℓ (fun _ _ ↦ 0) i hz
    rw [outerChartTrace_ref_zero, mul_zero, neg_zero] at h₃
    rw [h₃, zero_add] at h₂
    have h₈ : outerChartPotential N Λ (ε i) (outerChartFirstInput N Λ ε lam Y₁ χ heat E f ℓ v i)
        (ε i * A i z, z) = outerChartPotential N Λ (ε i) (outerChartFirstInput N Λ ε lam Y₁ χ
          heat E f ℓ (fun _ _ ↦ 0) i) (ε i * A i z, z) + ε i ^ 4 * T i (ε i * A i z, z) :=
      firstInput_potential ℓ v i (ε i * A i z, z)
    have h₉ := outerChart_sub_eq_segment (isOpen_outerChartJetDomain (ε i))
      (convex_outerChartJetDomain (ε i)) ((hT 0).1 i) outgoingFlatRadial (hseg i hz')
    dsimp only at h₉
    rw [hend] at h₉
    have h₁₀ : T i (ε i * -1, z) = sv i z - outerChartShiftMean (χ i) (sv i) z.1 := by
      have h₁₁ := outerChartTrace_ref (10 * N) Λ (ε i)
        (outerChartFirstValue_smooth H.cutoffs hY hsv i)
        (outerChartFirstValue_periodic H.cutoffs
          (fun i _ hz k ↦ H.section_turn ℓ hN hΛ hM hL i hz k) i)
        (outerChartFirstValue_mean H.cutoffs hY hsv i z.1) z.2
      rw [mul_neg_one]
      refine (h₁₁ : T i (-ε i, z) = _).trans ?_
      change outerChartCut (χ i) (sv i) z - _ = _
      rw [H.cutoffs.cut_eq i (sv i) hz]
      rfl
    rw [h₁₀] at h₉
    rw [h₈]
    change _ = ε i ^ 4 * outerChartShiftMean (χ i) (sv i) z.1 + _
    have h₁₂ : outerChartSectionValue N Λ ε E
      (outerChartFirstInput N Λ ε lam Y₁ χ heat E f ℓ fun _ _ ↦ 0) A h i z = sv i z := rfl
    rw [h₁₂] at h₂
    have h₁₃ : T i (ε i * A i z, z) - (sv i z - outerChartShiftMean (χ i) (sv i) z.1) =
        ε i * (A i z - -1) * w i z := h₉
    linear_combination h₂ - ε i ^ 4 * h₁₃

end OuterChartArrival

end NLW
