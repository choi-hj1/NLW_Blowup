module

public import NLW.Acoustic.OuterChartDataWide

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The leading primitives between the matching radius and the graphs

Section 4.3, for the proof of (4.16): the sum of the leading primitives at `κ = 1` and at the
reference radius `κ = 1 - ε²` differ by `ε` times a function of the slow position and the angles
which is bounded with all its derivatives, uniformly over the envelopes and the scales.
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

variable {P : Type*} {n N Λ : ℕ} {ε : P → ℝ} {δ : ℝ} {lam : P → ℝ × ℝ → ℝ}

/-- The sum of the leading primitives `F₀^out` at the radius `κ`, as a function of
the slow position and the angles. -/
@[expose] noncomputable def outerChartPrimitiveSum (N Λ : ℕ) (l : ℝ × ℝ → ℝ) (e κ : ℝ)
    (z : InwardTraceParameters) : ℝ :=
  ∑ a : AngularIndex N, outgoingAngularPrimitive N Λ l a
    (κ, z.1, outgoingAngularPhase N Λ e a κ z.2)

/-- One primitive on the wide domain, through its profile. -/
private noncomputable def wideTerm (N Λ : ℕ) (a : AngularIndex N) (l : ℝ × ℝ → ℝ) (e : ℝ)
    (x : OutgoingJetPoint) : ℝ :=
  outerChartPrimitiveProfile (angularTemporal N a) (planarNormSq (angularWaveVector N Λ a))
    (1 + e * x.1, outerChartFoot (angularTemporal N a) (angularWaveVector N Λ a)
      (incidentAmplitude N Λ l) (1 + e * x.1) x.2.1,
      outgoingAngularPhase N Λ e a (1 + e * x.1) x.2.2)

private theorem exists_period (z : ℝ) : ∃ m : ℤ, z + m * (2 * Real.pi) ∈ Icc 0 (2 * Real.pi) := by
  obtain ⟨m, hm, _⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos z 0
  refine ⟨m, ?_⟩
  rw [zero_add, zsmul_eq_mul] at hm
  exact ⟨hm.1, hm.2.le⟩

private theorem profile_bounded {ν K M : ℝ} (hν : 0 < ν) (hK : 0 < K)
    (hb : Icc (-1 : ℝ) (1 + δ) ⊆ outerChartBranch ν K) :
    OuterChartJetBounded n (fun _ : P ↦ {q : ℝ × ℝ × ℝ | q.1 ∈ outerChartBranch ν K})
      (fun _ ↦ {q | q.1 ∈ Icc (-1 : ℝ) (1 + δ) ∧ q.2.1 ∈ Icc 0 M})
        fun _ ↦ outerChartPrimitiveProfile ν K := by
  refine OuterChartJetBounded.of_compact_add ((isOpen_outerChartBranch ν K).preimage continuous_fst)
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) :
      IsCompact (Icc (-1 : ℝ) (1 + δ) ×ˢ Icc 0 M ×ˢ Icc 0 (2 * Real.pi)))
    (fun q hq ↦ hb hq.1) (contDiffOn_outerChartPrimitiveProfile hν hK) (fun q hq ↦ ?_) n
  obtain ⟨m, hm⟩ := exists_period q.2.2
  refine ⟨(0, 0, m * (2 * Real.pi)), ⟨?_, ?_, hm⟩, fun e ↦ ?_⟩
  · change q.1 + 0 ∈ _
    rw [add_zero]
    exact hq.1
  · change q.2.1 + 0 ∈ _
    rw [add_zero]
    exact hq.2
  · have h := (periodic_outerChartPrimitiveProfile (n := ν) (K := K) e.1 e.2.1).int_mul m e.2.2
    change outerChartPrimitiveProfile ν K (e.1 + 0, e.2.1 + 0, e.2.2 + _) = _
    rw [add_zero, add_zero]
    exact h

private theorem amplitude_slope (h : OuterChartEnvelopes lam) :
    OuterChartJetSlope n (fun _ : P ↦ univ) (fun _ ↦ univ)
      fun i ↦ incidentAmplitude N (Λ : ℝ) (lam i) := by
  have h₁ : OuterChartJetSlope n (fun _ : P ↦ (univ : Set (ℝ × ℝ))) (fun _ ↦ univ) lam := by
    choose C hC using h.jets
    refine ⟨fun i ↦ (h.smooth i).contDiffOn, ∑ m ∈ Finset.range (n + 1), |C m|,
      fun m _ hm i e _ ↦ ((hC m i e).trans (le_abs_self _)).trans ?_⟩
    exact Finset.single_le_sum (f := fun m ↦ |C m|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  have h₂ := h₁.clm (fun _ ↦ isOpen_univ) (fun _ ↦ subset_rfl)
    (fun _ ↦ (245760 / ((Λ : ℝ) ^ 2 * (N : ℝ))) • ContinuousLinearMap.id ℝ ℝ) fun _ ↦ le_rfl
  refine h₂.congr (fun _ ↦ isOpen_univ) (fun _ ↦ subset_rfl) fun i y _ ↦ ?_
  change 245760 * lam i y / _ = 245760 / _ * lam i y
  ring

section

variable (h : OuterChartEnvelopes lam) (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ)
  (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1) (hb : ∀ a : AngularIndex N, Icc (-1 : ℝ) (1 + δ) ⊆
    outerChartBranch (angularTemporal N a) (planarNormSq (angularWaveVector N Λ a)))
include h hN hΛ hε hb

private theorem wideTerm_bounded (a : AngularIndex N) :
    OuterChartWideBounded δ n ε fun i ↦ wideTerm N Λ a (lam i) (ε i) := by
  obtain ⟨hn, hk⟩ := outerChartAngular_pos hN hΛ a
  have ho (i : P) := isOpen_outerChartWideDomain δ (ε i)
  have hs (i : P) : outerChartWideDomain δ (ε i) ⊆ outerChartWideDomain δ (ε i) := subset_rfl
  have hX := outerChartWide_radial_slope (n := n) (δ := δ) hε (isOpen_outerChartBranch _ _) (hb a)
    (contDiffOn_outerChartTranslation (k := angularWaveVector N Λ a) hn)
  have hy : OuterChartJetSlope n (fun i ↦ outerChartWideDomain δ (ε i))
      (fun i ↦ outerChartWideDomain δ (ε i)) fun (_ : P) x ↦
        ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ ((ℝ × ℝ) × (ℝ × ℝ)))) x := outerChartWide_linear_slope _
  have hf := (amplitude_slope (n := n) (N := N) (Λ := Λ) h).comp
    (hy.add (hX.clm ho hs (fun _ ↦ -ContinuousLinearMap.id ℝ (ℝ × ℝ)) fun _ ↦ le_rfl) ho hs)
    (fun _ ↦ isOpen_univ) (fun _ ↦ subset_rfl) ho hs (fun _ ↦ mapsTo_univ _ _)
      (fun _ ↦ mapsTo_univ _ _)
  have ht : OuterChartJetSlope n (fun i ↦ outerChartWideDomain δ (ε i))
      (fun i ↦ outerChartWideDomain δ (ε i)) fun i (x : OutgoingJetPoint) ↦ 1 + ε i * x.1 :=
    outerChartWide_radial_slope hε isOpen_univ (subset_univ _) contDiff_id.contDiffOn
  have hm := ht.prodMk (hf.prodMk (outerChartWide_phase_slope hε hN hΛ a (hb a)) ho hs) ho hs
  refine ((profile_bounded (P := P) (M := 245760 / ((Λ : ℝ) ^ 2 * (N : ℝ))) hn hk
    (hb a)).comp_slope hm (fun _ ↦ (isOpen_outerChartBranch _ _).preimage continuous_fst)
      (fun _ q hq ↦ hb a hq.1) ho hs (fun _ x hx ↦ hb a (Ioo_subset_Icc_self hx))
      fun i x hx ↦ ⟨Ioo_subset_Icc_self hx, ?_⟩).congr ho hs fun i x _ ↦ ?_
  · exact outerChart_incidentAmplitude_mem h ((by decide : 0 < (2457600 : ℕ)).trans_le hN)
      (Nat.cast_pos.mpr ((by decide : 0 < (4 : ℕ)).trans_le hΛ)) i _
  · unfold wideTerm outerChartFoot
    congr 1

omit hε hb in
private theorem wideTerm_eq (i : P) {x : OutgoingJetPoint} (hx : 1 + ε i * x.1 ≤ 1) :
    ∑ a, wideTerm N Λ a (lam i) (ε i) x =
      outerChartPrimitiveSum N Λ (lam i) (ε i) (1 + ε i * x.1) x.2 :=
  Finset.sum_congr rfl fun a _ ↦ (outgoingIncidentPrimitive_eq_outerChart
    (outerChartAngular_pos hN hΛ a).1.ne' hx
      (abs_outerChartAngular_slope_le hN hΛ h a i hx _) _).symm

end

/-- The sums of the leading primitives at `κ = 1` and at `κ = 1 - ε²` differ by `ε`
times a family with uniformly bounded derivatives of every order. -/
theorem exists_outerChartEdge (h : OuterChartEnvelopes lam) (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ)
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1) : ∃ e : P → InwardTraceParameters → ℝ,
      (∀ n, OuterChartJetBounded n (fun _ ↦ univ) (fun _ ↦ univ) e) ∧
      ∀ i z, outerChartPrimitiveSum N Λ (lam i) (ε i) 1 z =
        outerChartPrimitiveSum N Λ (lam i) (ε i) (1 - ε i ^ 2) z + ε i * e i z := by
  obtain ⟨δ, hδ, hb⟩ := exists_outerChartWide hN hΛ
  let b : OutgoingJetPoint := outgoingFlatRadial
  let F : P → OutgoingJetPoint → ℝ := fun i x ↦ ∑ a, wideTerm N Λ a (lam i) (ε i) x
  have ho (i : P) := isOpen_outerChartWideDomain δ (ε i)
  have hs (i : P) : outerChartWideDomain δ (ε i) ⊆ outerChartWideDomain δ (ε i) := subset_rfl
  have hc (i : P) := convex_outerChartWideDomain δ (ε i)
  have hF (n : ℕ) : OuterChartWideBounded δ n ε F := OuterChartJetBounded.sum _
    (fun a _ ↦ wideTerm_bounded h hN hΛ hε hb a) ho hs
  let q : P → InwardTraceParameters → OutgoingJetPoint × ℝ := fun i z ↦ ((-ε i, z), ε i)
  have hmem (i : P) {t : ℝ} (ht : t ∈ Icc (-ε i) 0) (z : InwardTraceParameters) :
      ((t, z) : OutgoingJetPoint) ∈ outerChartWideDomain δ (ε i) := by
    have h₁ := hε i
    have h₂ : ε i * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h₁.1.le ht.2
    have h₃ : -1 ≤ ε i * t := by nlinarith [ht.1]
    exact ⟨by linarith, by linarith⟩
  have hq (i : P) (z : InwardTraceParameters) :
      q i z ∈ outerChartSegmentDomain b (outerChartWideDomain δ (ε i)) := by
    refine ⟨hmem i ⟨le_rfl, by linarith [(hε i).1]⟩ z, ?_⟩
    have h₁ : (q i z).1 + (q i z).2 • b = ((0, z) : OutgoingJetPoint) := by
      simp [q, b, outgoingFlatRadial]
    change (q i z).1 + (q i z).2 • b ∈ _
    rw [h₁]
    exact hmem i ⟨by linarith [(hε i).1], le_rfl⟩ z
  let e : P → InwardTraceParameters → ℝ := fun i z ↦
    ∫ t in (0 : ℝ)..1, fderiv ℝ (F i) ((q i z).1 + (t * (q i z).2) • b) b
  refine ⟨e, fun n ↦ ?_, fun i z ↦ ?_⟩
  · have h₁ : OuterChartWideBounded δ n ε fun i x ↦ fderiv ℝ (F i) x b :=
      (hF (n + 1)).slope.directional ho hs (fun _ ↦ b) fun _ ↦ le_rfl
    have h₂ : OuterChartJetSlope n (fun _ : P ↦ (univ : Set InwardTraceParameters))
        (fun _ ↦ univ) q := by
      let L : InwardTraceParameters →L[ℝ] OutgoingJetPoint × ℝ :=
        ((0 : InwardTraceParameters →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)).prod 0
      refine ((OuterChartJetSlope.const fun i ↦ ((-ε i, 0), ε i)).add
        (OuterChartJetSlope.linear (fun _ : P ↦ L) fun _ ↦ le_rfl) (fun _ ↦ isOpen_univ)
          fun _ ↦ subset_rfl).congr (fun _ ↦ isOpen_univ) (fun _ ↦ subset_rfl) fun i z _ ↦ ?_
      change ((-ε i, z), ε i) = ((-ε i, (0 : InwardTraceParameters)), ε i) + ((0, z), 0)
      simp
    exact (h₁.segment ho hc b).comp_slope h₂ (fun _ ↦ isOpen_outerChartSegmentDomain b (ho _))
      (fun _ ↦ subset_rfl) (fun _ ↦ isOpen_univ) (fun _ ↦ subset_rfl) (fun i z _ ↦ hq i z)
        fun i z _ ↦ hq i z
  · have h₁ := outerChart_sub_eq_segment (ho i) (hc i) ((hF 0).1 i) b (hq i z)
    have h₂ : (q i z).1 + (q i z).2 • b = ((0, z) : OutgoingJetPoint) := by
      simp [q, b, outgoingFlatRadial]
    rw [h₂] at h₁
    have h₃ := wideTerm_eq (ε := ε) h hN hΛ i (x := (0, z)) (by simp)
    have h₄ := wideTerm_eq (ε := ε) h hN hΛ i (x := (-ε i, z)) (by
      change 1 + ε i * -ε i ≤ 1
      nlinarith [(hε i).1])
    have h₅ : 1 + ε i * (0 : ℝ) = 1 := by ring
    have h₆ : 1 + ε i * -ε i = 1 - ε i ^ 2 := by ring
    dsimp only at h₃ h₄
    rw [h₅] at h₃
    rw [h₆] at h₄
    rw [← h₃, ← h₄]
    change F i (0, z) = F i (-ε i, z) + ε i * e i z
    linear_combination h₁

end NLW
