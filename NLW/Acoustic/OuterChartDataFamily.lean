module

public import NLW.Acoustic.OuterChartDataEnvelope
public import NLW.Angular.OutgoingParticularExpansion

import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outgoing waves, primitives and pair corrections are uniformly bounded

Section 4.1, (4.6), and Lemma 4.5, where the products of two waves are divided by the bracket in
(4.17): for `N ≥ 2457600` and `Λ ≥ 4`, every fixed number of derivatives of the waves, of their
primitives and of the corrections for two different waves is bounded on `-1 < κ < 1`, uniformly over
all envelopes with common derivative bounds.
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

variable {P : Type*} {n : ℕ}

private theorem exists_period (z : ℝ) : ∃ m : ℤ, z + m * (2 * Real.pi) ∈ Icc 0 (2 * Real.pi) := by
  obtain ⟨m, hm, _⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos z 0
  refine ⟨m, ?_⟩
  rw [zero_add, zsmul_eq_mul] at hm
  exact ⟨hm.1, hm.2.le⟩

/-- A profile of one wave is bounded with its derivatives on a compact range of
radii and amplitudes, uniformly in the phase. -/
private theorem profile_bounded {ν K M : ℝ} (hK : 0 ≤ K) {g : ℝ × ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g {q | q.1 ∈ outerChartBranch ν K})
    (hp : ∀ t a, Function.Periodic (fun z ↦ g (t, a, z)) (2 * Real.pi)) :
    OuterChartJetBounded n (fun _ : P ↦ {q : ℝ × ℝ × ℝ | q.1 ∈ outerChartBranch ν K})
      (fun _ ↦ {q | q.1 ∈ Icc (-1 : ℝ) 1 ∧ q.2.1 ∈ Icc 0 M}) fun _ ↦ g := by
  refine OuterChartJetBounded.of_compact_add ((isOpen_outerChartBranch ν K).preimage continuous_fst)
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) :
      IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc 0 M ×ˢ Icc 0 (2 * Real.pi)))
    (fun q hq ↦ mem_outerChartBranch hK hq.1.2) hg (fun q hq ↦ ?_) n
  obtain ⟨m, hm⟩ := exists_period q.2.2
  refine ⟨(0, 0, m * (2 * Real.pi)), ⟨?_, ?_, hm⟩, fun e ↦ ?_⟩
  · change q.1 + 0 ∈ _
    rw [add_zero]
    exact hq.1
  · change q.2.1 + 0 ∈ _
    rw [add_zero]
    exact hq.2
  · have h := (hp e.1 e.2.1).int_mul m e.2.2
    change g (e.1 + 0, e.2.1 + 0, e.2.2 + _) = _
    rw [add_zero, add_zero]
    exact h

section Angular

variable {N Λ : ℕ} {lam : P → ℝ × ℝ → ℝ}

theorem outerChartAngular_pos (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) (a : AngularIndex N) :
    0 < angularTemporal N a ∧ 0 < planarNormSq (angularWaveVector N Λ a) := by
  have hN₁ : 1 ≤ N := (by decide : 1 ≤ (2457600 : ℕ)).trans hN
  have hΛR : (0 : ℝ) < Λ := Nat.cast_pos.mpr ((by decide : 0 < (4 : ℕ)).trans_le hΛ)
  have hn := zero_lt_one.trans_le (angular_temporal_bounds hN₁ a).1
  have h := (div_pos (pow_pos hΛR 2) (by norm_num : (0 : ℝ) < 32)).trans_le
    (angular_radial_bounds hN₁ (Λ : ℝ) a).1
  exact ⟨hn, (div_pos_iff_of_pos_right (mul_pos (by norm_num) hn)).mp h⟩

/-- The amplitude of a wave of the angular family at a point. -/
@[expose] noncomputable def outerChartAngularFoot (N Λ : ℕ) (a : AngularIndex N) (l : ℝ × ℝ → ℝ)
    (p : OutgoingPairPoint) : ℝ :=
  outerChartFoot (angularTemporal N a) (angularWaveVector N Λ a) (incidentAmplitude N Λ l) p.1 p.2.1

theorem abs_outerChartAngular_slope_le (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) (h : OuterChartEnvelopes lam)
    (a : AngularIndex N) (i : P) {t : ℝ} (ht : t ≤ 1) (y : ℝ × ℝ) :
    |outgoingDisplacement (outgoingIncidentLinear (angularTemporal N a)
        (planarNormSq (angularWaveVector N Λ a))) (outgoingIncidentNonlinear (angularTemporal N a)
        (planarNormSq (angularWaveVector N Λ a))) t *
      incidentAmplitude N Λ (lam i) y| ≤ 1 / 2 := by
  have hN₁ : 1 ≤ N := (by decide : 1 ≤ (2457600 : ℕ)).trans hN
  have hΛR : (0 : ℝ) < Λ := Nat.cast_pos.mpr ((by decide : 0 < (4 : ℕ)).trans_le hΛ)
  obtain ⟨hn, hk⟩ := outerChartAngular_pos hN hΛ a
  have hN' : (2457600 : ℝ) ≤ N := by exact_mod_cast hN
  have h₁ := abs_outgoingAngular_shift_mul_le (Λ := (Λ : ℝ)) hN₁ hΛR (h.range i) a ht y
  rw [outgoingIncidentShift_eq hn.ne' hk.le ht] at h₁
  refine h₁.trans ((div_le_iff₀ (by linarith)).mpr ?_)
  linarith

private theorem foot_map (h : OuterChartEnvelopes lam) (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ)
    (a : AngularIndex N) : OuterChartJetSlope n (fun _ : P ↦ outerChartPairDomain) (fun _ ↦ outerChartPairDomain)
      (fun i p ↦ outerChartAngularFoot N Λ a (lam i) p) :=
  jetSlope_outerChartFoot h (outerChartAngular_pos hN hΛ a).1

private theorem fst_map : OuterChartJetSlope n (fun _ : P ↦ outerChartPairDomain) (fun _ ↦ outerChartPairDomain)
    fun _ p ↦ ContinuousLinearMap.fst ℝ ℝ ((ℝ × ℝ) × ℝ × ℝ) p :=
  OuterChartJetSlope.linear (fun _ ↦ _) (fun _ ↦ le_rfl)

private noncomputable def phasePair : OutgoingPairPoint →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)).comp
    (ContinuousLinearMap.snd ℝ ℝ ((ℝ × ℝ) × ℝ × ℝ))

private theorem phase_map (L : ℝ × ℝ →L[ℝ] ℝ) :
    OuterChartJetSlope n (fun _ : P ↦ outerChartPairDomain) (fun _ ↦ outerChartPairDomain)
      fun _ p ↦ (L.comp phasePair) p :=
  OuterChartJetSlope.linear (fun _ ↦ _) (fun _ ↦ le_rfl)

private theorem foot_mem (h : OuterChartEnvelopes lam) (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ)
    (a : AngularIndex N) (i : P) (p : OutgoingPairPoint) :
    outerChartAngularFoot N Λ a (lam i) p ∈ Icc (0 : ℝ) (245760 / ((Λ : ℝ) ^ 2 * (N : ℝ))) :=
  outerChart_incidentAmplitude_mem h ((by decide : 0 < (2457600 : ℕ)).trans_le hN)
    (Nat.cast_pos.mpr ((by decide : 0 < (4 : ℕ)).trans_le hΛ)) i _

private theorem single_bounded (h : OuterChartEnvelopes lam) (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ)
    (a : AngularIndex N) {g : ℝ × ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g
      {q | q.1 ∈ outerChartBranch (angularTemporal N a) (planarNormSq (angularWaveVector N Λ a))})
    (hp : ∀ t a, Function.Periodic (fun z ↦ g (t, a, z)) (2 * Real.pi)) :
    OuterChartJetBounded n (fun _ : P ↦ outerChartPairDomain) (fun _ ↦ outerChartPairDomain) fun i p ↦
      g (p.1, outerChartAngularFoot N Λ a (lam i) p, p.2.2.1) := by
  have ho := isOpen_outerChartPairDomain
  have hk := (outerChartAngular_pos hN hΛ a).2.le
  have hm := fst_map.prodMk ((foot_map h hN hΛ a).prodMk
    (phase_map (n := n) (P := P) (ContinuousLinearMap.fst ℝ ℝ ℝ))
    (fun _ ↦ ho) (fun _ ↦ subset_rfl)) (fun _ ↦ ho) (fun _ ↦ subset_rfl)
  exact (profile_bounded hk hg hp).comp_slope hm
    (fun _ ↦ (isOpen_outerChartBranch _ _).preimage continuous_fst)
    (fun _ q hq ↦ mem_outerChartBranch hk hq.1.2) (fun _ ↦ ho) (fun _ ↦ subset_rfl)
    (fun _ p hp ↦ mem_outerChartBranch hk hp.2.le)
    (fun i p hp ↦ ⟨Ioo_subset_Icc_self hp, foot_mem h hN hΛ a i p⟩)

/-- Every outgoing wave of the family is bounded with all fixed derivatives,
uniformly over the envelopes. -/
theorem jetBounded_outerChartWave (h : OuterChartEnvelopes lam) (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ)
    (a : AngularIndex N) :
    OuterChartJetBounded n (fun _ : P ↦ outerChartPairDomain) (fun _ ↦ outerChartPairDomain) fun i p ↦
      outgoingIncidentWave (angularTemporal N a) (angularWaveVector N Λ a)
        (incidentAmplitude N Λ (lam i)) (p.1, p.2.1, p.2.2.1) := by
  obtain ⟨hn, hk⟩ := outerChartAngular_pos hN hΛ a
  refine (single_bounded h hN hΛ a (contDiffOn_outerChartWaveProfile hn hk.le)
    periodic_outerChartWaveProfile).congr (fun _ ↦ isOpen_outerChartPairDomain) (fun _ ↦ subset_rfl)
    fun i p hp ↦ ?_
  exact outgoingIncidentWave_eq_outerChart hn.ne' hp.2.le
    (abs_outerChartAngular_slope_le hN hΛ h a i hp.2.le _) _

/-- Every primitive of the family is bounded with all fixed derivatives,
uniformly over the envelopes. -/
theorem jetBounded_outerChartPrimitive (h : OuterChartEnvelopes lam) (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ)
    (a : AngularIndex N) :
    OuterChartJetBounded n (fun _ : P ↦ outerChartPairDomain) (fun _ ↦ outerChartPairDomain) fun i p ↦
      outgoingAngularPrimitive N Λ (lam i) a (p.1, p.2.1, p.2.2.1) := by
  obtain ⟨hn, hk⟩ := outerChartAngular_pos hN hΛ a
  refine (single_bounded h hN hΛ a (contDiffOn_outerChartPrimitiveProfile hn hk)
    periodic_outerChartPrimitiveProfile).congr (fun _ ↦ isOpen_outerChartPairDomain) (fun _ ↦ subset_rfl)
    fun i p hp ↦ ?_
  exact outgoingIncidentPrimitive_eq_outerChart hn.ne' hp.2.le
    (abs_outerChartAngular_slope_le hN hΛ h a i hp.2.le _) _

private noncomputable def swapPhases : OutgoingPairPoint →L[ℝ] OutgoingPairPoint :=
  (ContinuousLinearMap.fst ℝ ℝ ((ℝ × ℝ) × ℝ × ℝ)).prod
    (((ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ ((ℝ × ℝ) × ℝ × ℝ))).prod
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp phasePair).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp phasePair)))

private theorem swapped {g : P → OutgoingPairPoint → ℝ}
    (hg : OuterChartJetBounded n (fun _ : P ↦ outerChartPairDomain) (fun _ ↦ outerChartPairDomain) g) :
    OuterChartJetBounded n (fun _ : P ↦ outerChartPairDomain) (fun _ ↦ outerChartPairDomain) fun i p ↦
      g i (p.1, p.2.1, p.2.2.2, p.2.2.1) :=
  hg.comp_slope (h := fun _ p ↦ swapPhases p) (OuterChartJetSlope.linear (fun _ ↦ _) (fun _ ↦ le_rfl))
    (fun _ ↦ isOpen_outerChartPairDomain) (fun _ ↦ subset_rfl) (fun _ ↦ isOpen_outerChartPairDomain)
    (fun _ ↦ subset_rfl) (fun _ _ hp ↦ hp) (fun _ _ hp ↦ hp)

/-- A function of the radius which is smooth near `-1 ≤ κ ≤ 1`. -/
theorem jetBounded_outerChartRadial {V : Set ℝ} (hV : IsOpen V) (hKV : Icc (-1 : ℝ) 1 ⊆ V) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g V) :
    OuterChartJetBounded n (fun _ : P ↦ outerChartPairDomain) (fun _ ↦ outerChartPairDomain) fun _ p ↦ g p.1 :=
  (OuterChartJetBounded.of_compact hV isCompact_Icc hKV hg n).comp_slope fst_map (fun _ ↦ hV) (fun _ ↦ hKV)
    (fun _ ↦ isOpen_outerChartPairDomain) (fun _ ↦ subset_rfl)
    (fun _ _ hp ↦ hKV (Ioo_subset_Icc_self hp)) (fun _ _ hp ↦ Ioo_subset_Icc_self hp)

private theorem factor_bounded (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) {a b : AngularIndex N}
    (hab : a ≠ b) : OuterChartJetBounded n (fun _ : P ↦ outerChartPairDomain) (fun _ ↦ outerChartPairDomain)
      fun _ p ↦ 2 * outgoingAngularRoot N Λ a p.1 * outgoingAngularRoot N Λ b p.1 /
        outgoingCrossSymbol p.1 (angularTemporal N a) (angularTemporal N b)
          (angularWaveVector N Λ a) (angularWaveVector N Λ b)
          (outgoingAngularRoot N Λ a p.1) (outgoingAngularRoot N Λ b p.1) := by
  have hN₀ : 0 < N := (by decide : 0 < (2457600 : ℕ)).trans_le hN
  have hΛ₀ : 0 < Λ := (by decide : 0 < (4 : ℕ)).trans_le hΛ
  obtain ⟨hn₁, hk₁⟩ := outerChartAngular_pos hN hΛ a
  obtain ⟨hn₂, hk₂⟩ := outerChartAngular_pos hN hΛ b
  have hdir : angularTemporal N b • angularWaveVector N Λ a ≠
      angularTemporal N a • angularWaveVector N Λ b := by
    let L := incidentLabels hN₀ hΛ
    simpa only [IncidentLabels.outgoingTemporal, IncidentLabels.outgoingWaveVector,
      L.temporal_eq, L.wave_vector_eq] using L.outgoing_directions_nonproportional hN₀ hΛ₀ hab
  let U := outerChartBranch (angularTemporal N a) (planarNormSq (angularWaveVector N Λ a)) ∩
    outerChartBranch (angularTemporal N b) (planarNormSq (angularWaveVector N Λ b))
  let c : ℝ → ℝ := fun t ↦ outgoingCrossSymbol t (angularTemporal N a) (angularTemporal N b)
    (angularWaveVector N Λ a) (angularWaveVector N Λ b)
    (outgoingAngularRoot N Λ a t) (outgoingAngularRoot N Λ b t)
  have hU : IsOpen U := (isOpen_outerChartBranch _ _).inter (isOpen_outerChartBranch _ _)
  have h₁ : ContDiffOn ℝ ∞ (outgoingAngularRoot N Λ a) U :=
    (contDiffOn_outerChartRoot hn₁).mono inter_subset_left
  have h₂ : ContDiffOn ℝ ∞ (outgoingAngularRoot N Λ b) U :=
    (contDiffOn_outerChartRoot hn₂).mono inter_subset_right
  have hc : ContDiffOn ℝ ∞ c U := by
    unfold c outgoingCrossSymbol
    fun_prop
  have hV : IsOpen (U ∩ c ⁻¹' {0}ᶜ) := hc.continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton
  refine jetBounded_outerChartRadial (g := fun t ↦ 2 * outgoingAngularRoot N Λ a t *
    outgoingAngularRoot N Λ b t / c t) hV (fun t ht ↦ ?_) ?_
  · refine ⟨⟨mem_outerChartBranch hk₁.le ht.2, mem_outerChartBranch hk₂.le ht.2⟩, ?_⟩
    exact (outgoing_cross_symbol_pos (outgoing_symbol_root_eq_zero _ hn₁.ne' ht.2)
      (outgoing_symbol_root_eq_zero _ hn₂.ne' ht.2) (outgoingIncident_root_pos hn₁ hk₁)
      (outgoingIncident_root_pos hn₂ hk₂) hdir).ne'
  · exact ((contDiffOn_const.mul (h₁.mono inter_subset_left)).mul (h₂.mono inter_subset_left)).div
      (hc.mono inter_subset_left) fun t ht ↦ ht.2

/-- The corrections for two different waves are bounded with all fixed
derivatives, uniformly over the envelopes. -/
theorem jetBounded_outerChartPair (h : OuterChartEnvelopes lam) (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ)
    {a b : AngularIndex N} (hab : a ≠ b) :
    OuterChartJetBounded n (fun _ : P ↦ outerChartPairDomain) (fun _ ↦ outerChartPairDomain) fun i ↦
      outgoingPairProfile N Λ (lam i) a b := by
  have ho (_ : P) := isOpen_outerChartPairDomain
  have hs (_ : P) : outerChartPairDomain ⊆ outerChartPairDomain := subset_rfl
  exact (factor_bounded hN hΛ hab).mul
    (((jetBounded_outerChartWave h hN hΛ a).mul (swapped (jetBounded_outerChartPrimitive h hN hΛ b)) ho hs).add
      ((jetBounded_outerChartPrimitive h hN hΛ a).mul (swapped (jetBounded_outerChartWave h hN hΛ b)) ho hs)
      ho hs) ho hs

end Angular

end NLW
