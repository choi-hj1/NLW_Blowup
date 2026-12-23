module

public import NLW.Acoustic.OuterPhaseExpandPacket
public import NLW.Acoustic.OuterPhaseExpandWaveJet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The waves of a packet as terms of the leading primitive

Section 3.4, (3.28) and the proof of Theorem 2 (Section 6.4). The potentials of the incident waves
with their cutoffs satisfy the bounds `OuterPhaseTermBound` with a constant which depends on `N`,
`Λ` and the envelopes but not on `ε`, on the radius `J` or on `κ`. Their waves have the sizes
`OuterPhaseWaveSize` with a numerical constant. The factor `δ` bounds the exponentials of those
waves whose amplitude at the foot of the characteristic does not vanish.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space

variable {N Λ : ℕ} {lam : ℝ × ℝ → ℝ} {i : AngularIndex N} {J ε K a κ δ : ℝ} {c n : UnitSphere}
  {χ : Space → ℝ}

/-- The first two derivatives of the radial cutoff are bounded. -/
theorem exists_outerPhaseExpand_cutoff_two : ∃ b ≥ (1 : ℝ), ∀ t : ℝ,
    |inwardRadialCutoff t| ≤ 1 ∧ OuterPhaseExpandTwo b inwardRadialCutoff t := by
  have hs := contDiff_inwardRadialCutoff
  have hc (m : ℕ) : Continuous (iteratedFDeriv ℝ m inwardRadialCutoff) :=
    hs.continuous_iteratedFDeriv (by simp)
  obtain ⟨b₁, h₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hc 1).continuousOn
  obtain ⟨b₂, h₂⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hc 2).continuousOn
  let b := 1 + |b₁| + |b₂|
  have hb : 1 ≤ b := by
    have := abs_nonneg b₁
    have := abs_nonneg b₂
    linarith only [abs_nonneg b₁, abs_nonneg b₂]
  refine ⟨b, hb, fun t ↦ ⟨?_, ?_⟩⟩
  · rw [inwardRadialCutoff, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact .of_iterated (zero_le_one.trans hb) (hs.contDiffAt.of_le (by simp))
      ((h₁ t ht).trans (by linarith only [le_abs_self b₁, abs_nonneg b₂]))
      ((h₂ t ht).trans (by linarith only [le_abs_self b₂, abs_nonneg b₁]))
  · -- The cutoff is locally constant off the unit interval.
    have hconst : ∃ e : ℝ, inwardRadialCutoff =ᶠ[𝓝 t] fun _ ↦ e := by
      rcases not_and_or.mp ht with h | h
      · refine ⟨1, ?_⟩
        filter_upwards [Iio_mem_nhds (not_le.mp h)] with x hx
        exact inwardRadialCutoff_eq_one ((mem_Iio.mp hx).le.trans (by norm_num))
      · refine ⟨0, ?_⟩
        filter_upwards [Ioi_mem_nhds (not_le.mp h)] with x hx
        exact inwardRadialCutoff_eq_zero ((by norm_num : (1 / 2 : ℝ) ≤ 1).trans (mem_Ioi.mp hx).le)
    obtain ⟨e, he⟩ := hconst
    exact ((OuterPhaseExpandTwo.const e t).congr he).mono (zero_le_one.trans hb)

/-- The potentials of the waves with their cutoffs have bounded first two derivatives on `κ ≥ a ≥ 0`. The
constant depends on `N`, `Λ`, on the bounds `B` of the derivatives of the envelope and on the bound `b`
of the spatial cutoff and of its first two derivatives. -/
theorem exists_outerPhaseExpandPacket_two (N Λ : ℕ) (hN : 1 ≤ N) (hΛ : 4 ≤ Λ) (B : ℕ → ℝ) {b : ℝ}
    (hb : 0 ≤ b) :
    ∃ K₁ ≥ (0 : ℝ), ∀ (lam : ℝ × ℝ → ℝ) (a K : ℝ) (χ : Space → ℝ) (c : UnitSphere),
      ContDiff ℝ ∞ lam → (∀ y, lam y ∈ Icc (0 : ℝ) 1) →
      (∀ j x, ‖iteratedFDeriv ℝ j lam x‖ ≤ B j) → 0 ≤ a → OuterPhaseExpandQuarter N Λ lam a → 1 ≤ K →
        (∀ Y, |χ Y| ≤ b ∧ OuterPhaseExpandTwo b χ Y) →
        ∀ (i : AngularIndex N), ∀ κ ≥ a, ∀ (Y : Space) (z : ℝ),
          OuterPhaseExpandTwo K₁ (outerPhaseExpandPacket N Λ lam K χ c i) (κ, Y, z) := by
  obtain ⟨K₀, hK₀, hpot⟩ := exists_outerPhaseExpandPotential_two N Λ hN hΛ B
  obtain ⟨b₀, hb₀, hcut⟩ := exists_outerPhaseExpand_cutoff_two
  have hb₀' : 0 ≤ b₀ := zero_le_one.trans hb₀
  have hfour {x : ℝ} (hx : 0 ≤ x) : x ≤ x * (1 + 1) ^ 2 := by linarith only [hx]
  refine ⟨4 * (4 * (b₀ * (1 + 1) ^ 2 * (b * (1 + 1) ^ 2)) * (K₀ * (1 + 1) ^ 2)), by positivity, ?_⟩
  intro lam a K χ c hlam hr hB ha hq hK hχ i κ hκ Y z
  let P := ℝ × Space × ℝ
  let p : P := (κ, Y, z)
  let L₁ : P →L[ℝ] ℝ := K⁻¹ • ContinuousLinearMap.fst ℝ ℝ (Space × ℝ)
  let L₂ : P →L[ℝ] Space := (ContinuousLinearMap.fst ℝ Space ℝ).comp (ContinuousLinearMap.snd ℝ ℝ _)
  let L₃ : P →L[ℝ] ℝ × (ℝ × ℝ) × ℝ := (ContinuousLinearMap.fst ℝ ℝ (Space × ℝ)).prod
    (((frameProjectionCLM c).comp L₂).prod
      ((ContinuousLinearMap.snd ℝ Space ℝ).comp (ContinuousLinearMap.snd ℝ ℝ _)))
  have l₂ (w : P) : ‖L₂ w‖ ≤ 1 * ‖w‖ :=
    ((norm_fst_le w.2).trans (norm_snd_le w)).trans_eq (one_mul _).symm
  have l₁ (w : P) : ‖L₁ w‖ ≤ 1 * ‖w‖ := by
    change ‖K⁻¹ * w.1‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hK))]
    exact mul_le_mul (inv_le_one_of_one_le₀ hK) (norm_fst_le w) (norm_nonneg _) zero_le_one
  have l₃ (w : P) : ‖L₃ w‖ ≤ 1 * ‖w‖ := by
    change ‖(w.1, frameProjectionCLM c w.2.1, w.2.2)‖ ≤ _
    rw [one_mul]
    refine max_le (norm_fst_le w) (max_le ?_ ((norm_snd_le w.2).trans (norm_snd_le w)))
    exact ((frameProjectionCLM c).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (norm_frameProjectionCLM_le_one c)).trans ((norm_fst_le w.2).trans (norm_snd_le w)))
  have t₁ : OuterPhaseExpandTwo (b₀ * (1 + 1) ^ 2) (fun q : P ↦ inwardRadialCutoff (q.1 / K)) p := by
    have h₁ := (hcut (L₁ p + 0)).2.comp (F := fun q ↦ L₁ q + 0)
      (OuterPhaseExpandTwo.affine zero_le_one l₁ 0 p)
    refine h₁.congr (Filter.Eventually.of_forall fun q ↦ ?_)
    change inwardRadialCutoff (q.1 / K) = inwardRadialCutoff (K⁻¹ * q.1 + 0)
    rw [add_zero, div_eq_inv_mul]
  have t₂ : OuterPhaseExpandTwo (b * (1 + 1) ^ 2) (fun q : P ↦ χ q.2.1) p := by
    have h₁ := (hχ (L₂ p + 0)).2.comp (F := fun q ↦ L₂ q + 0)
      (OuterPhaseExpandTwo.affine zero_le_one l₂ 0 p)
    refine h₁.congr (Filter.Eventually.of_forall fun q ↦ ?_)
    change χ q.2.1 = χ (q.2.1 + 0)
    rw [add_zero]
  obtain ⟨v₃, h₃⟩ := hpot lam a hlam hr hB ha hq i κ hκ (frameProjection c Y) z
  have t₃ : OuterPhaseExpandTwo (K₀ * (1 + 1) ^ 2) (fun q : P ↦
      outerPhaseExpandPotential N Λ lam i (q.1, frameProjection c q.2.1, q.2.2)) p := by
    have h₀ : L₃ p + 0 = (κ, frameProjection c Y, z) := add_zero _
    have h₁ := OuterPhaseExpandTwo.comp (G := outerPhaseExpandPotential N Λ lam i)
      (F := fun q ↦ L₃ q + 0) (p := p) (c := K₀) (by rw [h₀]; exact h₃)
        (OuterPhaseExpandTwo.affine zero_le_one l₃ 0 p)
    refine h₁.congr (Filter.Eventually.of_forall fun q ↦ ?_)
    exact congrArg (outerPhaseExpandPotential N Λ lam i)
      (add_zero ((q.1, frameProjection c q.2.1, q.2.2) : ℝ × (ℝ × ℝ) × ℝ)).symm
  have v₁ : |inwardRadialCutoff (κ / K)| ≤ b₀ * (1 + 1) ^ 2 :=
    (hcut _).1.trans (hb₀.trans (hfour hb₀'))
  have v₂ : |χ Y| ≤ b * (1 + 1) ^ 2 := (hχ Y).1.trans (hfour hb)
  have v₁₂ : |inwardRadialCutoff (κ / K) * χ Y| ≤ 4 * (b₀ * (1 + 1) ^ 2 * (b * (1 + 1) ^ 2)) := by
    rw [abs_mul]
    have h₁ := mul_le_mul v₁ v₂ (abs_nonneg _) (by positivity)
    have h₂ : 0 ≤ b₀ * (1 + 1) ^ 2 * (b * (1 + 1) ^ 2) := by positivity
    linarith only [h₁, h₂]
  exact (t₁.mul t₂ v₁ v₂).mul t₃ v₁₂ (v₃.trans (hfour hK₀))

/-- The sizes of the waves of a packet at the point `(0, κ, n)`, with the numerical constant
`655360²` and `M = N`. The factor `δ` is such that `exp (-bᵢ (κ - 1)) ≤ 2 δ` for all waves whose
amplitude at the foot of the characteristic is not zero. The spatial cutoff is at most one in
absolute value at the point. -/
theorem outerPhaseExpandPacket_waveSize (hN : 1 ≤ N) (hΛ : 1 ≤ Λ) (hr : ∀ y, lam y ∈ Icc (0 : ℝ) 1)
    (hq : OuterPhaseExpandQuarter N Λ lam a) (hκ : a ≤ κ) (hJ : J ≠ 0) (hε : ε ≠ 0)
    (hχ : |χ (J • (n : Space))| ≤ 1) (e : AngularIndex N → ℝ)
    (hreg : ∀ i, ContDiffAt ℝ 2 (outerPhaseExpandPacket N Λ lam K χ c i)
      (κ, J • (n : Space), outerPhaseExpandLinear N Λ J ε c i (0, κ, (n : Space)) + e i))
    (hδ : 0 ≤ δ) (hexp : ∀ i : AngularIndex N,
      outerPhaseExpandAmplitude N Λ lam i κ (frameProjection c (J • (n : Space))) ≠ 0 →
        Real.exp (-angularDamping N Λ i * (κ - 1)) ≤ 2 * δ) :
    OuterPhaseWaveSize (655360 ^ 2) (Λ : ℝ) (N : ℝ) δ Finset.univ fun i : AngularIndex N ↦
      outerPhaseWaveAt J ε (outerPhaseExpandTerm J (outerPhaseExpandPacket N Λ lam K χ c i))
        (fun q ↦ outerPhaseExpandLinear N Λ J ε c i q + e i) (0, κ, (n : Space)) := by
  have hΛR : (1 : ℝ) ≤ Λ := by exact_mod_cast hΛ
  have hΛ₀ : (0 : ℝ) < Λ := one_pos.trans_le hΛR
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hden : (0 : ℝ) < (Λ : ℝ) ^ 2 * N := by positivity
  set y := frameProjection c (J • (n : Space)) with hy
  set A := inwardRadialCutoff (κ / K) * χ (J • (n : Space)) with hA
  have hA₁ : |A| ≤ 1 := by
    have h₁ : |inwardRadialCutoff (κ / K)| ≤ 1 := by
      rw [inwardRadialCutoff, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    rw [hA, abs_mul]
    exact (mul_le_mul h₁ hχ (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  let z (i : AngularIndex N) := outerPhaseExpandLinear N Λ J ε c i (0, κ, (n : Space)) + e i
  let q (i : AngularIndex N) (t : ℝ) := incidentWave N Λ lam i (κ, y, t)
  have hsh (i : AngularIndex N) : |outerPhaseExpandShift N Λ lam i κ y| ≤ 1 / 4 := hq.shift i hκ y
  have hwave (i : AngularIndex N) (t : ℝ) := abs_incidentWave_le hN hΛ hr (hsh i) t
  have hw (i : AngularIndex N) := outerPhaseWaveAt_term (J := J) (ε := ε)
    (F := outerPhaseExpandPacket N Λ lam K χ c i) (L := outerPhaseExpandLinear N Λ J ε c i)
    (e := e i) (p := (0, κ, (n : Space))) (f := fun t ↦ A * -(q i t / (2 * angularRadial N Λ i)))
    (f' := fun t ↦ A * -(deriv (q i) t / (2 * angularRadial N Λ i))) (hreg i)
    (Filter.Eventually.of_forall fun t ↦ (hasDerivAt_outerPhaseExpandPotential
      ((hsh i).trans_lt (by norm_num)) t).const_mul A)
    ((((hwave i (z i)).1.div_const _).neg).const_mul A)
  have hscaled (i : AngularIndex N) (t r : ℝ) (v : Space) :=
    outerPhaseExpandLinear_scaled (N := N) (Λ := Λ) (c := c) (i := i) hε hJ t r v
  have hproj₀ : frameProjection c 0 = 0 := by
    rw [← frameProjectionCLM_apply, map_zero]
  refine outerPhaseWaveSize_inward (c := 655360) (σ := fun i ↦ angularRadial N Λ i)
    (q := fun i ↦ A * q i (z i)) (q' := fun i ↦ A * deriv (q i) (z i)) (by norm_num) hΛR hNR hδ
      ?_ (fun i _ ↦ ?_) (fun i _ ↦ ?_) (fun i _ ↦ ?_) (fun i _ ↦ ?_) (fun i _ ↦ ?_) (fun i _ ↦ ?_)
      (fun i _ ↦ ?_)
  · rw [Finset.card_univ, card_angular_index hN]
    exact_mod_cast Nat.sub_le (4 * N) 1
  · have h₁ := hscaled i 1 0 0
    rw [smul_zero, hproj₀] at h₁
    obtain ⟨h₂, h₃⟩ := angular_temporal_bounds hN i
    rw [(hw i).1, h₁]
    simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, mul_one, sub_zero, add_zero]
    rw [abs_of_nonneg (zero_le_one.trans h₂)]
    exact h₃.trans (by norm_num)
  · set w := (outerPhaseWaveAt J ε (outerPhaseExpandTerm J (outerPhaseExpandPacket N Λ lam K χ c i))
      (fun q ↦ outerPhaseExpandLinear N Λ J ε c i q + e i) (0, κ, (n : Space))).space
    have h₁ : ⟪w, w⟫_ℝ = ε * outerPhaseExpandLinear N Λ J ε c i (0, 0, J⁻¹ • w) := (hw i).2.2.1 w
    rw [hscaled i 0 0 w, mul_zero, mul_zero, sub_zero, zero_add, real_inner_self_eq_norm_sq] at h₁
    have h₂ : ‖w‖ ^ 2 ≤ 9 * Λ * ‖w‖ := by
      rw [h₁]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_of_pos hΛ₀]
      have h₃ : ‖frameProjection c w‖ ≤ ‖w‖ := by
        have h := (frameProjectionCLM c).le_opNorm w
        rw [frameProjectionCLM_apply] at h
        exact h.trans (mul_le_of_le_one_left (norm_nonneg w) (norm_frameProjectionCLM_le_one c))
      calc _ ≤ (Λ : ℝ) * (9 * ‖w‖) := by
            gcongr
            exact (abs_angularVector_le hN i _).trans (by gcongr)
        _ = _ := by ring
    have h₄ : ‖w‖ ≤ 9 * Λ := by
      rcases (norm_nonneg w).eq_or_lt with h | h
      · rw [← h]
        positivity
      · rw [sq] at h₂
        exact le_of_mul_le_mul_right h₂ h
    exact h₄.trans (by gcongr; norm_num)
  · obtain ⟨h₁, h₂⟩ := angular_radial_bounds hN (Λ : ℝ) i
    refine ⟨le_trans ?_ h₁, h₂.trans (by gcongr; norm_num)⟩
    gcongr
    norm_num
  · have h₁ := hscaled i 0 1 0
    rw [smul_zero, hproj₀] at h₁
    rw [(hw i).2.1, h₁]
    simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, mul_one, zero_sub, add_zero]
  · -- The size of the wave, with the waves of vanishing amplitude separated.
    have h₀ : max |q i (z i)| |deriv (q i) (z i)| ≤ 655360 * δ / ((Λ : ℝ) ^ 2 * N) := by
      by_cases hamp : outerPhaseExpandAmplitude N Λ lam i κ y = 0
      · have h₁ : q i = fun _ ↦ 0 := by
          funext t
          change incidentWave N Λ lam i (κ, y, t) = 0
          rw [incidentWave_eq, hamp, zero_mul, zero_mul]
        rw [h₁, deriv_const, abs_zero, max_self]
        positivity
      · refine (hwave i (z i)).2.trans ?_
        calc _ ≤ 327680 / ((Λ : ℝ) ^ 2 * N) * (2 * δ) :=
              mul_le_mul_of_nonneg_left (hexp i hamp) (by positivity)
          _ = _ := by ring
    have h₁ := max_le_iff.mp h₀
    have hcut (x : ℝ) : |A * x| ≤ |x| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg x) hA₁
    exact max_le ((hcut _).trans h₁.1) ((hcut _).trans h₁.2)
  · rw [(hw i).2.2.2.1]
    ring
  · rw [(hw i).2.2.2.2]
    ring

end NLW
