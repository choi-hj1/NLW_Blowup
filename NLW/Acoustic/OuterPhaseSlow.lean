module

public import NLW.Acoustic.OuterPhaseWords
public import NLW.Acoustic.OuterSlowHeight
import NLW.Acoustic.OuterSlowGlue
import NLW.Angular.InverseWords
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The slow region in the phase geometry

Theorem 2 (Section 6.4): between the packets the comparison with the solution of Lemma 4.7 gives all
estimates directly, and on `𝒪` it gives the sign of `R_κ`. The slow solution and its bounds are
hypotheses. There are no waves, the radial part has `g₁ = 1/2`, and `g₂ = -V_s / 2` is between `-(9
Γ / 8) / R₀` and `-(Γ / 12) ε²`.
-/

public section

noncomputable section

open Filter Set
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

local notation "Profile" => ℝ × ℝ × Space

variable {ι : Type*} {ε Γ c₀ ℓ C R₀ J a b η κ : ℝ} {k m : ℕ} {D : Set UnitSphere}
  {Ri Gi : Space → ℝ} {V P : ℝ × Space → ℝ} {w : ι → OuterPhaseWave} {n : UnitSphere}

private theorem word_eventually_zero {u : UnitSphere → ℝ} (h : u =ᶠ[𝓝 n] fun _ ↦ 0)
    (v : List (Fin 3 × Fin 3)) : scaledSphereWord J v u n = 0 := by
  have h₁ := (scaledSphereWord_congr_nhds h J v).eq_of_nhds
  have h₂ := scaledSphereWord_const_mul J v 0 (fun _ : UnitSphere ↦ (0 : ℝ))
  have h₃ := congrFun h₂ n
  simp only [mul_zero, zero_mul] at h₃
  exact h₁.trans h₃

/-- The slow solution as a profile without waves, at a point of the disk whose slow time is interior
to `[a, b]`, for `a = ε² R₀`, slow time at most `3 / 2`, `Γ, R₀, ε > 0`, a potential with two derivatives and the bounds
through order two. The error `η` must bound the size of the velocity, the gradients of the potential and of
the velocity, and the second rotations of the potential in `OuterSlowBounds`. -/
theorem exists_outerPhaseLeading_of_slow (h : OuterSlowSolution ε c₀ ℓ J a b k D Ri Gi V P)
    (hb : OuterSlowBounds ε Γ c₀ C R₀ J a b m D V P) (hk : 1 ≤ k) (hm : 2 ≤ m) (hD : IsOpen D)
    (hR₀ : 0 < R₀) (hΓ : 0 < Γ) (hε : 0 < ε) (ha : a = ε ^ 2 * R₀)
    (hκ : roundSlowPacketTime ε c₀ κ ∈ Ioo a b) (hκ' : roundSlowPacketTime ε c₀ κ ≤ 3 / 2) (hn : n ∈ D)
    (h₁ : C * ε ^ 2 * (1 + Real.log R₀ + Real.log (roundSlowPacketTime ε c₀ κ / a)) ≤ 2 * η)
    (h₂ : 9 * (C * ε ^ 2 * (ε ^ (-1 / 128 : ℝ)) ^ 2) ≤ min 1 ε * η)
    (h₃ : 3 * (C * ε ^ (2 + (1 / 256 : ℝ) / 2)) ≤ 2 * η) :
    ∃ g₂ : ℝ, -(9 * Γ / 8) / R₀ ≤ g₂ ∧ g₂ ≤ -(Γ / 12) * ε ^ 2 ∧
      outerPhaseSecond (outerSlowGraph ε c₀ P) (0, κ, (n : Space)) (0, 1, 0) (0, 1, 0) = g₂ ∧
      OuterPhaseLeading J ε η (1 / 2) g₂ ∅ w (outerSlowGraph ε c₀ P) κ n := by
  set s := roundSlowPacketTime ε c₀ κ with hs
  set G := outerSlowGraph ε c₀ P with hG
  have hsI := Ioo_subset_Icc_self hκ
  have hη : 0 ≤ η := by
    have := (abs_nonneg _).trans (hb.velocity_sub_one_le s hsI n hn)
    linarith only [this, h₁]
  have hc : Continuous (roundSlowPacketTime ε c₀) := by
    unfold roundSlowPacketTime
    fun_prop
  have hσ : ContDiff ℝ ∞ (fun q : Profile ↦ (roundSlowPacketTime ε c₀ q.2.1, q.2.2)) :=
    (contDiff_const.sub contDiff_snd.fst).prodMk contDiff_snd.snd
  -- Regularity near the point.
  have hreg {z : UnitSphere} (hz : z ∈ D) {t κ' : ℝ} (hκ' : roundSlowPacketTime ε c₀ κ' ∈ Ioo a b) :
      ContDiffAt ℝ 2 G (t, κ', (z : Space)) := by
    have hslab : Icc a b ×ˢ outerSlowCone D ∈ 𝓝 (roundSlowPacketTime ε c₀ κ', (z : Space)) :=
      mem_of_superset ((isOpen_Ioo.prod (isOpen_outerSlowCone hD)).mem_nhds
        ⟨hκ', coe_mem_outerSlowCone hz⟩) (prod_mono Ioo_subset_Icc_self le_rfl)
    have hP : ContDiffAt ℝ 2 P (roundSlowPacketTime ε c₀ κ', (z : Space)) :=
      (h.potential_smooth.contDiffAt hslab).of_le (by exact_mod_cast Nat.succ_le_succ hk)
    exact hP.comp (t, κ', (z : Space)) (hσ.contDiffAt.of_le (by simp))
  have hGp : ContDiffAt ℝ 2 G (0, κ, (n : Space)) := hreg hn hκ
  have hzero {z : UnitSphere} (hz : z ∈ D) {t κ' : ℝ}
      (hκ' : roundSlowPacketTime ε c₀ κ' ∈ Ioo a b) : fderiv ℝ G (t, κ', (z : Space)) (1, 0, 0) = 0 := by
    have hl : HasDerivAt (fun x : ℝ ↦ ((x, κ', (z : Space)) : Profile)) (1, 0, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t _)
    have h₄ := ((hreg hz hκ' (t := t)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hl
    exact h₄.unique (hasDerivAt_const t (P (roundSlowPacketTime ε c₀ κ', (z : Space))))
  have hvel {z : UnitSphere} (hz : z ∈ D) {t κ' : ℝ}
      (hκ' : roundSlowPacketTime ε c₀ κ' ∈ Ioo a b) : fderiv ℝ G (t, κ', (z : Space)) (0, 1, 0) =
        V (roundSlowPacketTime ε c₀ κ', (z : Space)) / 2 := by
    have h₄ : 2 * fderiv ℝ G (t, κ', (z : Space)) (0, 1, 0) =
      V (roundSlowPacketTime ε c₀ κ', (z : Space)) := (h.modelGraphRhs_eq_zero hk hD hκ' hz t).1
    linarith only [h₄]
  have hDn : ∀ᶠ z in 𝓝 n, z ∈ D := hD.mem_nhds hn
  obtain ⟨q, hq, -⟩ := h.equation s hsI n hn
  have hκn : ∀ᶠ κ' in 𝓝 κ, roundSlowPacketTime ε c₀ κ' ∈ Ioo a b :=
    hc.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hκ)
  -- The second derivative in `κ`.
  have hrr : outerPhaseSecond G (0, κ, (n : Space)) (0, 1, 0) (0, 1, 0) = -q / 2 := by
    have hl : HasDerivAt (fun x : ℝ ↦ ((0, x, (n : Space)) : Profile)) (0, 1, 0) κ :=
      (hasDerivAt_const κ (0 : ℝ)).prodMk ((hasDerivAt_id κ).prodMk (hasDerivAt_const κ _))
    have hd : DifferentiableAt ℝ (fun p ↦ fderiv ℝ G p (0, 1, 0)) (0, κ, (n : Space)) :=
      ((hGp.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
        (differentiableAt_const _)
    have h₄ := hd.hasFDerivAt.comp_hasDerivAt κ hl
    rw [fderiv_outerPhase_first hGp] at h₄
    have h₅ : HasDerivAt (fun t ↦ V (t, (n : Space))) q (roundSlowPacketTime ε c₀ κ) :=
      hq.hasDerivAt (Icc_mem_nhds hκ.1 hκ.2)
    have h₆ : HasDerivAt (roundSlowPacketTime ε c₀) (-1) κ :=
      (hasDerivAt_id κ).const_sub (1 + ε ^ 2 * c₀)
    have h₇ := (h₅.comp κ h₆).div_const 2
    refine (h₄.unique (h₇.congr_of_eventuallyEq (hκn.mono fun κ' hκ' ↦ hvel hn hκ'))).trans ?_
    ring
  -- The derivatives in `a` of functions which do not depend on `a`.
  have hline (e : Profile) (c : ℝ) (hc : ∀ t : ℝ, fderiv ℝ G (t, κ, (n : Space)) e = c) :
      outerPhaseSecond G (0, κ, (n : Space)) (1, 0, 0) e = 0 := by
    have hl : HasDerivAt (fun x : ℝ ↦ ((x, κ, (n : Space)) : Profile)) (1, 0, 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) _)
    have hd : DifferentiableAt ℝ (fun p ↦ fderiv ℝ G p e) (0, κ, (n : Space)) :=
      ((hGp.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
        (differentiableAt_const _)
    have h₄ := hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
    rw [fderiv_outerPhase_first hGp] at h₄
    exact h₄.unique ((hasDerivAt_const (0 : ℝ) c).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ hc t))
  obtain ⟨q₁, q₂⟩ := hb.rate s hsI n hn q hq
  have ha₀ : 0 < a := ha ▸ mul_pos (sq_pos_of_pos hε) hR₀
  have hs₀ : 0 < s := ha₀.trans hκ.1
  have hB : 0 ≤ C * ε ^ 2 * (ε ^ (-1 / 128 : ℝ)) ^ 2 := by
    have := (abs_nonneg _).trans (hb.potential_word_le [(0, 1)] (by simp) (by simp; omega) s hsI n hn)
    exact this
  have hBε : 9 * (C * ε ^ 2 * (ε ^ (-1 / 128 : ℝ)) ^ 2) ≤ ε * η :=
    h₂.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hη)
  have hB₁ : 9 * (C * ε ^ 2 * (ε ^ (-1 / 128 : ℝ)) ^ 2) ≤ η :=
    h₂.trans ((mul_le_mul_of_nonneg_right (min_le_left _ _) hη).trans_eq (one_mul η))
  refine ⟨-q / 2, ?_, ?_, hrr, outerPhaseLeading_of_words hGp ?_ ?_ (fun i ↦ ?_) ?_ ?_ ?_ (fun i ↦ ?_)
    (fun i ↦ ?_) (fun i j ↦ ?_)⟩
  · have h₄ := div_le_div_of_nonneg_left (show 0 ≤ 9 * Γ / 4 * ε ^ 2 by positivity) ha₀ hκ.1.le
    have h₅ : 9 * Γ / 4 * ε ^ 2 / a = 9 * Γ / 4 / R₀ := by
      rw [ha]
      field_simp
    have h₆ : -(9 * Γ / 8) / R₀ = -(9 * Γ / 4 / R₀) / 2 := by ring
    linarith only [q₂, h₄, h₅, h₆]
  · have h₄ := div_le_div_of_nonneg_left (show 0 ≤ Γ / 4 * ε ^ 2 by positivity) hs₀
      hκ'
    linarith only [q₁, h₄]
  · rw [hvel hn hκ, ← sub_div, abs_div, abs_two, div_le_iff₀ two_pos, mul_comm]
    exact (hb.velocity_sub_one_le s hsI n hn).trans h₁
  · rw [hzero hn hκ, abs_zero]
    positivity
  · refine (hb.potential_word_le [(i, i + 1)] (by simp) (by simp; omega) s hsI n hn).trans ?_
    linarith only [hBε, hB]
  · rw [hline (1, 0, 0) 0 fun t ↦ hzero hn hκ, abs_zero]
    exact hη
  · rw [hline (0, 1, 0) _ fun t ↦ hvel hn hκ, abs_zero]
    exact hη
  · rw [hrr, sub_self, abs_zero]
    exact hη
  · rw [word_eventually_zero (hDn.mono fun z hz ↦ hzero hz hκ), abs_zero]
    positivity
  · have h₄ : (fun z : UnitSphere ↦ fderiv ℝ G (0, κ, (z : Space)) (0, 1, 0)) =ᶠ[𝓝 n]
        fun z ↦ 1 / 2 * V (s, (z : Space)) := hDn.mono fun z hz ↦ (hvel hz hκ).trans (by ring)
    rw [(scaledSphereWord_congr_nhds h₄ J [(i, i + 1)]).eq_of_nhds, scaledSphereWord_const_mul]
    have h₅ := hb.velocity_word_le [(i, i + 1)] (by simp) (by simp; omega) s hsI n hn
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith only [h₅, h₃]
  · refine (hb.potential_word_le [(j, j + 1), (i, i + 1)] (by simp) (by simpa using hm) s hsI n
      hn).trans ?_
    linarith only [hB₁]

/-- (2.7) in the slow region, for a profile `F` which is near the point the sum of the slow
potential and of a difference `E`, whose first two derivatives are at most `η'`. The hypotheses on
the slow solution are those of `exists_outerPhaseLeading_of_slow`, and `c ≥ 2`, `9 Γ / (8 R₀) ≤ c`
and `0 ≤ η + η' ≤ 1 / (2 c Λ^(7/2))`. The profile has the description `OuterPhaseNear` without
waves. If moreover `η' ≤ (Γ / 24) ε²`, then `R_κ ≤ -(Γ / 12) ε²`, which is the sign in (2.10) on the
part of `𝒪` covered by the slow disks. -/
theorem outerPhaseNear_of_slow (h : OuterSlowSolution ε c₀ ℓ J a b k D Ri Gi V P)
    (hb : OuterSlowBounds ε Γ c₀ C R₀ J a b m D V P) (hk : 1 ≤ k) (hm : 2 ≤ m) (hD : IsOpen D)
    (hR₀ : 0 < R₀) (hΓ : 0 < Γ) (hε : 0 < ε) (ha : a = ε ^ 2 * R₀)
    (hκ : roundSlowPacketTime ε c₀ κ ∈ Ioo a b) (hκ' : roundSlowPacketTime ε c₀ κ ≤ 3 / 2) (hn : n ∈ D)
    (h₁ : C * ε ^ 2 * (1 + Real.log R₀ + Real.log (roundSlowPacketTime ε c₀ κ / a)) ≤ 2 * η)
    (h₂ : 9 * (C * ε ^ 2 * (ε ^ (-1 / 128 : ℝ)) ^ 2) ≤ min 1 ε * η)
    (h₃ : 3 * (C * ε ^ (2 + (1 / 256 : ℝ) / 2)) ≤ 2 * η)
    {F E : Profile → ℝ} {w' : ι → OuterPhaseWave} {η' c Λ M : ℝ}
    (hE : OuterPhaseLeading J ε η' 0 0 ∅ w' E κ n)
    (hF : F =ᶠ[𝓝 (0, κ, (n : Space))] fun q ↦ outerSlowGraph ε c₀ P q + E q)
    (hc : 2 ≤ c) (hcΓ : 9 * Γ / (8 * R₀) ≤ c) (hM : 0 ≤ M) (hη : 0 ≤ η + η')
    (hηΛ : η + η' ≤ 1 / (2 * c * Λ ^ (7 / 2 : ℝ))) :
    OuterPhaseNear ι J ε c Λ M F κ n ∧ (η' ≤ Γ / 24 * ε ^ 2 →
      fderiv ℝ (phaseGraphRadial F) (0, κ, (n : Space)) (0, 1, 0) ≤ -(Γ / 12 * ε ^ 2)) := by
  let w₀ : ι → OuterPhaseWave := w'
  obtain ⟨g₂, g₁l, g₂u, g₂e, hl⟩ := exists_outerPhaseLeading_of_slow (w := w₀) h hb hk hm hD hR₀ hΓ hε
    ha hκ hκ' hn h₁ h₂ h₃
  have hc₀ : 0 < c := two_pos.trans_le hc
  have hsum := (hl.add hE).congr hF
  have hΓε : 0 < Γ * ε ^ 2 := by positivity
  constructor
  · refine ⟨∅, w₀, 1 / 2 + 0, g₂ + 0, η + η', hsum, ⟨by simpa using hM, by simp, by simp, by simp,
      by simp, by simp⟩, ?_, ?_, ?_, hη, hηΛ⟩
    · rw [add_zero]
      exact one_div_le_one_div_of_le two_pos hc
    · linarith only [hc]
    · rw [add_zero, abs_le]
      have h₄ : -(9 * Γ / 8) / R₀ = -(9 * Γ / (8 * R₀)) := by field_simp
      exact ⟨by linarith only [g₁l, h₄, hcΓ], by linarith only [g₂u, hΓε, hc]⟩
  · intro hη'
    have hreg := hsum.regular
    have h₄ := hE.second 0 1 0 1 0 (inner_zero_right _)
    simp only [smul_zero, abs_one, abs_zero, norm_zero, add_zero, zero_add, mul_one, 
      Finset.sum_empty, sub_zero] at h₄
    have h₅ := outerPhaseSecond_add hl.regular hE.regular (0, 1, 0) (0, 1, 0)
    have h₆ : outerPhaseSecond F (0, κ, (n : Space)) (0, 1, 0) (0, 1, 0) =
        g₂ + outerPhaseSecond E (0, κ, (n : Space)) (0, 1, 0) (0, 1, 0) := by
      rw [← g₂e, ← h₅, outerPhaseSecond, outerPhaseSecond, hF.fderiv.fderiv_eq]
    rw [fderiv_outerPhase_radial hreg, h₆]
    linarith only [(abs_le.mp h₄).2, g₂u, hη']

end NLW
