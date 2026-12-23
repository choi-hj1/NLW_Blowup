module

public import NLW.Acoustic.VanishCloseHighFaceIdentity

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The compact set of chart parameters

Section 8.7, for (8.13) on the face `k = ∞`: the parameters of the symbols lie in a compact set on
which the symbols are smooth, for bounded coefficients and a uniformly elliptic metric. Below the
cutoff frequency the symbols do not depend on the cutoff.

* `highParameters`: the compact set, and `highParameters_subset`: its points are regular.
* `highChartAt_mem`: chart points of covectors which are not small belong to it.
* `HighChart.flat`, `highChartRoot_flat`, `highChartSlow_flat`: removal of the cutoff.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "RayR" => ResolvedRayPhase Space
local notation "J" => japaneseBracket

/-- Chart points with coefficients bounded by `M`, metric at least `κ`, position in the ball of radius
`R`, compactified ratios and rate in `[0, 1]`, and covector variables which are not small. -/
@[expose] def highParameters (R M κ : ℝ) : Set HighChart :=
  {g | g.1 ∈ closedBall (0 : HighCoeff) M ∧ (∀ x : Space, κ * ‖x‖ ^ 2 ≤ HighChart.quad g.1.1 x) ∧
    g.2.1 ∈ torusPhaseSet ×ˢ (closedBall (0 : Space) R ×ˢ (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ
      Icc (0 : ℝ) 1))) ∧ ‖g.2.2.1‖ ^ 2 + g.2.2.2 ^ 2 = 1 ∧ 1 / 2 ≤ ‖g.2.2.1‖ ∧ 1 / 9 ≤ g.cutoffDen}

private theorem continuous_quad_left (x : Space) :
    Continuous fun g : HighChart ↦ HighChart.quad g.1.1 x := by
  unfold HighChart.quad
  fun_prop

theorem isCompact_highParameters (R M κ : ℝ) : IsCompact (highParameters R M κ) := by
  have hI : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  have hT : IsCompact (torusPhaseSet ×ˢ (closedBall (0 : Space) R ×ˢ (Icc (0 : ℝ) 1 ×ˢ
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)))) :=
    isCompact_torusPhaseSet.prod ((isCompact_closedBall (0 : Space) R).prod (hI.prod (hI.prod hI)))
  have hX : IsCompact (closedBall (0 : Space) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    (isCompact_closedBall (0 : Space) 1).prod isCompact_Icc
  have hbox := (isCompact_closedBall (0 : HighCoeff) M).prod (hT.prod hX)
  have c₁ : IsClosed {g : HighChart | g.1 ∈ closedBall (0 : HighCoeff) M} :=
    isClosed_closedBall.preimage (continuous_fst (X := HighCoeff))
  have c₂ : IsClosed {g : HighChart | ∀ x : Space, κ * ‖x‖ ^ 2 ≤ HighChart.quad g.1.1 x} := by
    have he : {g : HighChart | ∀ x : Space, κ * ‖x‖ ^ 2 ≤ HighChart.quad g.1.1 x} =
        ⋂ x : Space, {g : HighChart | κ * ‖x‖ ^ 2 ≤ HighChart.quad g.1.1 x} := by
      ext g
      simp only [mem_ofPred_eq, mem_iInter]
    rw [he]
    exact isClosed_iInter fun x ↦ isClosed_le continuous_const (continuous_quad_left x)
  have hx : Continuous fun g : HighChart ↦ g.2.2.1 := continuous_snd.snd.fst
  have c₃ : IsClosed {g : HighChart | g.2.1 ∈ torusPhaseSet ×ˢ (closedBall (0 : Space) R ×ˢ
      (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)))} :=
    hT.isClosed.preimage (continuous_fst.comp (continuous_snd (X := HighCoeff)))
  have c₄ : IsClosed {g : HighChart | ‖g.2.2.1‖ ^ 2 + g.2.2.2 ^ 2 = 1} :=
    isClosed_eq ((hx.norm.pow 2).add (continuous_snd.snd.snd.pow 2)) continuous_const
  have c₅ : IsClosed {g : HighChart | 1 / 2 ≤ ‖g.2.2.1‖} := isClosed_le continuous_const hx.norm
  have c₆ : IsClosed {g : HighChart | 1 / 9 ≤ g.cutoffDen} := by
    refine isClosed_le continuous_const ?_
    unfold HighChart.cutoffDen
    fun_prop
  refine hbox.of_isClosed_subset (c₁.inter (c₂.inter (c₃.inter (c₄.inter (c₅.inter c₆)))))
    fun g hg ↦ ⟨hg.1, hg.2.2.1, ?_, ?_⟩
  · refine mem_closedBall_zero_iff.mpr ((sq_le_one_iff₀ (norm_nonneg _)).mp ?_)
    linarith only [hg.2.2.2.1, sq_nonneg g.2.2.2]
  · refine abs_le.mp ((sq_le_one_iff_abs_le_one _).mp ?_)
    linarith only [hg.2.2.2.1, sq_nonneg ‖g.2.2.1‖]

/-- The compact set consists of regular points. -/
theorem highParameters_subset {R M κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c) :
    highParameters R M κ ⊆ highChartRegular c := by
  intro g hg
  have hx : 0 < ‖g.2.2.1‖ := one_half_pos.trans_le hg.2.2.2.2.1
  have hl : 0 < g.lengthSq := add_pos_of_nonneg_of_pos (sq_nonneg _)
    ((by positivity : 0 < κ * ‖g.2.2.1‖ ^ 2).trans_le (hg.2.1 _))
  have hs := hg.2.2.1.2.2.1
  refine ⟨norm_pos_iff.mp hx, hl, ?_, (by norm_num : (0 : ℝ) < 1 / 9).trans_le hg.2.2.2.2.2⟩
  have hr : 0 < c * g.length := mul_pos hc (Real.sqrt_pos.mpr hl)
  rcases hs.1.eq_or_lt with h | h
  · rw [← h]
    norm_num
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hs.2) (mul_pos h hr)

/-- Chart points of covectors with `1 ≤ |ξ|`, at the reference frequency `⟨ξ⟩`. -/
theorem highChartAt_mem {b : Fin 3 → Fin 3 → FT → ℝ} {B : FT → Space} {θ : TorusPhase}
    {h N ν t R M κ : ℝ} (hh : 0 < h) (hN : 1 ≤ N) (hν : ν ∈ Icc (0 : ℝ) 1) (hθ : θ ∈ torusPhaseSet)
    {y ξ : Space} (hy : y ∈ closedBall (0 : Space) R) (hξ : 1 ≤ ‖ξ‖)
    (hM : ‖highCoeffAt b B (t, y)‖ ≤ M)
    (hκ : ∀ x : Space, κ * ‖x‖ ^ 2 ≤ HighChart.quad (fun i j ↦ b i j (t, y)) x) :
    highChartAt b B θ h N ν (J ξ) t (y, (J ξ)⁻¹ • ξ) ∈ highParameters R M κ := by
  have hJ := one_le_japaneseBracket ξ
  have hJ₀ := japaneseBracket_pos ξ
  have h₁ := highDilated_sq_add ξ
  have hd : 0 < 1 + h * J ξ := by positivity
  have hd' : 0 < J ξ + N := by positivity
  have h₂ : (J ξ)⁻¹ ^ 2 ≤ 1 / 2 := by
    have hs : J ξ ^ 2 = 1 + ‖ξ‖ ^ 2 := by
      rw [japaneseBracket, Real.sq_sqrt (by positivity)]
    rw [inv_pow, inv_le_comm₀ (by positivity) (by norm_num), hs]
    have h := pow_le_pow_left₀ zero_le_one hξ 2
    linarith only [h]
  refine ⟨mem_closedBall_zero_iff.mpr hM, hκ, ⟨hθ, hy, ⟨by change 0 ≤ h * J ξ / _; positivity,
    (div_le_one hd).mpr (le_add_of_nonneg_left zero_le_one)⟩, ⟨by change 0 ≤ J ξ / _; positivity,
      (div_le_one hd').mpr (le_add_of_nonneg_right (zero_le_one.trans hN))⟩, hν⟩, h₁, ?_, ?_⟩
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    change (1 / 2 : ℝ) ^ 2 ≤ ‖(J ξ)⁻¹ • ξ‖ ^ 2
    linarith only [h₁, h₂]
  · change 1 / 9 ≤ (1 - J ξ / (J ξ + N)) ^ 2 + (J ξ / (J ξ + N)) ^ 2 * ‖(J ξ)⁻¹ • ξ‖ ^ 2
    have h₃ : 1 / 2 ≤ ‖(J ξ)⁻¹ • ξ‖ ^ 2 := by linarith only [h₁, h₂]
    have h₄ := mul_le_mul_of_nonneg_left h₃ (sq_nonneg (J ξ / (J ξ + N)))
    have h₅ := sq_nonneg (1 - J ξ / (J ξ + N) - 1 / 3)
    have h₆ := sq_nonneg (1 - 3 / 2 * (J ξ / (J ξ + N)))
    nlinarith only [h₄, h₆]

namespace HighChart

/-- The chart point without the cutoff in the frequency. -/
@[expose] def flat (g : HighChart) : HighChart :=
  (g.1, (g.2.1.1, g.2.1.2.1, g.2.1.2.2.1, 0, g.2.1.2.2.2.2), g.2.2)

private theorem cutoff_of_lt {g : HighChart}
    (hg : 1 < 4 * ((1 - g.2.1.2.2.2.1) ^ 2 / g.cutoffDen) - 1) :
    g.cutoff = 1 ∧ ∀ v, g.cutoffDeriv v = 0 := by
  refine ⟨Real.smoothTransition.one_of_one_le hg.le, fun v ↦ ?_⟩
  have h : deriv Real.smoothTransition (4 * ((1 - g.2.1.2.2.2.1) ^ 2 / g.cutoffDen) - 1) = 0 := by
    have he : Real.smoothTransition =ᶠ[𝓝 (4 * ((1 - g.2.1.2.2.2.1) ^ 2 / g.cutoffDen) - 1)]
        fun _ ↦ 1 := (lt_mem_nhds hg).mono fun x hx ↦ Real.smoothTransition.one_of_one_le hx.le
    rw [he.deriv_eq, deriv_const]
  rw [cutoffDeriv, h, zero_mul]

private theorem cutoff_flat (g : HighChart) : g.flat.cutoff = 1 ∧ ∀ v, g.flat.cutoffDeriv v = 0 := by
  refine cutoff_of_lt ?_
  change 1 < 4 * ((1 - (0 : ℝ)) ^ 2 / ((1 - (0 : ℝ)) ^ 2 + (0 : ℝ) ^ 2 * ‖g.2.2.1‖ ^ 2)) - 1
  norm_num

/-- Below the cutoff frequency the cutoff is one near the point. -/
theorem lt_of_frequency {b : Fin 3 → Fin 3 → FT → ℝ} {B : FT → Space} {θ : TorusPhase}
    {h N ν r t : ℝ} (hN : 0 < N) (hr : 0 < r) {w : Space × Space} (hw : ‖r • w.2‖ < N) :
    1 < 4 * ((1 - (highChartAt b B θ h N ν r t w).2.1.2.2.2.1) ^ 2 /
      (highChartAt b B θ h N ν r t w).cutoffDen) - 1 := by
  have hs : 0 < r + N := add_pos hr hN
  have h₁ : 1 - r / (r + N) = N / (r + N) := by
    field_simp
    ring
  change 1 < 4 * ((1 - r / (r + N)) ^ 2 / ((1 - r / (r + N)) ^ 2 +
    (r / (r + N)) ^ 2 * ‖w.2‖ ^ 2)) - 1
  have he : (N / (r + N)) ^ 2 / ((N / (r + N)) ^ 2 + (r / (r + N)) ^ 2 * ‖w.2‖ ^ 2) =
      N ^ 2 / (N ^ 2 + ‖r • w.2‖ ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    field_simp
  rw [h₁, he]
  have hq := pow_lt_pow_left₀ hw (norm_nonneg _) two_ne_zero
  have h₂ : 1 / 2 < N ^ 2 / (N ^ 2 + ‖r • w.2‖ ^ 2) := by
    rw [div_lt_div_iff₀ two_pos (by positivity)]
    linarith only [hq]
  linarith only [h₂]

end HighChart

variable {c : ℝ} {f : RayR → ℝ} {g : HighChart}

/-- The bracket with the root does not see the cutoff where it is one. -/
theorem highChartRoot_flat (hg : 1 < 4 * ((1 - g.2.1.2.2.2.1) ^ 2 / g.cutoffDen) - 1) :
    highChartRoot c f g = highChartRoot c f g.flat := by
  obtain ⟨h₁, h₂⟩ := HighChart.cutoff_of_lt hg
  obtain ⟨h₃, h₄⟩ := HighChart.cutoff_flat g
  unfold highChartRoot
  rw [h₁, h₂, h₃, h₄]
  rfl

/-- The slow symbol does not see the cutoff where it is one. -/
theorem highChartSlow_flat {Ω : ℝ × ℝ} {δ d : ℝ}
    (hg : 1 < 4 * ((1 - g.2.1.2.2.2.1) ^ 2 / g.cutoffDen) - 1) :
    highChartSlow c Ω δ d f g = highChartSlow c Ω δ d f g.flat := by
  obtain ⟨h₁, h₂⟩ := HighChart.cutoff_of_lt hg
  obtain ⟨h₃, h₄⟩ := HighChart.cutoff_flat g
  unfold highChartSlow
  rw [h₁, h₂, h₃, h₄]
  rfl

end NLW
