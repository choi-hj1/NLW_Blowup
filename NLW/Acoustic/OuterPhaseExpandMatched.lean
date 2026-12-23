module

public import NLW.Acoustic.OuterFlatCauchyRead
public import NLW.Acoustic.OuterChartDataLocal
import NLW.Acoustic.OuterChartBootClose
import NLW.Acoustic.OuterChartBootHighBudget
import NLW.Acoustic.OuterChartDataEquation
import NLW.Acoustic.OuterPhaseExpandSlowInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The difference to the outgoing potential along the graphs

Section 4.4, (4.23) and the proof of Theorem 2. A solution with the control (4.23) and with small
data at `s₀ = ε² R₀` has a potential difference whose slow derivatives, and a velocity difference
and a scaled gradient whose first derivatives, are at most the size of the data plus a constant
times `ε R₀^(-3/8)` (`OuterPhaseExpandMatched.bounds`). The constants do not depend on `R₀` and `ε`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

/-- What is used of a matched outgoing solution `G` on one chart: it and the outgoing potential
`Gout` are smooth near the graphs over the open set `Ω`, which contains the shrinking disks for `ε²
R₀ ≤ t ≤ 3/2`; `w` and `p` are smooth functions, periodic in the angles, which over `Ω` are the
velocity difference and the scaled gradient of the potential difference, with the control (4.23) of
order `j` at these times; the profile `O` of the graphs is smooth; and the slow derivatives of the
orders one and two of the potential difference at `ε² R₀` are at most `X₀`. The frame has `𝒦 = ρ
∂_Θ`. The spatial derivatives through order two of the function `Q` of the height `1 - s + ε² Q` and
of the speed `d_B` are at most `D`, and `d_B ≥ 1/2`. -/
structure OuterPhaseExpandMatched (O : OuterProfile) (F : OuterFrame) (ε ρ C R₀ r Q D X₀ : ℝ) (o : ℝ × ℝ)
    (j J : ℕ) (G Gout w : OuterChartPoint → ℝ) (p : Fin 2 → OuterChartPoint → ℝ)
    (Ω : Set OuterChartPoint) : Prop where
  profile : O.Smooth
  frame : ∀ v, F.fast v = if v = 0 then (ρ, 0) else (0, ρ)
  isOpen : IsOpen Ω
  mem : ∀ t ∈ Icc (ε ^ 2 * R₀) (3 / 2), ∀ Y : InwardTraceParameters, Y.1 ∈ slowDisk C ε R₀ r o t →
    ((t, Y) : OuterChartPoint) ∈ Ω
  smooth_exact : ∀ z ∈ Ω, ContDiffAt ℝ ∞ G (O.graphPoint ε z)
  smooth_out : ∀ z ∈ Ω, ContDiffAt ℝ ∞ Gout (O.graphPoint ε z)
  smooth_w : ContDiff ℝ ∞ w
  periodic_w : OuterChartPeriodic w
  smooth_p : ∀ v, ContDiff ℝ ∞ (p v)
  periodic_p : ∀ v, OuterChartPeriodic (p v)
  velocity : ∀ z ∈ Ω, w z = O.graphDifference ε (OuterProfile.radialVelocity G)
    (OuterProfile.radialVelocity Gout) z
  gradient : ∀ z ∈ Ω, ∀ v, p v z = outerDir (F.Y ε v) (O.graphDifference ε G Gout) z / ε
  control : ∀ t ∈ Icc (ε ^ 2 * R₀) (3 / 2),
    (O.jetSystem F ε J w p).IsOutControl Q ε C R₀ r o j t
  initial : ∀ Y : InwardTraceParameters, Y.1 ∈ slowDisk C ε R₀ r o (ε ^ 2 * R₀) →
    ∀ v : List (Fin 2), 1 ≤ v.length → v.length ≤ 2 → |outerChartWord (outerChartLetter ε)
      ((v.map Sum.inr).map some) (O.graphDifference ε G Gout) (ε ^ 2 * R₀, Y)| ≤ X₀
  height : ∀ t ∈ Icc (ε ^ 2 * R₀) (3 / 2), ∀ Y : InwardTraceParameters, Y.1 ∈ slowDisk C ε R₀ r o t →
    1 / 2 ≤ O.d ε (t, Y) ∧ ∀ v : List BootLetter, v.length ≤ 2 →
      |outerChartWord (outerChartLetter ε) (v.map some) O.Q (t, Y)| ≤ D ∧
        |outerChartWord (outerChartLetter ε) (v.map some) (O.d ε) (t, Y)| ≤ D

namespace OuterPhaseExpandMatched

variable {O : OuterProfile} {F : OuterFrame} {ε ρ C R₀ r Q D X₀ : ℝ} {o : ℝ × ℝ} {j J : ℕ}
  {G Gout w : OuterChartPoint → ℝ} {p : Fin 2 → OuterChartPoint → ℝ} {Ω : Set OuterChartPoint}

theorem contDiffAt_difference (h : OuterPhaseExpandMatched O F ε ρ C R₀ r Q D X₀ o j J G Gout w p Ω)
    {z : OuterChartPoint} (hz : z ∈ Ω) : ContDiffAt ℝ ∞ (O.graphDifference ε G Gout) z :=
  ((h.smooth_exact z hz).comp z (OuterProfile.contDiff_graphPoint h.profile.Q).contDiffAt).sub
    ((h.smooth_out z hz).comp z (OuterProfile.contDiff_graphPoint h.profile.Q).contDiffAt)

/-- `∂ₛ (G - G^out) = -(d_B / 2) w₁` on the graphs. -/
theorem time_difference (h : OuterPhaseExpandMatched O F ε ρ C R₀ r Q D X₀ o j J G Gout w p Ω)
    {z : OuterChartPoint} (hz : z ∈ Ω) :
    outerChartTime (O.graphDifference ε G Gout) z = -(O.d ε z * w z) / 2 := by
  have h₁ : HasDerivAt (fun t ↦ O.graphPoint ε (t, z.2)) (-O.d ε z, 0) z.1 :=
    (OuterProfile.time_height h.profile.Q z).prodMk (hasDerivAt_const z.1 z.2)
  have hv : ((-O.d ε z, 0) : OuterChartPoint) = (-O.d ε z) • ((1 : ℝ), (0 : InwardTraceParameters)) := by
    simp
  have h₂ {g : OuterChartPoint → ℝ} (hg : ContDiffAt ℝ ∞ g (O.graphPoint ε z)) :
      HasDerivAt (fun t ↦ g (O.graphPoint ε (t, z.2)))
        (-O.d ε z * (OuterProfile.radialVelocity g (O.graphPoint ε z) / 2)) z.1 := by
    have h₃ := (hg.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z.1 h₁
    rw [hv, map_smul, smul_eq_mul] at h₃
    refine h₃.congr_deriv ?_
    unfold OuterProfile.radialVelocity
    ring
  have h₃ := (h₂ (h.smooth_exact z hz)).sub (h₂ (h.smooth_out z hz))
  have hline : HasDerivAt (fun t : ℝ ↦ ((t, z.2) : OuterChartPoint)) (1, 0) z.1 :=
    (hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2)
  have h₄ : HasDerivAt (fun t ↦ O.graphDifference ε G Gout (t, z.2))
      (outerChartTime (O.graphDifference ε G Gout) z) z.1 := by
    have h₅ : HasFDerivAt (O.graphDifference ε G Gout) (fderiv ℝ (O.graphDifference ε G Gout) z)
        (z.1, z.2) := ((h.contDiffAt_difference hz).differentiableAt (by simp)).hasFDerivAt
    exact h₅.comp_hasDerivAt z.1 hline
  rw [h₄.unique h₃, h.velocity z hz]
  unfold OuterProfile.graphDifference
  ring

/-- The bounds along the graphs. For `j ≥ 6`, `R₀ ≥ 1`, `ε > 0` and nonnegative `C`, `Q`, `D`, `X₀`,
at the times `ε² R₀ ≤ t ≤ 3/2` over the shrinking disks: the velocity difference `w` and its
coordinate derivatives, the scaled gradient `p` and its coordinate derivatives, and the slow
derivatives of the orders one and two of the potential difference are at most `X₀ + (6 D + 2) ε ξ`,
where `ξ = 2 Q c_j R₀^(-3/8)` and `c_j` depends on `j` only; and `|∂ₛ w| ≤ Q R₀^(-3/8)`. -/
theorem bounds (h : OuterPhaseExpandMatched O F ε ρ C R₀ r Q D X₀ o j J G Gout w p Ω) (hj : 6 ≤ j)
    (hε : 0 < ε) (hR : 1 ≤ R₀) (hC : 0 ≤ C) (hQ : 0 ≤ Q) (hD : 0 ≤ D) (hX₀ : 0 ≤ X₀) {t : ℝ}
    (ht : t ∈ Icc (ε ^ 2 * R₀) (3 / 2)) {Y : InwardTraceParameters} (hY : Y.1 ∈ slowDisk C ε R₀ r o t) :
    let ξ := 2 * Q * ChartSystem.capConstant j * R₀ ^ (-(3 / 8) : ℝ)
    let X := X₀ + (6 * D + 2) * (ε * ξ)
    (∀ v : List BootLetter, v.length ≤ 1 →
      |outerChartWord (outerChartLetter ε) (v.map some) w (t, Y)| ≤ X ∧
        ∀ i, |outerChartWord (outerChartLetter ε) (v.map some) (p i) (t, Y)| ≤ X) ∧
    (∀ v : List (Fin 2), 1 ≤ v.length → v.length ≤ 2 → |outerChartWord (outerChartLetter ε)
      ((v.map Sum.inr).map some) (O.graphDifference ε G Gout) (t, Y)| ≤ X) ∧
    |outerChartTime w (t, Y)| ≤ Q * R₀ ^ (-(3 / 8) : ℝ) := by
  intro ξ X
  have hR₀ : 0 < R₀ := zero_lt_one.trans_le hR
  have hRp : 0 ≤ R₀ ^ (-(3 / 8) : ℝ) := Real.rpow_nonneg hR₀.le _
  have hc := ChartSystem.capConstant_nonneg j
  have hξ : 0 ≤ ξ := by positivity
  have hs₀ : 0 < ε ^ 2 * R₀ := by positivity
  -- The disks shrink.
  have hdisk {s : ℝ} (hs : s ∈ Icc (ε ^ 2 * R₀) t) : Y.1 ∈ slowDisk C ε R₀ r o s := by
    have h₁ := outgoingReach_mono hC hε hR₀ hs.1 hs.2
    have h₂ : bootRadius o Y.1 < r - outgoingReach C ε R₀ t := hY
    change bootRadius o Y.1 < r - outgoingReach C ε R₀ s
    linarith only [h₁, h₂]
  have hIcc {s : ℝ} (hs : s ∈ Icc (ε ^ 2 * R₀) t) : s ∈ Icc (ε ^ 2 * R₀) (3 / 2) :=
    ⟨hs.1, hs.2.trans ht.2⟩
  -- The allowance against one power of `ε`.
  have hcap {s : ℝ} (hs : s ∈ Icc (ε ^ 2 * R₀) (3 / 2)) :
      Q * (ε ^ 2 * outgoingBootstrapCap j ε R₀ s) ≤ ε * ξ ∧
        Q * (ε ^ 2 * √s * outgoingBootstrapCap j ε R₀ s) ≤ 2 * (ε * ξ) ∧
          0 ≤ outgoingBootstrapCap j ε R₀ s := by
    have hs' : 0 < s := hs₀.trans_le hs.1
    have hr : 0 < √s := Real.sqrt_pos.mpr hs'
    have hr₂ : √s ≤ 2 := by
      rw [Real.sqrt_le_left zero_le_two]
      linarith only [hs.2]
    have h₁ : ε * outgoingBootstrapCap j ε R₀ s / √s ≤
        ChartSystem.capConstant j * R₀ ^ (-(3 / 8) : ℝ) := outgoingBootstrapCap_scaled_time_le j hε hR hs.1
    have h₂ : ε * outgoingBootstrapCap j ε R₀ s ≤
        ChartSystem.capConstant j * R₀ ^ (-(3 / 8) : ℝ) * 2 := by
      refine ((div_le_iff₀ hr).mp h₁).trans ?_
      exact mul_le_mul_of_nonneg_left hr₂ (by positivity)
    have h₀ : 0 ≤ outgoingBootstrapCap j ε R₀ s := by
      unfold outgoingBootstrapCap outgoingBootstrapLog
      have h₃ : 0 ≤ Real.log (s / (ε ^ 2 * R₀)) :=
        Real.log_nonneg ((one_le_div hs₀).mpr hs.1)
      positivity
    have h₃ : Q * (ε ^ 2 * outgoingBootstrapCap j ε R₀ s) ≤ ε * ξ := by
      calc _ = ε * (Q * (ε * outgoingBootstrapCap j ε R₀ s)) := by ring
        _ ≤ ε * (Q * (ChartSystem.capConstant j * R₀ ^ (-(3 / 8) : ℝ) * 2)) := by gcongr
        _ = _ := by
          simp only [ξ]
          ring
    refine ⟨h₃, ?_, h₀⟩
    calc _ = √s * (Q * (ε ^ 2 * outgoingBootstrapCap j ε R₀ s)) := by ring
      _ ≤ 2 * (ε * ξ) := mul_le_mul hr₂ h₃ (by positivity) zero_le_two
  have hword {s : ℝ} (hs : s ∈ Icc (ε ^ 2 * R₀) t) {v : List BootLetter} (hv : v.length ≤ 2) :=
    IsOutControl_word h.smooth_w h.periodic_w h.smooth_p h.periodic_p (h.control s (hIcc hs)) (hdisk hs)
      (v := v) (by omega)
  have hεξ : 0 ≤ ε * ξ := by positivity
  have hDεξ : 0 ≤ D * (ε * ξ) := by positivity
  have htt : t ∈ Icc (ε ^ 2 * R₀) t := ⟨ht.1, le_rfl⟩
  refine ⟨fun v hv ↦ ?_, fun v hv₁ hv₂ ↦ ?_, ?_⟩
  · obtain ⟨h₁, h₂⟩ := hword htt (v := v) (by omega)
    obtain ⟨c₁, c₂, -⟩ := hcap ht
    constructor
    · exact (h₁.trans c₁).trans (by
        simp only [X]
        linarith only [hεξ, hDεξ, hX₀])
    · exact fun i ↦ ((h₂ i).trans c₂).trans (by
        simp only [X]
        linarith only [hεξ, hDεξ, hX₀])
  · -- Integration in `s` from the data.
    have hint := outerPhaseExpand_word_le (ε := ε) (n := 2) h.isOpen
      (fun z hz ↦ (h.contDiffAt_difference hz).contDiffWithinAt) h.profile.d h.smooth_w
      (fun z hz ↦ h.time_difference hz) ht.1 (fun s hs ↦ h.mem s (hIcc hs) Y (hdisk hs)) hD hεξ
      (fun s hs v hv ↦ ((h.height s (hIcc hs) Y (hdisk hs)).2 v hv).2)
      (fun s hs v hv ↦ (hword hs hv).1.trans (hcap (hIcc hs)).1) (v := v.map Sum.inr)
      (by rwa [List.length_map])
    have h₁ := h.initial Y (hdisk ⟨le_rfl, ht.1⟩) v hv₁ hv₂
    have h₂ : (2 : ℝ) ^ 2 * (D * (ε * ξ)) * (t - ε ^ 2 * R₀) ≤ 6 * (D * (ε * ξ)) := by
      have h₃ : t - ε ^ 2 * R₀ ≤ 3 / 2 := by linarith only [ht.2, hs₀]
      calc _ ≤ (2 : ℝ) ^ 2 * (D * (ε * ξ)) * (3 / 2) := mul_le_mul_of_nonneg_left h₃ (by positivity)
        _ = _ := by ring
    refine hint.trans ((add_le_add h₁ h₂).trans ?_)
    simp only [X]
    linarith only [hεξ]
  · have h₁ := ((h.control t ht).2 _ (cover_mem_slab hY)).2.2.2
    have h₂ : (O.jetSystem F ε J w p).w {none} t (outerChartCover Y) = ε ^ 2 * outerChartTime w (t, Y) := by
      change outerChartJet ε w {none} t (outerChartCover Y) = _
      rw [outerChartJet_none]
      congr 1
      exact outerChartField_cover (h.periodic_w.directional (1, 0)) t Y
    rw [h₂, inv_mul_cancel_left₀ (pow_ne_zero 2 hε.ne')] at h₁
    exact h₁

end OuterPhaseExpandMatched

end NLW
