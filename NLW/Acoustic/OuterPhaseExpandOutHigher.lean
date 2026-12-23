module

public import NLW.Acoustic.OuterPhaseExpandOutRegion
public import NLW.Acoustic.OuterChartDataPhysical
import NLW.Acoustic.OuterChartDataResidual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outgoing profile with its terms of higher order

Section 4.3, (4.15) and the proof of Theorem 2 (Section 6.4). The products of two waves and the two
sums of free waves in the outgoing potential (the term with `ε³`) have bounded derivatives in the
scaled variables, so that their first two physical derivatives are small. The descriptions on the
outgoing charts follow for the full outgoing potential `G^out` plus an error, if the mean of the
inward potential together with this error is small.
-/

public section

noncomputable section

open Filter Set
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space

/-- The chart point `(κ, y, Θ)` on the orbit of the clock through `θ`, in the chart with the center `c₀`. -/
@[expose] def outerPhaseExpandOutPoint (N Λ : ℕ) (J ε : ℝ) (c₀ : UnitSphere) (θ : Angles)
    (q : Profile) : OuterChartPoint :=
  let y := frameProjection c₀ (J • q.2.2)
  (q.2.1, (y, q.1 • (ε⁻¹ • angularTime N) + θ + ((Λ : ℝ) / (10 * N) / ε) • y))

/-- The terms of the orders three and four of the outgoing potential, divided by `ε³`, in the scaled
radius. -/
private def higher (N Λ : ℕ) (ε : ℝ) (I : OuterChartInput) (x : OutgoingJetPoint) : ℝ :=
  outgoingMixedPotential N Λ I.lam ε (1 + ε * x.1) x.2.1 x.2.2 + outerChartTrace (10 * N) Λ ε (I.c false) x +
    ε * outerChartTrace (10 * N) Λ ε (I.c true) x

/-- The linear part of the scaled chart point. -/
private def pointLinear (N Λ : ℕ) (J ε : ℝ) (c₀ : UnitSphere) : Profile →L[ℝ] OutgoingJetPoint :=
  let R : Profile →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ Space).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))
  let y : Profile →L[ℝ] ℝ × ℝ := (frameProjectionCLM c₀).comp
    (J • (ContinuousLinearMap.snd ℝ ℝ Space).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space)))
  (ε⁻¹ • R).prod (y.prod ((ContinuousLinearMap.fst ℝ ℝ (ℝ × Space)).smulRight (ε⁻¹ • angularTime N) +
    ((Λ : ℝ) / (10 * N) / ε) • y))

private theorem pointLinear_add (N Λ : ℕ) (J ε : ℝ) (c₀ : UnitSphere) (θ : Angles) (q : Profile) :
    pointLinear N Λ J ε c₀ q + (-ε⁻¹, (0, θ)) =
      outerChartUnscale ε (outerPhaseExpandOutPoint N Λ J ε c₀ θ q) := by
  refine Prod.ext ?_ (Prod.ext (add_zero _) ?_)
  · change ε⁻¹ * q.2.1 + -ε⁻¹ = (q.2.1 - 1) / ε
    ring
  · change q.1 • (ε⁻¹ • angularTime N) + ((Λ : ℝ) / (10 * N) / ε) • frameProjection c₀ (J • q.2.2) + θ = _
    exact add_right_comm _ _ _

private theorem pointLinear_le {N Λ : ℕ} {J ε : ℝ} (hN : 0 < N) (hJ : J ≠ 0) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (c₀ : UnitSphere) (t s : ℝ) (v : Space) : ‖pointLinear N Λ J ε c₀ (t, s, J⁻¹ • v)‖ ≤
      (1 + ‖angularTime N‖ + Λ) / ε * outerPhaseExpandSize t s v := by
  have hε₂ : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε₁
  set S := outerPhaseExpandSize t s v with hS
  have hS₀ : 0 ≤ S := outerPhaseExpandSize_nonneg t s v
  have hs : |s| ≤ S := by
    rw [hS, outerPhaseExpandSize]
    linarith only [abs_nonneg t, norm_nonneg v]
  have ht : |t| ≤ S := by
    rw [hS, outerPhaseExpandSize]
    linarith only [abs_nonneg s, norm_nonneg v]
  have hv : ‖v‖ ≤ S := by
    rw [hS, outerPhaseExpandSize]
    linarith only [abs_nonneg s, abs_nonneg t]
  set c := 1 + ‖angularTime N‖ + (Λ : ℝ) with hc
  have hΛ₀ : (0 : ℝ) ≤ Λ := Nat.cast_nonneg Λ
  have hΩ := norm_nonneg (angularTime N)
  have hc₁ : 1 ≤ c := by linarith only [hc, hΩ, hΛ₀]
  have hY : J • (J⁻¹ • v) = v := by rw [smul_smul, mul_inv_cancel₀ hJ, one_smul]
  have hy : ‖frameProjectionCLM c₀ v‖ ≤ ‖v‖ := ((frameProjectionCLM c₀).le_opNorm v).trans
    (mul_le_of_le_one_left (norm_nonneg v) (norm_frameProjectionCLM_le_one c₀))
  have hform : pointLinear N Λ J ε c₀ (t, s, J⁻¹ • v) = (ε⁻¹ * s, (frameProjectionCLM c₀ v,
      t • (ε⁻¹ • angularTime N) + ((Λ : ℝ) / (10 * N) / ε) • frameProjectionCLM c₀ v)) := by
    change (ε⁻¹ * s, (frameProjectionCLM c₀ (J • (J⁻¹ • v)), t • (ε⁻¹ • angularTime N) +
      ((Λ : ℝ) / (10 * N) / ε) • frameProjectionCLM c₀ (J • (J⁻¹ • v)))) = _
    rw [hY]
  rw [hform]
  refine max_le ?_ (max_le ?_ ?_)
  · change |ε⁻¹ * s| ≤ _
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hε.le), div_eq_mul_inv]
    exact mul_le_mul (le_mul_of_one_le_left (inv_nonneg.mpr hε.le) hc₁) hs (abs_nonneg _) (by positivity)
  · refine (hy.trans hv).trans (le_mul_of_one_le_left hS₀ ?_)
    rw [div_eq_mul_inv]
    exact one_le_mul_of_one_le_of_one_le hc₁ hε₂
  · have hN₁ : (1 : ℝ) ≤ 10 * N := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      linarith only [this]
    have hρ : 0 ≤ (Λ : ℝ) / (10 * N) / ε := by positivity
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hε.le), abs_of_nonneg hρ]
    calc _ ≤ S * (ε⁻¹ * ‖angularTime N‖) + (Λ : ℝ) / ε * S := by
          gcongr
          · exact div_le_self hΛ₀ hN₁
          · exact hy.trans hv
      _ = (‖angularTime N‖ + Λ) / ε * S := by ring
      _ ≤ c / ε * S := by
        gcongr
        linarith only [hc]

variable {P : Type*} {N Λ : ℕ} {ε : P → ℝ} {I : P → OuterChartInput}

/-- The first two derivatives of the terms of the orders three and four, for a family of outgoing data with
`OuterChartInputBounds`, `N ≥ 2457600`, `Λ ≥ 4`, `J ≥ 1` and `-1/2 ≤ κ < 1`: they are at most `ε² C` and `ε C`,
with a constant uniform in the family. -/
private theorem exists_higher_jet (h : OuterChartInputBounds ε I) (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) :
    ∃ C ≥ (0 : ℝ), ∀ (i : P) {J : ℝ}, 1 ≤ J → ∀ (c₀ : UnitSphere) (θ : Angles),
      ∀ κ ∈ Ico (-(1 / 2) : ℝ) 1, ∀ y : Space, OuterPhaseExpandJet J (ε i * (C * ε i)) (C * ε i)
        (fun q ↦ ε i ^ 3 * higher N Λ (ε i) (I i)
          (outerChartUnscale (ε i) (outerPhaseExpandOutPoint N Λ J (ε i) c₀ θ q))) (0, κ, y) := by
  have hN₀ : 0 < N := (by norm_num : 0 < 2457600).trans_le hN
  have hbound : OuterChartScaledBounded 2 ε fun i ↦ higher N Λ (ε i) (I i) :=
    ((h.mixed_bounded hN hΛ).add' (h.trace_bounded hN₀ false)).add'
      ((h.trace_bounded hN₀ true).const_mul' (c := ε) h.abs_le)
  obtain ⟨hsm, A, hA⟩ := hbound
  set c := 1 + ‖angularTime N‖ + (Λ : ℝ) with hc
  have hc₁ : 1 ≤ c := by
    linarith only [hc, norm_nonneg (angularTime N), (Nat.cast_nonneg Λ : (0 : ℝ) ≤ Λ)]
  have hc₀ : 0 ≤ c := zero_le_one.trans hc₁
  have hcc : c ≤ c ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_left hc₀ hc₁
  refine ⟨|A| * c ^ 2, by positivity, fun i J hJ c₀ θ κ hκ y ↦ ?_⟩
  obtain ⟨hε, hε₁⟩ := h.small i
  set e := ε i with he
  let x : OutgoingJetPoint := outerChartUnscale e (outerPhaseExpandOutPoint N Λ J e c₀ θ (0, κ, y))
  have hx : pointLinear N Λ J e c₀ (0, κ, y) + (-e⁻¹, (0, θ)) = x := pointLinear_add N Λ J e c₀ θ _
  have hmem : x ∈ outerChartJetDomain e := by
    change 1 + e * ((κ - 1) / e) ∈ Ioo (-1 : ℝ) 1
    rw [mul_div_cancel₀ _ hε.ne', add_sub_cancel]
    exact ⟨by linarith only [hκ.1], hκ.2⟩
  have htwo : OuterPhaseExpandTwo |A| (higher N Λ e (I i)) x :=
    .of_iterated (abs_nonneg A)
      (((hsm i).contDiffAt ((isOpen_outerChartJetDomain e).mem_nhds hmem)).of_le (by simp))
      ((hA 1 (by norm_num) i x hmem).trans (le_abs_self A)) ((hA 2 le_rfl i x hmem).trans (le_abs_self A))
  have hjet := (OuterPhaseExpandTwo.jet (J := J) (s := c / e) (pointLinear N Λ J e c₀) (-e⁻¹, (0, θ))
    (q := (0, κ, y)) (by positivity) (by rw [hx]; exact htwo)
    (pointLinear_le hN₀ (zero_lt_one.trans_le hJ).ne' hε hε₁ c₀)).const_mul (e ^ 3)
  have hfun : (fun q ↦ e ^ 3 * higher N Λ e (I i) (pointLinear N Λ J e c₀ q + (-e⁻¹, (0, θ)))) =
      fun q ↦ e ^ 3 * higher N Λ e (I i)
        (outerChartUnscale e (outerPhaseExpandOutPoint N Λ J e c₀ θ q)) :=
    funext fun q ↦ by rw [pointLinear_add]
  rw [hfun, abs_of_nonneg (pow_nonneg hε.le 3)] at hjet
  refine hjet.mono ?_ ?_
  · calc _ = e * (|A| * c * e) := by field_simp
      _ ≤ _ := by gcongr
  · refine le_of_eq ?_
    field_simp

/-- **The outgoing charts of Theorem 2 for the full outgoing potential.** For a family of outgoing
data with `OuterChartInputBounds`, `N ≥ 2457600` and `Λ ≥ 4` there is a bound for `ε`, uniform in
the family, such that for smaller `ε`, all `J ≥ 1`, all angles, `-1/2 ≤ κ < 1` and all points `n` of
the sphere the following holds. If the profile `F` agrees near `(0, κ, n)` with the outgoing
potential `G^out` in the chart with the center `c₀` plus a function `E`, and if the mean of the
inward potential plus `E` has a description without waves with an error at most `1 / (8 c Λ^(7/2))`,
then `F` satisfies `OuterPhaseNear` with `c = 491520³` and `M = N`. In the paper `E` is the
difference to the exact solution. -/
theorem exists_outerPhaseExpand_outgoing_profile (h : OuterChartInputBounds ε I) (hN : 2457600 ≤ N)
    (hΛ : 4 ≤ Λ) : ∃ δ₀ > (0 : ℝ), ∀ i : P, ε i < δ₀ → ∀ {J : ℝ}, 1 ≤ J → ∀ (c₀ : UnitSphere) (θ : Angles),
      ∀ κ ∈ Ico (-(1 / 2) : ℝ) 1, ∀ (n : UnitSphere) (F E : Profile → ℝ) (η : ℝ)
        (w' : AngularIndex N → OuterPhaseWave), 0 ≤ η →
        η ≤ 1 / (8 * outerPhaseExpandConst * (Λ : ℝ) ^ (7 / 2 : ℝ)) →
        OuterPhaseLeading J (ε i) η 0 0 ∅ w'
          (fun q ↦ (I i).mean (frameProjection c₀ (J • q.2.2)) + E q) κ n →
        (F =ᶠ[𝓝 (0, κ, (n : Space))] fun q ↦
          outerChartPhysical N Λ (ε i) (I i) (outerPhaseExpandOutPoint N Λ J (ε i) c₀ θ q) + E q) →
        OuterPhaseNear (AngularIndex N) J (ε i) outerPhaseExpandConst Λ N F κ n := by
  have hΛ₁ : 1 ≤ Λ := (by norm_num : 1 ≤ 4).trans hΛ
  have hΛ₀ : (0 : ℝ) < Λ := Nat.cast_pos.mpr hΛ₁
  have hp : 0 < (Λ : ℝ) ^ (7 / 2 : ℝ) := Real.rpow_pos_of_pos hΛ₀ _
  have hc₀ : 0 < outerPhaseExpandConst := zero_lt_one.trans_le one_le_outerPhaseExpandConst
  choose B hB using h.envelopes.jets
  obtain ⟨δ₁, hδ₁, hreg⟩ := exists_outerPhaseExpand_outgoing hN hΛ₁ B
  obtain ⟨C, hC, hhigh⟩ := exists_higher_jet h hN hΛ
  set T := 1 / (8 * outerPhaseExpandConst * (Λ : ℝ) ^ (7 / 2 : ℝ)) with hT
  have hT₀ : 0 < T := by positivity
  refine ⟨min δ₁ (T / (2 * C + 1)), by positivity, fun i hi J hJ c₀ θ κ hκ n F E η w' hη hη₁ hE hF ↦ ?_⟩
  obtain ⟨hε, hε₁⟩ := h.small i
  have hsmall : 2 * (C * ε i) ≤ T := by
    have h₁ := (lt_div_iff₀ (by positivity : 0 < 2 * C + 1)).mp (hi.trans_le (min_le_right _ _))
    linarith only [h₁, hε]
  have hhl := ((hhigh i hJ c₀ θ κ hκ n).mono (c₁ := ε i * (2 * (C * ε i) / 2)) (c₂ := 2 * (C * ε i) / 2)
    (le_of_eq (by ring)) (le_of_eq (by ring))).leading (w := w') hJ hε.le hε₁ (by positivity)
  have hsum := hE.add hhl
  rw [add_zero] at hsum
  refine hreg (I i).lam (h.envelopes.smooth i) (h.envelopes.range i) (fun j x ↦ hB j i x) hJ hε
    (hi.trans_le (min_le_left _ _)) c₀ θ κ ⟨hκ.1, hκ.2.le⟩ n F _ _ w' (add_nonneg hη (by positivity)) ?_
      hsum (hF.trans (Filter.Eventually.of_forall fun q ↦ ?_))
  · have h₁ : T + T = 1 / (4 * outerPhaseExpandConst * (Λ : ℝ) ^ (7 / 2 : ℝ)) := by
      rw [hT]
      field_simp
      norm_num
    exact (add_le_add hη₁ hsmall).trans_eq h₁
  · have h₁ : 1 + ε i * ((q.2.1 - 1) / ε i) = q.2.1 := by
      rw [mul_div_cancel₀ _ hε.ne', add_sub_cancel]
    have h₂ : ε i / 2 * ((q.2.1 - 1) / ε i) = (q.2.1 - 1) / 2 := by
      have := hε.ne'
      field_simp
    beta_reduce
    rw [outerChartPhysical_eq hε.ne', outerChartPotential_eq]
    simp only [higher, outerChartUnscale, outerPhaseExpandOutPoint, h₁, h₂, Finset.mul_sum]
    ring

end NLW
