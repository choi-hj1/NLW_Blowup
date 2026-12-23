module

public import NLW.Acoustic.OuterPhaseExpandMatched
public import NLW.Acoustic.OuterPhaseExpandOutHigher
import NLW.Acoustic.OuterChartBootHighBudget
import NLW.Acoustic.OuterChartDataEquation
import NLW.Acoustic.OuterPhaseExpandChartDir
import NLW.Acoustic.OuterPhaseExpandPassage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact difference on the outgoing charts at fixed height

Proof of Theorem 2. For a matched exact solution `G` the difference `G - G^out`, as a function of
the slow time, of the height and of the position on the sphere, has first derivatives at most `ε K`
and second derivatives at most `K`, where `K = outerPhaseExpandDiffConst ...` combines, with
constant factors, `R₀^(-3/8)` and the size `X₀` of the data at `ε² R₀` divided by `ε`. -/

public section

noncomputable section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space

section Coordinates

variable {N Λ : ℕ} {R ε : ℝ} {c₀ : UnitSphere} {θ : Angles}

/-- The linear part of the chart point. -/
private def chartLinear (N Λ : ℕ) (R ε : ℝ) (c₀ : UnitSphere) : Profile →L[ℝ] OuterChartPoint :=
  let y : Profile →L[ℝ] ℝ × ℝ := (frameProjectionCLM c₀).comp
    (R • (ContinuousLinearMap.snd ℝ ℝ Space).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space)))
  ((ContinuousLinearMap.fst ℝ ℝ Space).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))).prod
    (y.prod ((ContinuousLinearMap.fst ℝ ℝ (ℝ × Space)).smulRight (ε⁻¹ • angularTime N) +
      ((Λ : ℝ) / (10 * N) / ε) • y))

private theorem chartLinear_add (q : Profile) : chartLinear N Λ R ε c₀ q + (0, (0, θ)) =
    outerPhaseExpandOutPoint N Λ R ε c₀ θ q := by
  refine Prod.ext (add_zero _) (Prod.ext (add_zero _) ?_)
  change q.1 • (ε⁻¹ • angularTime N) + ((Λ : ℝ) / (10 * N) / ε) • frameProjection c₀ (R • q.2.2) + θ = _
  exact add_right_comm _ _ _

/-- The chart direction of a physical direction at a fixed time of the graphs. -/
private def chartDirection (N Λ : ℕ) (ε : ℝ) (c₀ : UnitSphere) (t : ℝ) (v : Space) :
    InwardTraceParameters :=
  (frameProjectionCLM c₀ v, t • (ε⁻¹ • angularTime N) + ((Λ : ℝ) / (10 * N) / ε) • frameProjectionCLM c₀ v)

private theorem chartLinear_slow (hR : R ≠ 0) (t : ℝ) (v : Space) :
    chartLinear N Λ R ε c₀ (t, 0, R⁻¹ • v) = (0, chartDirection N Λ ε c₀ t v) := by
  change ((0 : ℝ), (frameProjectionCLM c₀ (R • (R⁻¹ • v)), t • (ε⁻¹ • angularTime N) +
    ((Λ : ℝ) / (10 * N) / ε) • frameProjectionCLM c₀ (R • (R⁻¹ • v)))) = _
  rw [smul_smul, mul_inv_cancel₀ hR, one_smul]
  rfl

private theorem chartLinear_radial : chartLinear N Λ R ε c₀ (0, 1, 0) = (1, 0) := by
  change ((1 : ℝ), (frameProjectionCLM c₀ (R • (0 : Space)), (0 : ℝ) • (ε⁻¹ • angularTime N) +
    ((Λ : ℝ) / (10 * N) / ε) • frameProjectionCLM c₀ (R • (0 : Space)))) = _
  rw [smul_zero, map_zero, smul_zero, zero_smul, add_zero]
  rfl

private theorem chartDirection_le (hN : 0 < N) (hε : 0 < ε) (t : ℝ) (v : Space) :
    let M := (1 + ‖angularTime N‖ + Λ) * (|t| + ‖v‖)
    ‖(chartDirection N Λ ε c₀ t v).1‖ ≤ M ∧ ε * ‖(chartDirection N Λ ε c₀ t v).2‖ ≤ M := by
  intro M
  have hΛ₀ : (0 : ℝ) ≤ Λ := Nat.cast_nonneg Λ
  have hΩ := norm_nonneg (angularTime N)
  have hv := norm_nonneg v
  have ht := abs_nonneg t
  have hy : ‖frameProjectionCLM c₀ v‖ ≤ ‖v‖ := ((frameProjectionCLM c₀).le_opNorm v).trans
    (mul_le_of_le_one_left hv (norm_frameProjectionCLM_le_one c₀))
  have hN₁ : (1 : ℝ) ≤ 10 * N := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith only [this]
  have e₁ : 0 ≤ ‖angularTime N‖ * |t| := mul_nonneg hΩ ht
  have e₂ : 0 ≤ ‖angularTime N‖ * ‖v‖ := mul_nonneg hΩ hv
  have e₃ : 0 ≤ (Λ : ℝ) * |t| := mul_nonneg hΛ₀ ht
  have e₄ : 0 ≤ (Λ : ℝ) * ‖v‖ := mul_nonneg hΛ₀ hv
  have hM : M = |t| + ‖v‖ + (‖angularTime N‖ * |t| + ‖angularTime N‖ * ‖v‖) +
      ((Λ : ℝ) * |t| + (Λ : ℝ) * ‖v‖) := by
    simp only [M]
    ring
  rw [hM]
  constructor
  · exact hy.trans (by linarith only [ht, e₁, e₂, e₃, e₄])
  · have hρ : 0 ≤ (Λ : ℝ) / (10 * N) / ε := by positivity
    have h₁ : ‖(chartDirection N Λ ε c₀ t v).2‖ ≤
        |t| * (ε⁻¹ * ‖angularTime N‖) + (Λ : ℝ) / (10 * N) / ε * ‖v‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hε.le), abs_of_nonneg hρ]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hy hρ)
    calc _ ≤ ε * (|t| * (ε⁻¹ * ‖angularTime N‖) + (Λ : ℝ) / (10 * N) / ε * ‖v‖) :=
          mul_le_mul_of_nonneg_left h₁ hε.le
      _ = ‖angularTime N‖ * |t| + (Λ : ℝ) / (10 * N) * ‖v‖ := by field_simp
      _ ≤ ‖angularTime N‖ * |t| + (Λ : ℝ) * ‖v‖ := by
        gcongr
        exact div_le_self hΛ₀ hN₁
      _ ≤ _ := by linarith only [hv, ht, e₂, e₃]

end Coordinates

variable {O : OuterProfile} {ε C R₀ r Q D X₀ R : ℝ} {o : ℝ × ℝ} {N Λ j J : ℕ}
  {G Gout w : OuterChartPoint → ℝ} {p : Fin 2 → OuterChartPoint → ℝ} {Ω : Set OuterChartPoint}

/-- The constant of the exact difference, from the constants of the control, of the height and of
the frame and from the size `X₀` of the data at `ε² R₀`. -/
@[expose] def outerPhaseExpandDiffConst (N Λ j : ℕ) (Q D R₀ ε X₀ : ℝ) : ℝ :=
  let c := 1 + ‖angularTime N‖ + (Λ : ℝ)
  let m := 1 + (Λ / ((10 * N : ℕ) : ℝ))⁻¹
  4 * (1 + 16 * c ^ 2 * D) ^ 2 * (Q * R₀ ^ (-(3 / 8) : ℝ) + 16 * m ^ 2 * c ^ 2 *
    (X₀ / ε + (6 * D + 2) * (2 * Q * ChartSystem.capConstant j * R₀ ^ (-(3 / 8) : ℝ))))

/-- The first two derivatives at fixed height of the difference of a matched exact solution and of
the outgoing potential, as a function of `a`, of the height and of the position on the sphere of
radius `R ≥ 1`, at the height of the graph with the time `ε² R₀ ≤ t ≤ 3/2` over a point of the
shrinking disk. The control has the order `j ≥ 6`, `N, Λ ≥ 1`, `R₀ ≥ 1`, `0 < ε ≤ 1`, and `C`, `Q`,
`D`, `X₀` are nonnegative. -/
theorem OuterPhaseExpandMatched.jet (h : OuterPhaseExpandMatched O (outerChartActualFrame N Λ) ε
      ((Λ : ℝ) / ((10 * N : ℕ) : ℝ)) C R₀ r Q D X₀ o j J G Gout w p Ω) (hj : 6 ≤ j) (hN : 0 < N) (hΛ : 0 < Λ)
    (hR : 1 ≤ R) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hR₀ : 1 ≤ R₀) (hC : 0 ≤ C) (hQ : 0 ≤ Q) (hD : 0 ≤ D)
    (hX₀ : 0 ≤ X₀) (c₀ n : UnitSphere) (θ : Angles) {t : ℝ} (ht : t ∈ Icc (ε ^ 2 * R₀) (3 / 2))
    (hn : frameProjection c₀ (R • (n : Space)) ∈ slowDisk C ε R₀ r o t) :
    let P := outerPhaseExpandOutPoint N Λ R ε c₀ θ
    let K := outerPhaseExpandDiffConst N Λ j Q D R₀ ε X₀
    OuterPhaseExpandJet R (ε * K) K (fun q ↦ G (P q) - Gout (P q))
      (0, O.height ε (P (0, t, (n : Space))), (n : Space)) := by
  intro P K
  have hRne : R ≠ 0 := (zero_lt_one.trans_le hR).ne'
  have hΛR : (0 : ℝ) < Λ := Nat.cast_pos.mpr hΛ
  have hNR : (0 : ℝ) < ((10 * N : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  set c := 1 + ‖angularTime N‖ + (Λ : ℝ) with hc
  have hc₁ : 1 ≤ c := by linarith only [hc, norm_nonneg (angularTime N), hΛR]
  have hc₀ : 0 ≤ c := zero_le_one.trans hc₁
  have hcc : c ≤ c ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_left hc₀ hc₁
  set m := 1 + ((Λ : ℝ) / ((10 * N : ℕ) : ℝ))⁻¹ with hm
  have hρ : 0 < (Λ : ℝ) / ((10 * N : ℕ) : ℝ) := div_pos hΛR hNR
  have hm₁ : 1 ≤ m := le_add_of_nonneg_right (inv_nonneg.mpr hρ.le)
  have hm₀ : 0 ≤ m := zero_le_one.trans hm₁
  have hmm : m ≤ m ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_left hm₀ hm₁
  set ξ := 2 * Q * ChartSystem.capConstant j * R₀ ^ (-(3 / 8) : ℝ) with hξdef
  set X := X₀ + (6 * D + 2) * (ε * ξ) with hXdef
  set τ₀ := Q * R₀ ^ (-(3 / 8) : ℝ) with hτ₀
  have hRp : 0 ≤ R₀ ^ (-(3 / 8) : ℝ) := Real.rpow_nonneg (zero_le_one.trans hR₀) _
  have hcap := ChartSystem.capConstant_nonneg j
  have hξ : 0 ≤ ξ := by positivity
  have hX : 0 ≤ X := by positivity
  have hτ₀' : 0 ≤ τ₀ := by positivity
  set x := X / ε with hxdef
  have hx : 0 ≤ x := by positivity
  have hXx : X = ε * x := by
    rw [hxdef]
    field_simp
  have hxe : x = X₀ / ε + (6 * D + 2) * ξ := by
    rw [hxdef, hXdef]
    field_simp
  set τ := τ₀ + 16 * m ^ 2 * c ^ 2 * x with hτdef
  have hmc : 1 ≤ m ^ 2 * c ^ 2 := one_le_mul_of_one_le_of_one_le (hm₁.trans hmm) (hc₁.trans hcc)
  have hbig {a : ℝ} (ha : a ≤ 16 * m ^ 2 * c ^ 2) : a * x ≤ τ :=
    (mul_le_mul_of_nonneg_right ha hx).trans (le_add_of_nonneg_left hτ₀')
  let p₀ : Profile := (0, t, (n : Space))
  set z : OuterChartPoint := P p₀ with hz
  have hz' : z = (t, z.2) := rfl
  have hzΩ : z ∈ Ω := h.mem t ht z.2 hn
  obtain ⟨hwp, hg, hwt⟩ := h.bounds hj hε hR₀ hC hQ hD hX₀ ht (Y := z.2) hn
  obtain ⟨hd, hheight⟩ := h.height t ht z.2 hn
  have hframe := h.frame
  -- Functions of the chart point as functions of the physical variables.
  have hpull {f : OuterChartPoint → ℝ} {q : Profile} (hf : ContDiffAt ℝ 2 f (P q)) :
      ContDiffAt ℝ 2 (fun q ↦ f (P q)) q ∧
        (∀ e, fderiv ℝ (fun q ↦ f (P q)) q e = fderiv ℝ f (P q) (chartLinear N Λ R ε c₀ e)) ∧
          ∀ e e', fderiv ℝ (fderiv ℝ fun q ↦ f (P q)) q e e' =
            fderiv ℝ (fderiv ℝ f) (P q) (chartLinear N Λ R ε c₀ e) (chartLinear N Λ R ε c₀ e') := by
    have h₀ (q : Profile) : chartLinear N Λ R ε c₀ q + (0, (0, θ)) = P q := chartLinear_add q
    have h₁ := outerPhaseExpand_fderiv_affine (F := f) (chartLinear N Λ R ε c₀) (0, (0, θ)) (x := q)
      (by rw [h₀]; exact hf)
    simp only [h₀] at h₁
    exact h₁
  have hheightC : ContDiff ℝ ∞ (O.height ε) := OuterProfile.contDiff_height h.profile.Q
  have hslow := fun s v ↦ chartLinear_slow (N := N) (Λ := Λ) (ε := ε) (c₀ := c₀) hRne s v
  have hdir := fun s v ↦ chartDirection_le (N := N) (Λ := Λ) (c₀ := c₀) hN hε s v
  -- The height in terms of `Q`.
  have hh₁ : fderiv ℝ (O.height ε) = fun q ↦
      -ContinuousLinearMap.fst ℝ ℝ InwardTraceParameters + ε ^ 2 • fderiv ℝ O.Q q := by
    funext q
    have h₁ := (((ContinuousLinearMap.fst ℝ ℝ InwardTraceParameters).hasFDerivAt (x := q)).const_sub 1).add
      (((h.profile.Q.differentiable (by simp) q).hasFDerivAt).const_mul (ε ^ 2))
    exact h₁.fderiv
  have hQ2 : ContDiffAt ℝ 2 O.Q z := h.profile.Q.contDiffAt.of_le (by simp)
  have hh₂ (e e' : OuterChartPoint) : fderiv ℝ (fderiv ℝ (O.height ε)) z e e' =
      ε ^ 2 * fderiv ℝ (fderiv ℝ O.Q) z e e' := by
    have h₁ : HasFDerivAt (fun q ↦ -ContinuousLinearMap.fst ℝ ℝ InwardTraceParameters +
        ε ^ 2 • fderiv ℝ O.Q q) (ε ^ 2 • fderiv ℝ (fderiv ℝ O.Q) z) z :=
      ((OuterPhaseExpandTwo.diff_fderiv hQ2).hasFDerivAt.const_smul (ε ^ 2)).const_add _
    rw [hh₁, h₁.fderiv]
    rfl
  have htrace : OuterPhaseExpandTrace R ε (16 * c ^ 2 * D) τ (fun q ↦ O.height ε (P q))
      (fun q ↦ O.graphDifference ε G Gout (P q)) (fun q ↦ w (P q)) p₀ := by
    obtain ⟨b₀, b₁, b₂⟩ := hpull (f := O.height ε) (q := p₀) (hheightC.contDiffAt.of_le (by simp))
    obtain ⟨-, v₁, -⟩ := hpull (f := w) (q := p₀) (h.smooth_w.contDiffAt.of_le (by simp))
    obtain ⟨-, u₁, u₂⟩ := hpull (f := O.graphDifference ε G Gout) (q := p₀)
      ((h.contDiffAt_difference hzΩ).of_le (by simp))
    have hsize (s : ℝ) (v : Space) : 0 ≤ |s| + ‖v‖ := by positivity
    have hdiff (s s' : ℝ) (v v' : Space) := outerPhaseExpand_difference_dir hε hε₁ hρ hframe h.isOpen
      (fun q hq ↦ (h.contDiffAt_difference hq).contDiffWithinAt) h.gradient h.smooth_p hzΩ (X := X)
      (fun v ↦ hg [v] (by simp) (by simp)) (fun v k ↦ hg [v, k] (by simp) (by simp))
      (fun v ↦ (hwp [] (by simp)).2 v) (fun v i ↦ (hwp [i] (by simp)).2 v)
      (hdir s v).1 (hdir s v).2 (hdir s' v').1 (hdir s' v').2
    refine ⟨b₀, ?_, fun s v ↦ ?_, fun s s' v v' ↦ ?_, ?_, ?_, fun s v ↦ ?_, fun s v ↦ ?_,
      fun s s' v v' ↦ ?_⟩
    · rw [b₁, chartLinear_radial]
      have h₁ : fderiv ℝ (O.height ε) z (1, 0) = -O.d ε z := by
        have hline : HasDerivAt (fun s : ℝ ↦ ((s, z.2) : OuterChartPoint)) (1, 0) z.1 :=
          (hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2)
        have h₂ : HasFDerivAt (O.height ε) (fderiv ℝ (O.height ε) z) (z.1, z.2) :=
          (hheightC.differentiable (by simp) z).hasFDerivAt
        have h₃ : HasDerivAt (fun s ↦ O.height ε (s, z.2)) (fderiv ℝ (O.height ε) z (1, 0)) z.1 :=
          HasFDerivAt.comp_hasDerivAt (l := O.height ε) z.1 h₂ hline
        exact h₃.unique (OuterProfile.time_height h.profile.Q z)
      change 1 / 2 ≤ |fderiv ℝ (O.height ε) z (1, 0)|
      rw [h₁, abs_neg]
      exact hd.trans (le_abs_self _)
    · rw [b₁, hslow]
      change |fderiv ℝ (O.height ε) z _| ≤ _
      have h₁ : fderiv ℝ (O.height ε) z (0, chartDirection N Λ ε c₀ s v) =
          ε ^ 2 * fderiv ℝ O.Q z (0, chartDirection N Λ ε c₀ s v) := by
        rw [hh₁]
        change -(0 : ℝ) + ε ^ 2 * fderiv ℝ O.Q z (0, chartDirection N Λ ε c₀ s v) = _
        ring
      rw [h₁, abs_mul, abs_of_nonneg (sq_nonneg ε)]
      have h₂ := outerPhaseExpand_chart_first (f := O.Q) (z := z) hε hε₁
        (fun i ↦ (hheight [i] (by simp)).1) (hdir s v).1 (hdir s v).2
      calc _ ≤ ε ^ 2 * (4 * (c * (|s| + ‖v‖) / ε * D)) := mul_le_mul_of_nonneg_left h₂ (sq_nonneg ε)
        _ = 4 * c * D * ε * (|s| + ‖v‖) := by field_simp
        _ ≤ 16 * c ^ 2 * D * ε * (|s| + ‖v‖) := by
          have := hsize s v
          gcongr
          norm_num
    · rw [outerPhaseSecond, b₂, hslow, hslow]
      change |fderiv ℝ (fderiv ℝ (O.height ε)) z _ _| ≤ _
      rw [hh₂, abs_mul, abs_of_nonneg (sq_nonneg ε)]
      have h₂ := outerPhaseExpand_chart_second (f := O.Q) (z := z) hε hε₁ hQ2
        (fun i k ↦ (hheight [i, k] (by simp)).1) (hdir s' v').1 (hdir s' v').2 (hdir s v).1 (hdir s v).2
      calc _ ≤ ε ^ 2 * (16 * (c * (|s'| + ‖v'‖) / ε * (c * (|s| + ‖v‖) / ε) * D)) :=
            mul_le_mul_of_nonneg_left h₂ (sq_nonneg ε)
        _ = _ := by field_simp
    · have h₁ := (hwp [] (by simp)).1
      change |w z| ≤ X at h₁
      change |w z| ≤ _
      refine h₁.trans ?_
      rw [hXx]
      refine mul_le_mul_of_nonneg_left ?_ hε.le
      simpa only [one_mul] using hbig (a := 1) (by linarith only [hmc])
    · rw [v₁, chartLinear_radial]
      exact hwt.trans (le_add_of_nonneg_right (by positivity))
    · rw [v₁, hslow]
      have h₂ := outerPhaseExpand_chart_first (f := w) (z := z) hε hε₁
        (fun i ↦ (hwp [i] (by simp)).1) (hdir s v).1 (hdir s v).2
      refine h₂.trans ?_
      calc _ = 4 * c * x * (|s| + ‖v‖) := by
            rw [hxdef]
            ring
        _ ≤ τ * (|s| + ‖v‖) := by
          refine mul_le_mul_of_nonneg_right (hbig ?_) (hsize s v)
          calc 4 * c ≤ 16 * (1 * c ^ 2) := by linarith only [hcc, hc₀]
            _ ≤ 16 * (m ^ 2 * c ^ 2) := by
              gcongr
              exact hm₁.trans hmm
            _ = _ := by ring
    · rw [u₁, hslow]
      refine (hdiff s s v v).1.trans ?_
      calc _ = ε * (4 * m * c * x) * (|s| + ‖v‖) := by
            rw [hXx]
            ring
        _ ≤ ε * τ * (|s| + ‖v‖) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbig ?_) hε.le) (hsize s v)
          have h₃ : m * c ≤ m ^ 2 * c ^ 2 := mul_le_mul hmm hcc hc₀ (sq_nonneg m)
          have h₄ : 0 ≤ m * c := mul_nonneg hm₀ hc₀
          linarith only [h₃, h₄]
    · rw [outerPhaseSecond, u₂, hslow, hslow]
      refine (hdiff s' s v' v).2.trans ?_
      calc _ = 16 * m ^ 2 * c ^ 2 * x * ((|s| + ‖v‖) * (|s'| + ‖v'‖)) := by
            rw [hxdef]
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hbig le_rfl) (mul_nonneg (hsize s v) (hsize s' v'))
  -- The difference at fixed height.
  have hgraph (q : Profile) : P (outerPhaseExpandGraph (fun q ↦ O.height ε (P q)) q) =
      O.graphPoint ε (P q) := rfl
  have hUat {q : Profile} (hq : P q ∈ Ω) : ContDiffAt ℝ 2 G (O.graphPoint ε (P q)) ∧
      ContDiffAt ℝ 2 Gout (O.graphPoint ε (P q)) :=
    ⟨(h.smooth_exact _ hq).of_le (by simp), (h.smooth_out _ hq).of_le (by simp)⟩
  have hPc : Continuous P := by
    have h₁ : P = fun q ↦ chartLinear N Λ R ε c₀ q + (0, (0, θ)) := funext fun q ↦ (chartLinear_add q).symm
    rw [h₁]
    fun_prop
  have hjet := htrace.jet (U := fun q ↦ G (P q) - Gout (P q)) hε.le hε₁ (by positivity)
    ((hpull (by rw [hgraph]; exact (hUat hzΩ).1)).1.sub (hpull (by rw [hgraph]; exact (hUat hzΩ).2)).1)
    (Filter.Eventually.of_forall fun q ↦ rfl) (by
      filter_upwards [hPc.continuousAt.eventually (h.isOpen.mem_nhds hzΩ)] with q hq
      obtain ⟨k₁, k₁', -⟩ := hpull (f := G) (q := outerPhaseExpandGraph (fun q ↦ O.height ε (P q)) q)
        (by rw [hgraph]; exact (hUat hq).1)
      obtain ⟨k₂, k₂', -⟩ := hpull (f := Gout) (q := outerPhaseExpandGraph (fun q ↦ O.height ε (P q)) q)
        (by rw [hgraph]; exact (hUat hq).2)
      rw [fderiv_fun_sub (k₁.differentiableAt (by simp)) (k₂.differentiableAt (by simp)), sub_apply, k₁', k₂',
        chartLinear_radial, hgraph, h.velocity _ hq]
      unfold OuterProfile.graphDifference OuterProfile.radialVelocity
      ring)
  have hKeq : 4 * (1 + 16 * c ^ 2 * D) ^ 2 * τ = K := by
    simp only [K, outerPhaseExpandDiffConst, hτdef, hxe, hc, hm, hτ₀, hξdef]
  rw [hKeq] at hjet
  exact hjet

end NLW
