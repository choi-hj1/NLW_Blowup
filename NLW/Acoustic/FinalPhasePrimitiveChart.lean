module

public import NLW.Acoustic.FinalPhasePrimitiveParts
public import NLW.Acoustic.FinalPhaseBoundsChart
import NLW.Acoustic.FinalPhaseBoundsMean
import all NLW.Acoustic.OuterPhaseExpandOutHigher
import all NLW.Acoustic.OuterPhaseExpandOutMatched
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact phase on the outgoing charts and the outgoing waves

Theorem 2, (2.11), on the charts about the packets. The reference of the exact phase for `κ < 1` is
a matched exact outgoing solution. It is the sum of `(κ - 1) / 2`, of the outgoing waves of the
packet chart, of the mean of the outgoing data, of terms of higher order in `ε` and of the
difference to the outgoing potential. The last one is small for a late start `ε² R₀` and small data
there, and all terms after the waves have a derivative in `κ` of order `ε`.
-/

public section

noncomputable section

open Filter Set
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space
local notation "Phys" => ℝ × (ℝ × ℝ) × Space

/-- The outgoing potential at a chart point on the orbit of the clock. -/
private theorem physical_eq {N Λ : ℕ} {ε J : ℝ} (hε : ε ≠ 0) (I : OuterChartInput) (c₀ : UnitSphere) (θ : Angles)
    (q : Profile) :
    outerChartPhysical N Λ ε I (outerPhaseExpandOutPoint N Λ J ε c₀ θ q) = (q.2.1 - 1) / 2 +
      ∑ i : AngularIndex N, ε ^ 2 * outgoingAngularPrimitive N Λ I.lam i (q.2.1, frameProjection c₀ (J • q.2.2),
        outgoingAngularPhase N Λ ε i q.2.1 (q.1 • (ε⁻¹ • angularTime N) + θ +
          ((Λ : ℝ) / (10 * N) / ε) • frameProjection c₀ (J • q.2.2))) +
      (I.mean (frameProjection c₀ (J • q.2.2)) +
        ε ^ 3 * higher N Λ ε I (outerChartUnscale ε (outerPhaseExpandOutPoint N Λ J ε c₀ θ q))) := by
  have h₁ : 1 + ε * ((q.2.1 - 1) / ε) = q.2.1 := by
    rw [mul_div_cancel₀ _ hε, add_sub_cancel]
  have h₂ : ε / 2 * ((q.2.1 - 1) / ε) = (q.2.1 - 1) / 2 := by
    field_simp
  rw [outerChartPhysical_eq hε, outerChartPotential_eq]
  simp only [higher, outerChartUnscale, outerPhaseExpandOutPoint, h₁, h₂, Finset.mul_sum]
  ring

/-- The derivative in `κ` from the bounds of the first two derivatives. -/
private theorem jet_radial {J b₁ b₂ : ℝ} {E : Profile → ℝ} {p : Profile} (h : OuterPhaseExpandJet J b₁ b₂ E p) :
    |fderiv ℝ E p (0, 1, 0)| ≤ b₁ := by
  have h₁ := h.first 0 1 0
  rw [smul_zero, outerPhaseExpandSize, abs_zero, abs_one, norm_zero, zero_add, add_zero, mul_one] at h₁
  exact h₁

/-- A function of the direction alone has no derivative in `κ`. -/
private theorem radial_eq_zero {f : Space → ℝ} {p : Profile} (h : DifferentiableAt ℝ (fun q : Profile ↦ f q.2.2) p) :
    fderiv ℝ (fun q : Profile ↦ f q.2.2) p (0, 1, 0) = 0 := by
  have hl : HasDerivAt (fun x : ℝ ↦ ((p.1, x, p.2.2) : Profile)) (0, 1, 0) p.2.1 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
  have h₁ : HasDerivAt (fun _ : ℝ ↦ f p.2.2) (fderiv ℝ (fun q : Profile ↦ f q.2.2) p (0, 1, 0)) p.2.1 :=
    HasFDerivAt.comp_hasDerivAt (f := fun x : ℝ ↦ ((p.1, x, p.2.2) : Profile)) p.2.1 h.hasFDerivAt hl
  exact h₁.unique (hasDerivAt_const p.2.1 (f p.2.2))

/-- **The outgoing side on the charts about the packets.** Let `N ≥ 2457600`, `Λ ≥ 4`, and fix the order
`j ≥ 6` of the control, nonnegative constants `Q`, `D` and `τ > 0`. There is `Rmin ≥ 1`, which depends on
these data only, such that the following holds for every history, every family `I` of outgoing data with
`OuterChartInputBounds` whose index `i` stands for the chart about the packet `g i`, every family `μ` of
smooth functions with uniformly bounded derivatives, for all small `ε` depending on the history and the
families, and for `R₀ ≥ Rmin`. Let `-1/2 ≤ κ < 1`, and let `ref` satisfy `FinalPhaseBoundsChartAt` at the
point. Then a function `U` which is twice differentiable at the point and close to `ref` has the description
`OuterPhaseOutgoingCloseAt` with `a = 3`, with angles of the period `2 π`. -/
theorem exists_outerPhaseOutgoingCloseAt_chart {N Λ : ℕ} (hN' : 2457600 ≤ N) {hN : 0 < N} {hΛ : 4 ≤ Λ} {j : ℕ}
    (hj : 6 ≤ j) {Q D τ : ℝ} (hQ : 0 ≤ Q) (hD : 0 ≤ D) (hτ : 0 < τ) :
    ∃ Rmin ≥ (1 : ℝ), ∀ {aStar d : ℝ} {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r)
      {P : Type*} {I : P → OuterChartInput} (g : P → H.OuterChartPackets) {μ : P → ℝ × ℝ → ℝ},
      OuterChartInputBounds (fun i ↦ (g i).1.eps) I → (∀ i, ContDiff ℝ ∞ (μ i)) →
      (∀ k : ℕ, ∃ C, ∀ i y, ‖iteratedFDeriv ℝ k (μ i) y‖ ≤ C) →
      ∃ δ₀ > (0 : ℝ), ∀ R₀ ≥ Rmin, ∀ u : H.Index, u.eps < δ₀ →
        ∀ {U ref : Phys → ℝ} {θ : Angles} {κ : ℝ} {n : UnitSphere}, κ ∈ Ico (-(1 / 2) : ℝ) 1 →
          ContDiffAt ℝ 2 U (κ, ((2 * Real.pi)⁻¹ • θ, (n : Space))) →
          OuterPhaseExpandClose u.radius u.eps U ref (κ, ((2 * Real.pi)⁻¹ • θ, (n : Space))) →
          H.FinalPhaseBoundsChartAt I g μ j Q D R₀ u ref θ κ n →
          H.OuterPhaseOutgoingCloseAt u 3 τ (outerPhaseExpandSeed U) θ κ n := by
  obtain ⟨Rmin, hRmin, σ, hσ, hsmall⟩ := exists_diffConst_le N Λ j hQ hD
    (show 0 < min (τ / 8) 1 by positivity)
  refine ⟨Rmin, hRmin, ?_⟩
  intro aStar d r H P I g μ hI hμ hμb
  obtain ⟨B, hB, δ₂, hδ₂, hmean⟩ := H.exists_finalPhaseBounds_mean_leading (ι := ℕ) g hμ hμb
  obtain ⟨K, hK, hhigh⟩ := exists_higher_jet hI hN' hΛ
  set q₀ := τ / (4 * (B + 1)) with hq₀
  have hq : 0 < q₀ := by positivity
  refine ⟨min (min δ₂ σ) (min (q₀ ^ 2) (min (min (1 / 48) (τ / 192)) (min (1 / (K + 1)) (τ / (8 * (K + 1)))))),
    by positivity, ?_⟩
  intro R₀ hR₀ u hu U ref θ κ n hκ hU hclose hchart
  obtain ⟨-, i, rfl, hdist, hhem, hlam, hm₂, hme, O, C, ρ, o, J, G, w, p, Ω, t, hC, hm, ht, hn, rfl, href⟩ := hchart
  set v := (g i).1 with hv
  set c₀ := (H.packet v).centers (g i).2 with hc₀
  set z := outerPhaseExpandOutPoint N Λ v.radius v.eps c₀ θ with hz
  set κ := O.height v.eps (z (0, t, (n : Space))) with hκdef
  have hε : 0 < v.eps := v.eps_pos
  have hε₁ : v.eps ≤ 1 := (H.scales v).eps_le_one
  have hu₁ := hu.trans_le (min_le_right _ _)
  have hu₂ := hu₁.trans_le (min_le_right _ _)
  have hu₃ := hu₂.trans_le (min_le_left _ _)
  have hu₄ := hu₂.trans_le (min_le_right _ _)
  have hε₂ : v.eps ≤ 1 / 48 := (hu₃.trans_le (min_le_left _ _)).le
  have hε₃ : v.eps ≤ τ / 192 := (hu₃.trans_le (min_le_right _ _)).le
  have hKε : K * v.eps ≤ 1 := by
    have h₁ := (lt_div_iff₀ (by positivity : 0 < K + 1)).mp (hu₄.trans_le (min_le_left _ _))
    linarith only [h₁, hε]
  have hKτ : K * v.eps ≤ τ / 8 := by
    have h₁ := (lt_div_iff₀ (by positivity : 0 < 8 * (K + 1))).mp (hu₄.trans_le (min_le_right _ _))
    linarith only [h₁, hε]
  have hroot : v.eps ^ (1 / 2 : ℝ) ≤ q₀ := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.mpr ⟨hq.le, (hu₁.trans_le (min_le_left _ _)).le⟩
  have hBτ : B * v.eps ^ (1 / 2 : ℝ) ≤ τ / 4 := by
    calc _ ≤ (B + 1) * q₀ := mul_le_mul (le_add_of_nonneg_right zero_le_one) hroot
          (Real.rpow_nonneg hε.le _) (by positivity)
      _ = τ / 4 := by
        rw [hq₀]
        field_simp
  have hcube : 48 * v.eps ^ 3 ≤ v.eps := by
    have h₂ : v.eps ^ 2 ≤ 1 / 48 := by
      calc v.eps ^ 2 = v.eps * v.eps := sq _
        _ ≤ 1 * v.eps := mul_le_mul_of_nonneg_right hε₁ hε.le
        _ ≤ 1 / 48 := by rwa [one_mul]
    calc 48 * v.eps ^ 3 = 48 * v.eps ^ 2 * v.eps := by ring
      _ ≤ 1 * v.eps := mul_le_mul_of_nonneg_right (by linarith only [h₂]) hε.le
      _ = _ := one_mul _
  have hJ : 1 ≤ v.radius := (H.packet v).radius_ge_one
  let w' : ℕ → OuterPhaseWave := fun _ ↦ ⟨0, 0, 0, 0, 0⟩
  -- The difference to the reference.
  have hl := hclose.leading w' hN hε hε₁ hU
  have hl₁ := hl.radial_first
  rw [sub_zero] at hl₁
  -- The mean.
  have hM := hmean i (hu.trans_le ((min_le_left _ _).trans (min_le_left _ _))) n (I i).mean hhem hm₂ hme κ w'
  have hM₁ := radial_eq_zero (f := fun x ↦ (I i).mean (frameProjection c₀ (v.radius • x)))
    (hM.regular.differentiableAt (by simp))
  -- The terms of higher order.
  have hhj := hhigh i hJ c₀ θ κ hκ (n : Space)
  have hh₁ := jet_radial hhj
  have hh := (hhj.mono (c₁ := v.eps * (2 * (K * v.eps) / 2)) (c₂ := 2 * (K * v.eps) / 2)
    (le_of_eq (by ring)) (le_of_eq (by ring))).leading (w := w') hJ hε.le hε₁ (by positivity)
  -- The difference of the exact solution to the outgoing potential.
  have hdata : v.eps ^ 3 ≤ σ * v.eps := by
    have h₁ : v.eps ≤ σ := (hu.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
    calc v.eps ^ 3 = v.eps * v.eps * v.eps := by ring
      _ ≤ 1 * σ * v.eps := by gcongr
      _ = _ := by ring
  have hdj := hm.jet hj hN (by omega) hJ hε hε₁ (hRmin.trans hR₀) hC hQ hD (pow_nonneg hε.le 3) c₀ n θ ht hn
  have hK' := hsmall R₀ hR₀ v.eps (v.eps ^ 3) ((div_le_iff₀ hε).mpr hdata)
  have hd₁ := (jet_radial hdj).trans (mul_le_mul_of_nonneg_left (hK'.trans (min_le_right _ _)) hε.le)
  have hK'' := hK'.trans (min_le_left _ _)
  have hd := (hdj.mono (c₁ := v.eps * (τ / 4 / 2)) (c₂ := τ / 4 / 2)
    (mul_le_mul_of_nonneg_left (hK''.trans_eq (by ring)) hε.le) (hK''.trans_eq (by ring))).leading (w := w')
      hJ hε.le hε₁ (by positivity)
  have hsum := (hM.add hh).add (hd.add hl)
  simp only [add_zero] at hsum
  refine H.outerPhaseOutgoingCloseAt_of_parts hN' (by norm_num) hτ.le ⟨hκ.1, hκ.2.le⟩
    (contDiffAt_slice_outerPhaseExpandSeed _ hU) (by positivity) ?_ hsum ?_ ?_
  · linarith only [hBτ, hKτ, hcube, hε₃, hτ]
  · rw [fderiv_fun_add ((hM.add hh).regular.differentiableAt (by simp))
        ((hd.add hl).regular.differentiableAt (by simp)), add_apply,
      fderiv_fun_add (hM.regular.differentiableAt (by simp)) (hh.regular.differentiableAt (by simp)), add_apply,
      fderiv_fun_add (hd.regular.differentiableAt (by simp)) (hl.regular.differentiableAt (by simp)), add_apply,
      hM₁, zero_add]
    refine (abs_add_le _ _).trans ((add_le_add hh₁ (abs_add_le _ _)).trans ?_)
    have h₁ : v.eps * (K * v.eps) ≤ v.eps * 1 := mul_le_mul_of_nonneg_left hKε hε.le
    linarith only [h₁, hd₁, hl₁, hcube]
  · filter_upwards [href, H.eventually_finalPhaseWaves_eq_chart v θ ⟨hκ.1, hκ.2.le⟩ (k := (g i).2) hdist]
      with q h₁ h₂ hq
    have h₃ := physical_eq (N := N) (Λ := Λ) (J := v.radius) hε.ne' (I i) c₀ θ q
    rw [hlam] at h₃
    rw [h₂ hq, h₁ hq]
    linarith only [h₃]

end NLW
