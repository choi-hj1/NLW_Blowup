module

public import NLW.Radial.WavePacketActualMove
public import NLW.Radial.WavePacketActualSkew
public import NLW.Radial.WavePacketActualTransport

import NLW.Radial.WavePacketActualOrbit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The pairing with the test of a chart along translations and rotations

Lemma 5.5, the bound of the commutators `[Y, S₀]` (`S₀` is `𝒬` in the lemma). For two smooth fields
the pairing with the test of one chart is differentiable along the flow of translations and scaled
rotations. The derivative is bounded by the norms of the fields on the chart, without derivatives of
the fields, uniformly in the radius of the sphere.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace SchwartzMap Topology

namespace NLW

local notation "S" => 𝓢(Space, ℂ)
local notation "e" => shellWaveEmbedding
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²
local notation "Shell[" J "]" => Lp ℂ 2 (Measure.prod (physicalSphereArea J) (volume : Measure ℝ))

variable {N : ℕ} {Λ σ G η CA κ R d a : ℝ} {v : Space}
  {f : AngularIndex N → {l : ℤ // l ≠ 0} → Space → ℂ} {c b : Space → ℝ}
  {A D' : C(OuterTorus, Op)} {p : UnitSphere}

/-- A smooth cutoff of a chart of radius `6 d`, equal to one near the support of `c`. -/
structure IsWavePacketEnlarged (d : ℝ) (c b : Space → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ b
  compact : HasCompactSupport b
  angular : ∀ y ∈ tsupport b, ‖wavePacketAngular y‖ < 6 * d
  bound : ∀ y, |b y| ≤ 1
  one : ∀ y ∈ tsupport c, b =ᶠ[𝓝 y] 1

theorem IsWavePacketCutoff.exists_enlarged (hc : IsWavePacketCutoff G η d c) (hd : 1 ≤ d) :
    ∃ b, IsWavePacketEnlarged d c b := by
  obtain ⟨b, h₁, h₂, h₃, h₄, h₅⟩ := exists_wavePacket_enlarged hc.compact
    (W := {y : Space | ‖wavePacketAngular y‖ < 6 * d})
    (isOpen_lt wavePacketAngular.continuous.norm continuous_const)
    (fun y hy => (hc.angular y hy).trans_lt (by linarith only [hd]))
  exact ⟨b, h₁, h₂, fun y hy => h₃ hy, h₄, h₅⟩

/-- The chart of a field and its pullback with an enlarged cutoff. -/
theorem IsWavePacketEnlarged.read (hb : IsWavePacketEnlarged d c b)
    (hc : ∀ y ∈ tsupport c, ‖wavePacketAngular y‖ ≤ 5 * d) (hd : 1 ≤ d) (hdR : 12 * d ≤ R)
    (hR : 0 < R) {Φ : ℝ × Space → ℝ} {u : Shell[R]}
    (hu : u =ᵐ[(physicalSphereArea R).prod (volume : Measure ℝ)] fun z => (Φ (z.2, z.1) : ℂ))
    {w : L²} (hw : w =ᵐ[volume] fun y => (wavePacketPullback p R b Φ y : ℂ)) :
    (∀ᵐ y, y ∈ tsupport c → wavePacketChart hR p (6 * d) u y = w y) ∧
      ‖w‖ ≤ ‖wavePacketChart hR p (6 * d) u‖ := by
  have h := wavePacketChart_ae hR (r := 6 * d) (p := p) (by linarith only [hd, hdR]) u hu
  constructor
  · filter_upwards [h, hw] with y h₁ h₂ hy
    have hyd := hc y hy
    rw [h₁, ite_eq_left (show ‖wavePacketAngular y‖ < 6 * d by linarith only [hd, hyd]), h₂,
      wavePacketPullback, (hb.one y hy).self_of_nhds, Pi.one_apply, one_mul,
      show ((wavePacketPoint p R y).1 : Space) = wavePacketDirection p R y from
        coe_frameChartDirection (by linarith only [hd, hdR, hyd]),
      show (wavePacketPoint p R y).2 = y 0 from rfl, Complex.ofReal_mul]
  · refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [h, hw] with y h₁ h₂
    rw [h₂]
    by_cases hy : y ∈ tsupport b
    · have hyd := hb.angular y hy
      rw [h₁, ite_eq_left hyd, wavePacketPullback,
        show ((wavePacketPoint p R y).1 : Space) = wavePacketDirection p R y from
          coe_frameChartDirection (by linarith only [hd, hdR, hyd]),
        show (wavePacketPoint p R y).2 = y 0 from rfl,
        ← Complex.ofReal_mul, Complex.norm_real, Complex.norm_real, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb.bound y)
    · rw [wavePacketPullback_eq_zero hy, Complex.ofReal_zero, norm_zero]
      exact norm_nonneg _

/-- The pullbacks of a smooth field along the flow are differentiable in `L²`. -/
theorem hasDerivAt_wavePacketPullback_move (hb : Continuous b) (hbc : HasCompactSupport b)
    (hbR : ∀ y ∈ tsupport b, ‖wavePacketAngular y‖ < R) {Φ : ℝ × Space → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) {u : ℝ → L²} {u' : L²} (hu : ∀ s, u s =ᵐ[volume] fun y =>
      (wavePacketPullback p R b (fun z => Φ (wavePacketMove R a v s z)) y : ℂ))
    (hu' : u' =ᵐ[volume] fun y =>
      (wavePacketPullback p R b (wavePacketFlowDeriv R a v Φ) y : ℂ)) : HasDerivAt u u' 0 := by
  refine hasDerivAt_wavePacket_lp (K := tsupport b) hbc
    (F := fun s y => (wavePacketPullback p R b (fun z => Φ (wavePacketMove R a v s z)) y : ℂ))
    (F' := fun s y => (wavePacketPullback p R b
      (fun z => wavePacketFlowDeriv R a v Φ (wavePacketMove R a v s z)) y : ℂ))
    ?_ (fun s y => ?_) (fun s y hy => ?_) hu ?_
  · exact Complex.continuous_ofReal.comp (continuous_wavePacketPullback
      (Φ := fun s z => wavePacketFlowDeriv R a v Φ (wavePacketMove R a v s z))
      hb hbR ((continuous_wavePacketFlowDeriv hΦ).comp (continuous_wavePacketMove R a v)))
  · exact (((hasDerivAt_wavePacketMove hΦ _ s).const_mul _).const_mul _).ofReal_comp
  · rw [wavePacketPullback_eq_zero hy, Complex.ofReal_zero]
  · refine hu'.trans (Eventually.of_forall fun y => ?_)
    simp only [wavePacketMove_zero]

/-- Lemma 5.5, the bound of the commutators `[Y, S₀]`: the derivative of the pairing of two smooth
fields with the test of one chart, along a translation of the line with speed at most one and a
scaled rotation with vector of length at most one. The constant `C₀` is numerical. -/
theorem exists_wavePacketChart_drift : ∃ C₀ ≥ (0 : ℝ), ∀ {N : ℕ} {Λ σ G η CA κ R d a : ℝ}
    {v : Space} {f : AngularIndex N → {l : ℤ // l ≠ 0} → Space → ℂ} {c : Space → ℝ}
    {A D' : C(OuterTorus, Op)}, IsWavePacketTest N Λ σ f R d c CA κ A D' →
    IsWavePacketRegular CA A → IsWavePacketCutoff G η d c → 1 ≤ d → 12 * d ≤ R →
    |a| ≤ 1 → ‖v‖ ≤ 1 → ∀ (hR : 0 < R) (p : UnitSphere) (θ : OuterTorus)
    {Φ Ψ : ℝ × Space → ℝ}, ContDiff ℝ ∞ Φ → ContDiff ℝ ∞ Ψ → ∀ {u w : ℝ → Shell[R]},
    (∀ s, u s =ᵐ[(physicalSphereArea R).prod (volume : Measure ℝ)]
      fun z => (Φ (wavePacketMove R a v s (z.2, z.1)) : ℂ)) →
    (∀ s, w s =ᵐ[(physicalSphereArea R).prod (volume : Measure ℝ)]
      fun z => (Ψ (wavePacketMove R a v s (z.2, z.1)) : ℂ)) →
    ∃ L : ℂ, HasDerivAt (fun s => ⟪wavePacketChart hR p (6 * d) (w s),
        A θ (wavePacketChart hR p (6 * d) (u s))⟫_ℂ) L 0 ∧
      ‖L‖ ≤ C₀ * CA * (‖wavePacketChart hR p (6 * d) (w 0)‖ *
        ‖wavePacketChart hR p (6 * d) (u 0)‖) := by
  obtain ⟨B₁, hB₁, hb₁⟩ := exists_wavePacketCoefficient_jets 10
  obtain ⟨B₂, hB₂, hb₂⟩ := exists_fderiv_wavePacketHalfDensity_le
  let C₀ : ℝ := max B₁ (3 * B₂)
  have hC₀ : 0 ≤ C₀ := (zero_le_one.trans hB₁).trans (le_max_left _ _)
  refine ⟨11 * C₀, by positivity, ?_⟩
  intro N Λ σ G η CA κ R d a v f c A D' h hr hc hd hdR ha hv hR p θ Φ Ψ hΦ hΨ u w hu hw
  have hR₁ : 1 ≤ R := by linarith only [hd, hdR]
  have hCA : 0 ≤ CA := (norm_nonneg _).trans (h.norm_le θ)
  obtain ⟨b, hb⟩ := hc.exists_enlarged hd
  have hbR (y : Space) (hy : y ∈ tsupport b) : ‖wavePacketAngular y‖ < R := by
    linarith only [hd, hdR, hb.angular y hy]
  have key {Φ : ℝ × Space → ℝ} (hΦ : ContDiff ℝ ∞ Φ) {u : ℝ → Shell[R]}
      (hu : ∀ s, u s =ᵐ[(physicalSphereArea R).prod (volume : Measure ℝ)]
        fun z => (Φ (wavePacketMove R a v s (z.2, z.1)) : ℂ)) :
      ∃ (g : S) (g' : L²) (γ : ℝ → L²), γ 0 = e g ∧ HasDerivAt γ g' 0 ∧
        (∀ s, ∀ᵐ y, y ∈ tsupport c → wavePacketChart hR p (6 * d) (u s) y = γ s y) ∧
        ‖e g‖ ≤ ‖wavePacketChart hR p (6 * d) (u 0)‖ ∧
        ∀ᵐ y, y ∈ tsupport c → ‖g' y - ∑ j, wavePacketCoefficient p R a v j y *
          fderiv ℝ g y (EuclideanSpace.basisFun (Fin 3) ℝ j)‖ ≤ C₀ * ‖g y‖ := by
    have hs (s : ℝ) : ∃ g : S, ∀ y, g y =
        (wavePacketPullback p R b (fun z => Φ (wavePacketMove R a v s z)) y : ℂ) :=
      exists_wavePacket_schwartz (contDiff_wavePacketPullback_slice hb.smooth hbR
        (hΦ.comp (contDiff_wavePacketMove R a v s))) (hasCompactSupport_wavePacketPullback hb.compact _)
    choose g hg using hs
    have hge (s : ℝ) : e (g s) =ᵐ[volume] fun y =>
        (wavePacketPullback p R b (fun z => Φ (wavePacketMove R a v s z)) y : ℂ) :=
      (coeFn_shellWaveEmbedding (g s)).trans (Eventually.of_forall (hg s))
    obtain ⟨g', hg'⟩ := exists_wavePacketPullback_lp (p := p) hb.smooth.continuous hb.compact hbR
      (continuous_wavePacketFlowDeriv (R := R) (a := a) (v := v) hΦ)
    have hread (s : ℝ) := hb.read (p := p) hc.angular hd hdR hR (hu s) (hge s)
    refine ⟨g 0, g', fun s => e (g s), rfl, hasDerivAt_wavePacketPullback_move
      hb.smooth.continuous hb.compact hbR hΦ hge hg', fun s => (hread s).1, (hread 0).2, ?_⟩
    filter_upwards [hg'] with y h₁ hy
    have hy₂ : 2 * ‖wavePacketAngular y‖ < R := by
      linarith only [hd, hdR, hc.angular y hy]
    have hg₀ (y : Space) : g 0 y = (wavePacketPullback p R b Φ y : ℂ) := by
      rw [hg]
      simp only [wavePacketMove_zero]
    rw [h₁]
    refine (norm_wavePacketPullback_deriv_sub_le hR hy₂ ha hv (hb₂ hR₁ y hy₂) (hb.one y hy) hΦ
      hg₀).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  obtain ⟨g, g', γ, hγ₀, hγ, hγr, hgn, hge⟩ := key hΦ hu
  obtain ⟨k, k', δ, hδ₀, hδ, hδr, hkn, hke⟩ := key hΨ hw
  have hA : HasDerivAt (fun s => A θ (γ s)) (A θ g') 0 :=
    ((A θ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hγ
  have hi := hδ.inner ℂ hA
  refine ⟨_, hi.congr_of_eventuallyEq (Eventually.of_forall fun s =>
    h.inner_congr θ (hγr s) (hδr s)), ?_⟩
  rw [hγ₀, hδ₀, add_comm]
  refine (h.norm_skew_le hr θ (α := wavePacketCoefficient p R a v)
    (hasTemperateGrowth_wavePacketCoefficient hR₁ ha hv) (conj_wavePacketCoefficient p R a v)
    (C₀ := C₀) (fun j i hi y => (hb₁ hR₁ ha hv j i hi y).trans (le_max_left _ _)) hge hke).trans ?_
  calc
    11 * CA * C₀ * (‖e k‖ * ‖e g‖) ≤ 11 * CA * C₀ * (‖wavePacketChart hR p (6 * d) (w 0)‖ *
        ‖wavePacketChart hR p (6 * d) (u 0)‖) := by gcongr
    _ = _ := by ring

end NLW
