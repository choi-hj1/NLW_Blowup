module

public import NLW.Radial.WavePacketActualDrift

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The commutator of the test of a chart with a coefficient, on a radial derivative

Lemma 5.5, the bound of `[S₀, e] ∂ₓ` (`S₀` is `𝒬` in the lemma). Let `E` be a function on the sphere
times the line which has on the support of the cutoff of a chart an extension `g` to the space of
the chart, with derivatives of order one to ten bounded by `δ`. Then the commutator of the test of
the chart with `E`, applied to a radial derivative of a field, is bounded by `δ` times the norm of
the field.
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff InnerProductSpace SchwartzMap Topology

namespace NLW

local notation "S" => 𝓢(Space, ℂ)
local notation "CM" => SchwartzMap.smulLeftCLM ℂ
local notation "e" => shellWaveEmbedding
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²
local notation "μ[" J "]" => Measure.prod (physicalSphereArea J) (volume : Measure ℝ)
local notation "Shell[" J "]" => Lp ℂ 2 μ[J]

/-- On the set `K` of the chart at `p` the function `E` agrees with a smooth function `g` on
the space of the chart whose derivatives of order one to ten are at most `δ`. -/
structure IsWavePacketExtension (p : UnitSphere) (R δ : ℝ) (K : Set Space)
    (E : UnitSphere × ℝ → ℝ) (g : Space → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  temperate : (fun y => (g y : ℂ)).HasTemperateGrowth
  bounded : ∃ B : ℝ, ∀ y, |g y| ≤ B
  jets : ∀ i, 1 ≤ i → i ≤ 10 → ∀ y, ‖iteratedFDeriv ℝ i (fun y => (g y : ℂ)) y‖ ≤ δ
  eq : ∀ y ∈ K, E (wavePacketPoint p R y) = g y

variable {N : ℕ} {Λ σ G η CA κ R d δ : ℝ} {f : AngularIndex N → {l : ℤ // l ≠ 0} → Space → ℂ}
  {c b g : Space → ℝ} {A D' : C(OuterTorus, Op)} {p : UnitSphere} {E : UnitSphere × ℝ → ℝ}

/-- The chart of the product of a field with the function `E`. -/
private theorem read_mul (hg : IsWavePacketExtension p R δ (tsupport c) E g)
    (hb : ∀ y ∈ tsupport c, b y = 1) (hc : ∀ y ∈ tsupport c, ‖wavePacketAngular y‖ ≤ 5 * d)
    (hd : 1 ≤ d) (hdR : 12 * d ≤ R) (hR : 0 < R) {Φ : ℝ × Space → ℝ} {u : Shell[R]}
    (hu : u =ᵐ[μ[R]] fun z => ((E z * Φ (z.2, z.1) : ℝ) : ℂ)) {w : L²}
    (hw : w =ᵐ[volume] fun y => (wavePacketPullback p R (fun y => g y * b y) Φ y : ℂ)) :
    ∀ᵐ y, y ∈ tsupport c → wavePacketChart hR p (6 * d) u y = w y := by
  filter_upwards [wavePacketChart_ae hR (r := 6 * d) (p := p) (by linarith only [hd, hdR]) u hu,
    hw] with y h₁ h₂ hy
  have hyd := hc y hy
  rw [h₁, ite_eq_left (show ‖wavePacketAngular y‖ < 6 * d by linarith only [hd, hyd]), h₂,
    wavePacketPullback, hb y hy, hg.eq y hy, show ((wavePacketPoint p R y).1 : Space) =
      wavePacketDirection p R y from coe_frameChartDirection (by linarith only [hd, hdR, hyd]),
    show (wavePacketPoint p R y).2 = y 0 from rfl]
  push_cast
  ring

/-- Lemma 5.5, the bound of `[S₀, e] ∂ₓ`: along a translation of the line the form of the commutator
of the test of a chart with `E` has a derivative bounded by `δ` times the norms of the fields. -/
theorem IsWavePacketTest.exists_gain (h : IsWavePacketTest N Λ σ f R d c CA κ A D')
    (hr : IsWavePacketRegular CA A) (hc : IsWavePacketCutoff G η d c) (hd : 1 ≤ d)
    (hdR : 12 * d ≤ R) (hR : 0 < R) (hδ : 0 ≤ δ)
    (hg : IsWavePacketExtension p R δ (tsupport c) E g) (θ : OuterTorus)
    {Φ Ψ : ℝ × Space → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ) {u uE : ℝ → Shell[R]}
    {w wE : Shell[R]}
    (hu : ∀ s, u s =ᵐ[μ[R]] fun z => (Φ (wavePacketMove R 1 0 s (z.2, z.1)) : ℂ))
    (huE : ∀ s, uE s =ᵐ[μ[R]] fun z =>
      ((E z * Φ (wavePacketMove R 1 0 s (z.2, z.1)) : ℝ) : ℂ))
    (hw : w =ᵐ[μ[R]] fun z => (Ψ (z.2, z.1) : ℂ))
    (hwE : wE =ᵐ[μ[R]] fun z => ((E z * Ψ (z.2, z.1) : ℝ) : ℂ)) :
    ∃ L : ℂ, HasDerivAt (fun s =>
        ⟪wavePacketChart hR p (6 * d) w, A θ (wavePacketChart hR p (6 * d) (uE s))⟫_ℂ -
          ⟪wavePacketChart hR p (6 * d) wE, A θ (wavePacketChart hR p (6 * d) (u s))⟫_ℂ) L 0 ∧
      ‖L‖ ≤ CA * δ * (‖wavePacketChart hR p (6 * d) w‖ * ‖wavePacketChart hR p (6 * d) (u 0)‖) := by
  have hCA : 0 ≤ CA := (norm_nonneg _).trans (h.norm_le θ)
  obtain ⟨b, hb⟩ := hc.exists_enlarged hd
  let b' : Space → ℝ := fun y => g y * b y
  have hb' : ContDiff ℝ ∞ b' := hg.smooth.mul hb.smooth
  have hbc' : HasCompactSupport b' := hb.compact.mul_left
  have hbR (y : Space) (hy : y ∈ tsupport b) : ‖wavePacketAngular y‖ < R := by
    linarith only [hd, hdR, hb.angular y hy]
  have hbR' (y : Space) (hy : y ∈ tsupport b') : ‖wavePacketAngular y‖ < R :=
    hbR y (tsupport_mul_subset_right hy)
  have hone (y : Space) (hy : y ∈ tsupport c) : b y = 1 := (hb.one y hy).self_of_nhds
  -- the Schwartz functions of the smooth fields
  have hschwartz {Φ : ℝ × Space → ℝ} (hΦ : ContDiff ℝ ∞ Φ) : ∃ φ : S, (∀ y, φ y =
      (wavePacketPullback p R b Φ y : ℂ)) ∧ e φ =ᵐ[volume] fun y =>
        (wavePacketPullback p R b Φ y : ℂ) := by
    obtain ⟨φ, hφ⟩ := exists_wavePacket_schwartz (contDiff_wavePacketPullback_slice hb.smooth hbR hΦ)
      (hasCompactSupport_wavePacketPullback hb.compact _)
    exact ⟨φ, hφ, (coeFn_shellWaveEmbedding φ).trans (Eventually.of_forall hφ)⟩
  obtain ⟨k, hk, hke⟩ := hschwartz hΨ
  obtain ⟨φ, hφ, hφe⟩ := hschwartz hΦ
  -- the curves in `L²`
  have hcurve {b : Space → ℝ} (hb : Continuous b) (hbc : HasCompactSupport b)
      (hbR : ∀ y ∈ tsupport b, ‖wavePacketAngular y‖ < R) : ∃ (γ : ℝ → L²) (γ' : L²),
      (∀ s, γ s =ᵐ[volume] fun y =>
        (wavePacketPullback p R b (fun z => Φ (wavePacketMove R 1 0 s z)) y : ℂ)) ∧
      (γ' =ᵐ[volume] fun y => (wavePacketPullback p R b (wavePacketFlowDeriv R 1 0 Φ) y : ℂ)) ∧
      HasDerivAt γ γ' 0 := by
    choose γ hγ using fun s : ℝ => exists_wavePacketPullback_lp (p := p) hb hbc hbR
      (hΦ.continuous.comp (contDiff_wavePacketMove R 1 0 s).continuous)
    obtain ⟨γ', hγ'⟩ := exists_wavePacketPullback_lp (p := p) hb hbc hbR
      (continuous_wavePacketFlowDeriv (R := R) (a := 1) (v := 0) hΦ)
    exact ⟨γ, γ', hγ, hγ', hasDerivAt_wavePacketPullback_move hb hbc hbR hΦ hγ hγ'⟩
  obtain ⟨γ, γ', hγ, hγ', hγd⟩ := hcurve hb.smooth.continuous hb.compact hbR
  obtain ⟨β, β', hβ, hβ', hβd⟩ := hcurve hb'.continuous hbc' hbR'
  have hku := hb.read (p := p) hc.angular hd hdR hR hw hke
  have hu₀ : u 0 =ᵐ[μ[R]] fun z => (Φ (z.2, z.1) : ℂ) := by
    refine (hu 0).trans (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [wavePacketMove_zero]
  have hφu := (hb.read (p := p) hc.angular hd hdR hR hu₀ hφe).2
  have hkE : ∀ᵐ y, y ∈ tsupport c → wavePacketChart hR p (6 * d) wE y =
      (e (CM (fun y => (g y : ℂ)) k) : L²) y := by
    have hq : (e (CM (fun y => (g y : ℂ)) k) : L²) =ᵐ[volume] fun y =>
        (wavePacketPullback p R (fun y => g y * b y) Ψ y : ℂ) := by
      refine (coeFn_shellWaveEmbedding _).trans (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [SchwartzMap.smulLeftCLM_apply_apply hg.temperate, hk, smul_eq_mul, wavePacketPullback,
        wavePacketPullback]
      push_cast
      ring
    exact read_mul hg hone hc.angular hd hdR hR hwE hq
  have hderiv : HasDerivAt (fun s => ⟪e k, A θ (β s)⟫_ℂ - ⟪e (CM (fun y => (g y : ℂ)) k), A θ (γ s)⟫_ℂ)
      (⟪e k, A θ β'⟫_ℂ - ⟪e (CM (fun y => (g y : ℂ)) k), A θ γ'⟫_ℂ) 0 := by
    have hA {γ : ℝ → L²} {γ' : L²} (hγ : HasDerivAt γ γ' 0) (x : L²) :
        HasDerivAt (fun s => ⟪x, A θ (γ s)⟫_ℂ) ⟪x, A θ γ'⟫_ℂ 0 :=
      (((innerSL ℂ x).comp (A θ)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hγ
    exact (hA hβd _).sub (hA hγd _)
  refine ⟨_, hderiv.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_), ?_⟩
  · have h₁ := read_mul hg hone hc.angular hd hdR hR (huE s) (hβ s)
    have h₂ := (hb.read (p := p) hc.angular hd hdR hR (hu s) (hγ s)).1
    exact congrArg₂ _ (h.inner_congr θ h₁ hku.1) (h.inner_congr θ h₂ hkE)
  -- the radial derivative on the support of the cutoff
  have hX (y : Space) (hy : y ∈ tsupport c) :
      (wavePacketPullback p R b (wavePacketFlowDeriv R 1 0 Φ) y : ℂ) =
        Complex.I * wavePacketMomentum 0 φ y := by
    obtain ⟨φ', hφ', _⟩ := hschwartz (Φ := wavePacketFlowDeriv R 1 0 Φ)
      ((hΦ.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const.prodMk
        (((smallCross 0).contDiff.comp contDiff_snd).const_smul R⁻¹)))
    have h₁ := wavePacketX_pullback (p := p) (R := R) (b := b) (F := Φ)
      (U := wavePacketFlowDeriv R 1 0 Φ) (contDiff_wavePacketPullback_slice hb.smooth hbR hΦ)
      (fun x y => ?_) hφ hφ' (hb.one y hy)
    · rw [← hφ', wavePacketMomentum_zero]
      have h₂ : wavePacketX φ y + Complex.I * φ' y = 0 := h₁
      linear_combination (-Complex.I) * h₂ + φ' y * Complex.I_mul_I
    · have hz : smallCross 0 y = 0 := by
        ext i
        rw [smallCross_apply]
        simp
      rw [wavePacketFlowDeriv, hz, smul_zero]
      exact ((hΦ.differentiable (by simp)) (x, y)).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))
  have hγ₁ : ∀ᵐ y, y ∈ tsupport c → γ' y = (Complex.I • e (wavePacketMomentum 0 φ) : L²) y := by
    filter_upwards [hγ', Lp.coeFn_smul Complex.I (e (wavePacketMomentum 0 φ)),
      coeFn_shellWaveEmbedding (wavePacketMomentum 0 φ)] with y h₁ h₂ h₃ hy
    rw [h₁, h₂, Pi.smul_apply, h₃, hX y hy, smul_eq_mul]
  have hβ₁ : ∀ᵐ y, y ∈ tsupport c → β' y =
      (Complex.I • e (CM (fun y => (g y : ℂ)) (wavePacketMomentum 0 φ)) : L²) y := by
    filter_upwards [hβ', Lp.coeFn_smul Complex.I (e (CM (fun y => (g y : ℂ))
      (wavePacketMomentum 0 φ))), coeFn_shellWaveEmbedding (CM (fun y => (g y : ℂ))
        (wavePacketMomentum 0 φ))] with y h₁ h₂ h₃ hy
    rw [h₁, h₂, Pi.smul_apply, h₃, SchwartzMap.smulLeftCLM_apply_apply hg.temperate, smul_eq_mul,
      smul_eq_mul, mul_left_comm, ← hX y hy, wavePacketPullback, wavePacketPullback,
      show b' y = g y * b y from rfl]
    push_cast
    ring
  have hself {x : L²} : ∀ᵐ y, y ∈ tsupport c → x y = x y := Eventually.of_forall fun _ _ => rfl
  rw [h.inner_congr θ hβ₁ hself, h.inner_congr θ hγ₁ hself, map_smul, map_smul, inner_smul_right,
    inner_smul_right, ← mul_sub, norm_mul, Complex.norm_I, one_mul]
  obtain ⟨B, hB⟩ := hg.bounded
  refine (hr.coefficient θ 0 hg.temperate (fun y => Complex.conj_ofReal _) (Ka := B)
    (fun y => by rw [Complex.norm_real]; exact hB y) hδ hg.jets φ k).trans ?_
  gcongr
  exact hku.2

end NLW
