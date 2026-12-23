module

public import NLW.Radial.WavePacketActualField
public import NLW.Radial.WavePacketActualLocality

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The wave test of one chart for a field on the shell

Lemma 5.5, one density chart. The test of a chart is applied to `U = ∂ₓ F` and paired with the load
`∂_Ω ∂ₓ F + ¼ Δ_* F`, where `Δ_*` is the Laplacian of the sphere of radius `R`. The pairing is
compared with `(2 Re ⟪v, A u⟫ + Re ⟪u, D' u⟫) / 2`, formally half the derivative of the flux `Re ⟪u,
A u⟫` along the torus flow, minus `σ` times the form of the waves, up to the defect of the test.
Input and load are read only for radial coordinates in an open set which contains those of the
support of the cutoff. This comparison holds under the hypotheses of `IsWavePacketTest.exists_flux`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace SchwartzMap Topology

namespace NLW

local notation "S" => 𝓢(Space, ℂ)
local notation "CM" => SchwartzMap.smulLeftCLM ℂ
local notation "e" => shellWaveEmbedding
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²
local notation "Shell[" J "]" => Lp ℂ 2 (Measure.prod (physicalSphereArea J) (volume : Measure ℝ))

theorem coeFn_shellWaveEmbedding (u : S) : e u =ᵐ[volume] u :=
  u.coeFn_toLp (by norm_num : (2 : ENNReal) ≠ 0) volume

/-- The load `∂_Ω ∂ₓ F + ¼ Δ_* F` at a phase, from `V = ∂_Ω ∂ₓ F`. -/
@[expose] noncomputable def wavePacketLoad (R : ℝ) (F V : ℝ × Space → ℝ) (z : UnitSphere × ℝ) : ℝ :=
  V (z.2, z.1) + 4⁻¹ * ((R ^ 2)⁻¹ * sphericalLaplaceAt (fun y => F (z.2, y)) z.1)

variable {N : ℕ} {Λ σ D cW η G CA κ R d : ℝ} {a : AngularIndex N → {l : ℤ // l ≠ 0} → Space → ℂ}
  {c b : Space → ℝ} {A D' : C(OuterTorus, Op)} {O : Set ℝ} {p : UnitSphere}

/-- The chart representative of a shell field which is known for radial coordinates in `O`. -/
theorem wavePacketChart_read (hR : 0 < R) {r : ℝ} (hr : r ≤ R) (u : Shell[R])
    {f : UnitSphere × ℝ → ℂ}
    (hf : ∀ᵐ z ∂(physicalSphereArea R).prod (volume : Measure ℝ), z.2 ∈ O → u z = f z) :
    ∀ᵐ v : Space, (v 0 ∈ O → ‖wavePacketAngular v‖ < r → wavePacketChart hR p r u v =
      (wavePacketHalfDensity R v : ℂ) * f (wavePacketPoint p R v)) := by
  classical
  let f' : UnitSphere × ℝ → ℂ := fun z => if z.2 ∈ O then f z else u z
  have hf' : u =ᵐ[(physicalSphereArea R).prod (volume : Measure ℝ)] f' := by
    filter_upwards [hf] with z hz
    by_cases h : z.2 ∈ O
    · exact (hz h).trans (ite_eq_left h).symm
    · exact (ite_eq_right h).symm
  filter_upwards [wavePacketChart_ae hR hr (p := p) u hf'] with v hv h₀ hd
  rw [hv, ite_eq_left hd]
  exact congrArg _ (ite_eq_left (show (wavePacketPoint p R v).2 ∈ O from h₀))

/-- The family of a test takes values supported by the cutoff, in the weak sense. -/
theorem IsWavePacketTest.inner_congr (h : IsWavePacketTest N Λ σ a R d c CA κ A D')
    (θ : OuterTorus) {u u' v v' : L²} (hu : ∀ᵐ y, y ∈ tsupport c → u y = u' y)
    (hv : ∀ᵐ y, y ∈ tsupport c → v y = v' y) : ⟪v, A θ u⟫_ℂ = ⟪v', A θ u'⟫_ℂ := by
  have key {u u' : L²} (hu : ∀ᵐ y, y ∈ tsupport c → u y = u' y) : A θ u = A θ u' := by
    rw [← sub_eq_zero, ← map_sub]
    refine h.reads θ _ ?_
    filter_upwards [hu, Lp.coeFn_sub u u'] with y h₁ h₂ hy
    rw [h₂, Pi.sub_apply, h₁ hy, sub_self]
  rw [key hu, ← h.symm, key hv, h.symm]

/-- The load of a chart: on the support of `c` it is the pullback of `V` plus the chart
operator applied to the pullback of `F`. -/
theorem wavePacketChart_load_read (hd : 1 ≤ d) (hdR : 12 * d ≤ R)
    (hc : ∀ y ∈ tsupport c, ‖wavePacketAngular y‖ ≤ 5 * d) (hcO : ∀ y ∈ tsupport c, y 0 ∈ O)
    (hb : ContDiff ℝ ∞ b) (hbs : ∀ y ∈ tsupport b, ‖wavePacketAngular y‖ < R)
    (hbo : ∀ y ∈ tsupport c, b =ᶠ[𝓝 y] 1) {F V : ℝ × Space → ℝ} (hF : ContDiff ℝ ∞ F) {f : S}
    (hf : ∀ y, f y = (wavePacketPullback p R b F y : ℂ)) {v : L²}
    (hv : v =ᵐ[volume] fun y => (wavePacketPullback p R b V y : ℂ)) (hR : 0 < R) (l : Shell[R])
    (hl : ∀ᵐ z ∂(physicalSphereArea R).prod (volume : Measure ℝ), z.2 ∈ O →
      l z = (wavePacketLoad R F V z : ℂ)) :
    ∀ᵐ y, y ∈ tsupport c → wavePacketChart hR p (6 * d) l y =
      (v + e (-(1 / 4 : ℂ) • wavePacketLaplacian R d f)) y := by
  filter_upwards [wavePacketChart_read (p := p) (r := 6 * d) hR (by linarith only [hd, hdR]) l hl, hv,
    coeFn_shellWaveEmbedding (-(1 / 4 : ℂ) • wavePacketLaplacian R d f),
    Lp.coeFn_add v (e (-(1 / 4 : ℂ) • wavePacketLaplacian R d f))] with y h₁ h₂ h₃ h₄ hy
  have hyd := hc y hy
  have hyR : ‖wavePacketAngular y‖ < R := by linarith only [hd, hdR, hyd]
  rw [h₁ (hcO y hy) (by linarith only [hd, hyd]), h₄, Pi.add_apply, h₂, h₃,
    smul_apply, wavePacketLaplacian_pullback hd hdR hb hbs hF hf (hbo y hy) hyd,
    wavePacketPullback, (hbo y hy).self_of_nhds, Pi.one_apply, one_mul, wavePacketLoad,
    show ((wavePacketPoint p R y).1 : Space) = wavePacketDirection p R y from
      coe_frameChartDirection hyR, show (wavePacketPoint p R y).2 = y 0 from rfl]
  push_cast
  rw [smul_eq_mul]
  ring

/-- The form of the waves on a chart is the form over the region of the sphere. -/
theorem integral_wavePacketWave_chart (ha : IsWavePacketAmplitude N Λ D cW η a)
    (hd : 1 ≤ d) (hdR : 12 * d ≤ R) (hone : ∀ i l y, a i l y ≠ 0 → c y = 1) {w : S}
    (hR : 0 < R) (u : Shell[R])
    (hw : ∀ᵐ y, y ∈ tsupport c → wavePacketChart hR p (6 * d) u y = w y) (θ : OuterTorus) :
    ∫ y, (wavePacketWave N Λ a θ y).re * ‖w y‖ ^ 2 =
      ∫ z in wavePacketRegion p R (6 * d) ×ˢ (univ : Set ℝ),
        (wavePacketWave N Λ a θ (wavePacketCoordinates p R z)).re * ‖u z‖ ^ 2
          ∂(physicalSphereArea R).prod (volume : Measure ℝ) := by
  have hcoord : Continuous (wavePacketCoordinates p R) := by
    have h₁ : Continuous fun z : UnitSphere × ℝ => frameProjection p (R • (z.1 : Space)) :=
      (contDiff_frameProjection (n := 0) p).continuous.comp
        ((continuous_subtypeVal.comp continuous_fst).const_smul R)
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    exacts [continuous_snd, h₁.fst, h₁.snd]
  have hm : Measurable fun z : UnitSphere × ℝ =>
      (wavePacketWave N Λ a θ (wavePacketCoordinates p R z)).re :=
    (Complex.continuous_re.comp (ha.continuous_wave.comp
      (continuous_const.prodMk hcoord))).measurable
  rw [← integral_wavePacketChart hR (by linarith only [hd, hdR]) u hm]
  refine integral_congr_ae ?_
  filter_upwards [hw, wavePacketChart_ae hR (r := 6 * d) (p := p) (by linarith only [hd, hdR]) u
    (EventuallyEq.refl _ _)] with y hy hy'
  by_cases hzero : ∀ i l, a i l y = 0
  · by_cases hyR : ‖wavePacketAngular y‖ < 6 * d
    · rw [wavePacketCoordinates_point hR (by linarith only [hd, hdR, hyR]),
        wavePacketWave_eq_zero θ hzero, Complex.zero_re, zero_mul, zero_mul]
    · rw [hy', ite_eq_right hyR, wavePacketWave_eq_zero θ hzero, Complex.zero_re, norm_zero]
      ring
  · push Not at hzero
    obtain ⟨i, l, hil⟩ := hzero
    have hyc : y ∈ tsupport c := subset_tsupport c (by
      rw [Function.mem_support, hone i l y hil]
      exact one_ne_zero)
    have hyR : ‖wavePacketAngular y‖ < 6 * d ∨ w y = 0 := by
      by_contra! h
      exact h.2 (by rw [← hy hyc, hy', ite_eq_right (not_lt.2 h.1)])
    rw [hy hyc]
    rcases hyR with hyR | hyR
    · rw [wavePacketCoordinates_point hR (by linarith only [hd, hdR, hyR])]
    · rw [hyR, norm_zero]
      ring

private theorem flux_scalar (v : ℝ) {l D W σ κ X : ℝ} (h : |2 * l - D + 2 * σ * W| ≤ κ * X) :
    |v + l + σ * W - (2 * v + D) / 2| ≤ κ / 2 * X := by
  rw [abs_le] at h ⊢
  constructor <;> linarith only [h.1, h.2]

/-- Lemma 5.5 on one chart, for a field on the shell. There are continuous families `u`, `v` in `L²`
of the chart such that `v` is the derivative of `u` along the torus flow and, at each phase, the
pairing of the load with the test, plus `σ` times the form of the waves over the region of the
chart, differs from `(2 Re ⟪v, A u⟫ + Re ⟪u, D' u⟫) / 2` by at most `κ / 2` times the squared `L²`
norm of the chart pullback of `w`. The expression is formally half the derivative of the flux `Re
⟪u, A u⟫`; that derivative is not part of the conclusion. In the proof `u` is the pullback of `∂ₓ F`
with an enlarged cutoff, but the conclusion does not record this. -/
theorem IsWavePacketTest.exists_flux (h : IsWavePacketTest N Λ σ a R d c CA κ A D') (hκ : 0 ≤ κ)
    (ha : IsWavePacketAmplitude N Λ D cW η a) (hc : IsWavePacketCutoff G η d c)
    (hone : ∀ i l y, a i l y ≠ 0 → c y = 1) (hd : 1 ≤ d) (hdR : 12 * d ≤ R) (hR : 0 < R)
    (hO : IsOpen O) (hcO : ∀ y ∈ tsupport c, y 0 ∈ O) (p : UnitSphere)
    {F U V : OuterTorus → ℝ × Space → ℝ}
    (hF : IsWavePacketField ((2 * Real.pi)⁻¹ • angularTime N) F U V) :
    ∃ u v : C(OuterTorus, L²),
      (∀ θ, HasDerivAt (fun t => u (θ + outerPhaseShift ((2 * Real.pi)⁻¹ • angularTime N) t))
        (v θ) 0) ∧
      ∀ (θ : OuterTorus) (w l : Shell[R]),
        (∀ᵐ z ∂(physicalSphereArea R).prod (volume : Measure ℝ), z.2 ∈ O →
          w z = (U θ (z.2, z.1) : ℂ)) →
        (∀ᵐ z ∂(physicalSphereArea R).prod (volume : Measure ℝ), z.2 ∈ O →
          l z = (wavePacketLoad R (F θ) (V θ) z : ℂ)) →
        |(⟪wavePacketChart hR p (6 * d) l, A θ (wavePacketChart hR p (6 * d) w)⟫_ℂ).re +
            σ * (∫ z in wavePacketRegion p R (6 * d) ×ˢ (univ : Set ℝ),
              (wavePacketWave N Λ a θ (wavePacketCoordinates p R z)).re * ‖w z‖ ^ 2
                ∂(physicalSphereArea R).prod (volume : Measure ℝ)) -
            (2 * (⟪v θ, A θ (u θ)⟫_ℂ).re + (⟪u θ, D' θ (u θ)⟫_ℂ).re) / 2| ≤
          κ / 2 * ‖wavePacketChart hR p (6 * d) w‖ ^ 2 := by
  obtain ⟨b, hb, hbc, hbs, hb₁, hbo⟩ := exists_wavePacket_enlarged hc.compact
    (W := {y : Space | y 0 ∈ O ∧ ‖wavePacketAngular y‖ < 6 * d})
    ((hO.preimage (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).continuous).inter
      (isOpen_lt wavePacketAngular.continuous.norm continuous_const))
    (fun y hy => ⟨hcO y hy, by linarith only [hd, hc.angular y hy]⟩)
  have hbR (y : Space) (hy : y ∈ tsupport b) : ‖wavePacketAngular y‖ < R := by
    linarith only [hd, hdR, (hbs hy).2]
  have hf (θ : OuterTorus) : ∃ f : S, ∀ y, f y = (wavePacketPullback p R b (F θ) y : ℂ) :=
    exists_wavePacket_schwartz (contDiff_wavePacketPullback_slice hb hbR (hF.smooth θ))
      (hasCompactSupport_wavePacketPullback hbc _)
  have hu (θ : OuterTorus) : ∃ f : S, ∀ y, f y = (wavePacketPullback p R b (U θ) y : ℂ) :=
    exists_wavePacket_schwartz (contDiff_wavePacketPullback_slice hb hbR (hF.smooth_radial θ))
      (hasCompactSupport_wavePacketPullback hbc _)
  have hv (θ : OuterTorus) : ∃ v : L²,
      v =ᵐ[volume] fun y => (wavePacketPullback p R b (V θ) y : ℂ) :=
    exists_wavePacketPullback_lp hb.continuous hbc hbR
      (hF.continuous_flow.comp (Continuous.prodMk_right θ))
  choose f hf using hf
  choose u hu using hu
  choose v hv using hv
  have hue (θ : OuterTorus) : e (u θ) =ᵐ[volume] fun y => (wavePacketPullback p R b (U θ) y : ℂ) :=
    (coeFn_shellWaveEmbedding (u θ)).trans (Eventually.of_forall (hu θ))
  refine ⟨⟨fun θ => e (u θ), continuous_wavePacketPullback_lp hb.continuous hbc hbR
    hF.continuous_radial hue⟩, ⟨v, continuous_wavePacketPullback_lp hb.continuous hbc hbR
    hF.continuous_flow hv⟩, fun θ => hF.hasDerivAt_pullback hb.continuous hbc hbR hue hv θ,
    fun θ w l hw hl => ?_⟩
  have hread := wavePacketChart_read (p := p) (r := 6 * d) hR (by linarith only [hd, hdR]) w hw
  have hinput : ∀ᵐ y, y ∈ tsupport c → wavePacketChart hR p (6 * d) w y = u θ y := by
    filter_upwards [hread] with y h₁ hy
    have hyd := hc.angular y hy
    rw [h₁ (hcO y hy) (by linarith only [hd, hyd]), hu, wavePacketPullback,
      (hbo y hy).self_of_nhds, Pi.one_apply, one_mul,
      show ((wavePacketPoint p R y).1 : Space) = wavePacketDirection p R y from
        coe_frameChartDirection (by linarith only [hd, hdR, hyd]),
      show (wavePacketPoint p R y).2 = y 0 from rfl, Complex.ofReal_mul]
  have hinput' : ∀ᵐ y, y ∈ tsupport c → wavePacketChart hR p (6 * d) w y = (e (u θ) : L²) y := by
    filter_upwards [hinput, coeFn_shellWaveEmbedding (u θ)] with y h₁ h₂ hy
    rw [h₁ hy, h₂]
  have hload := wavePacketChart_load_read (p := p) hd hdR hc.angular hcO hb hbR hbo (hF.smooth θ)
    (hf θ) (hv θ) hR l hl
  have hnorm : ‖e (u θ)‖ ≤ ‖wavePacketChart hR p (6 * d) w‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hread, hue θ] with y h₁ h₂
    rw [h₂]
    by_cases hy : y ∈ tsupport b
    · rw [h₁ (hbs hy).1 (hbs hy).2, wavePacketPullback,
        show ((wavePacketPoint p R y).1 : Space) = wavePacketDirection p R y from
          coe_frameChartDirection (hbR y hy), show (wavePacketPoint p R y).2 = y 0 from rfl,
        ← Complex.ofReal_mul, Complex.norm_real, Complex.norm_real, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb₁ y)
    · rw [wavePacketPullback_eq_zero hy, Complex.ofReal_zero, norm_zero]
      exact norm_nonneg _
  have hform := h.form θ (f θ) (u θ) (wavePacketLaplacian_cut_eq_zero hd hdR hc.temperate hbo
    (contDiff_wavePacketPullback_slice hb hbR (hF.smooth θ)) (hF.radial θ) (hf θ) (hu θ))
  rw [integral_wavePacketWave_chart ha hd hdR hone hR w hinput θ] at hform
  rw [h.inner_congr θ hinput' hload, inner_add_left, Complex.add_re]
  exact flux_scalar _ (hform.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) hκ))

end NLW
