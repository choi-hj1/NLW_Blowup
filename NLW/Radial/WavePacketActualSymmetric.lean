module

public import NLW.Radial.WavePacketActualAmplitude

import all NLW.Angular.SphericalChartConjugation
import all NLW.Angular.SphericalWaveMetricError
import all NLW.Angular.SlowAmplitudeCancellation
import all NLW.Radial.JoinedMiddleHarmonics
import all NLW.Radial.JoinedWavePairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The angular operator of a chart against the chart cutoff

Lemma 5.5. In density coordinates the scaled negative spherical Laplacian is symmetric. Its extended
coefficients agree with the spherical ones on the closed disk of radius `5d`, and symmetry of the
extended operator is proved here against fields cut off in that disk (a sufficient condition), under
the hypotheses of `inner_wavePacket_angular_cutoff`. This is enough for the pairing of the wave
test, whose middle multiplier carries the chart cutoff on both sides. The coefficients there come
from the divergence form `R⁻² ∂ᵢ(zᵢ zⱼ ∂ⱼ) + V`.
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff FourierTransform InnerProductSpace SchwartzMap Topology

namespace NLW

local notation "S" => 𝓢(Space, ℂ)
local notation "End" => Module.End ℂ S
local notation "FM" => SchwartzMap.fourierMultiplierCLM ℂ
local notation "CM" => SchwartzMap.smulLeftCLM ℂ
local notation "e" => shellWaveEmbedding
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b[" j "]" => EuclideanSpace.basisFun (Fin 3) ℝ j
local notation "m[" v "]" => waveMomentumSymbol v

/-- The angular coordinates `(v₁, v₂)` of a point `(v₀, v₁, v₂)` of the chart. -/
@[expose] noncomputable def wavePacketAngular : Space →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun j : Fin 2 => v j.succ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

@[simp] theorem wavePacketAngular_apply (v : Space) (j : Fin 2) :
    wavePacketAngular v j = v j.succ := rfl

theorem norm_wavePacketAngular_le : ‖wavePacketAngular‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  simp only [wavePacketAngular_apply]
  rw [Fin.sum_univ_succ (n := 2)]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem wavePacketAngular_radial : wavePacketAngular (b[0]) = 0 := by
  ext j
  simp

theorem inner_wavePacket_momentum (v : Space) (f g : S) :
    ⟪e (FM (m[v]) f), e g⟫_ℂ = ⟪e f, e (FM (m[v]) g)⟫_ℂ :=
  inner_wave_realFourierMultiplier (a := fun ξ => (2 * Real.pi) * inner ℝ ξ v)
    (waveMomentumSymbol_hasTemperateGrowth v) f g

theorem inner_wavePacketX (f g : S) :
    ⟪e (wavePacketX f), e g⟫_ℂ = ⟪e f, e (wavePacketX g)⟫_ℂ := inner_wavePacket_momentum _ f g

theorem inner_wavePacketY (j : Fin 2) (f g : S) :
    ⟪e (wavePacketY j f), e g⟫_ℂ = ⟪e f, e (wavePacketY j g)⟫_ℂ := inner_wavePacket_momentum _ f g

theorem inner_wavePacketK (f g : S) :
    ⟪e (wavePacketK f), e g⟫_ℂ = ⟪e f, e (wavePacketK g)⟫_ℂ := by
  have h (j : Fin 2) : ⟪e (wavePacketY j (wavePacketY j f)), e g⟫_ℂ =
      ⟪e f, e (wavePacketY j (wavePacketY j g))⟫_ℂ := by
    rw [inner_wavePacketY, inner_wavePacketY]
  change ⟪e (wavePacketY 0 (wavePacketY 0 f) + wavePacketY 1 (wavePacketY 1 f)), e g⟫_ℂ =
    ⟪e f, e (wavePacketY 0 (wavePacketY 0 g) + wavePacketY 1 (wavePacketY 1 g))⟫_ℂ
  rw [map_add, map_add, inner_add_left, inner_add_right, h, h]

/-- Multiplication by a real temperate coefficient is symmetric. -/
theorem inner_wavePacket_mul {r : Space → ℂ} (hr : r.HasTemperateGrowth)
    (h : ∀ y, conj (r y) = r y) (f g : S) :
    ⟪e (CM r f), e g⟫_ℂ = ⟪e f, e (CM r g)⟫_ℂ :=
  inner_joinedMiddle_mul hr hr (fun y => (h y).symm) f g

/-- The value of a momentum of a Schwartz function. -/
theorem wavePacket_momentum_apply (v : Space) (f : S) (y : Space) :
    FM (m[v]) f y = -Complex.I * fderiv ℝ (f : Space → ℂ) y v := by
  rw [waveMomentumSymbol_apply_eq_shiftMomentumDerivation, shift_momentum_derivation_apply]

/-- A momentum is local. -/
theorem wavePacketY_eventuallyEq_zero (j : Fin 2) {f : S} {y : Space}
    (hf : (f : Space → ℂ) =ᶠ[𝓝 y] 0) : (wavePacketY j f : Space → ℂ) =ᶠ[𝓝 y] 0 := by
  filter_upwards [hf.eventuallyEq_nhds] with x hx
  change FM (m[b[j.succ]]) f x = 0
  rw [wavePacket_momentum_apply, hx.fderiv_eq]
  simp

private noncomputable def wavePacketMonomial (i j : Fin 2) (y : Space) : ℂ :=
  ((y i.succ * y j.succ : ℝ) : ℂ)

private theorem wavePacketMonomial_temperate (i j : Fin 2) :
    (wavePacketMonomial i j).HasTemperateGrowth := by
  have h (k : Fin 3) : (fun y : Space => y k).HasTemperateGrowth :=
    (EuclideanSpace.proj k : Space →L[ℝ] ℝ).hasTemperateGrowth
  exact Complex.hasTemperateGrowth_ofReal.comp ((h i.succ).mul (h j.succ))

private theorem fderiv_wavePacketMonomial (i j : Fin 2) (y : Space) :
    fderiv ℝ (wavePacketMonomial i j) y (b[i.succ]) =
      ((y j.succ + (if i = j then y i.succ else 0) : ℝ) : ℂ) := by
  let q (k : Fin 3) : Space →L[ℝ] ℝ := EuclideanSpace.proj k
  have h : HasFDerivAt (fun y : Space => y i.succ * y j.succ)
      (y i.succ • q j.succ + y j.succ • q i.succ) y :=
    (q i.succ).hasFDerivAt.mul (q j.succ).hasFDerivAt
  have h' := (Complex.ofRealCLM.hasFDerivAt.comp y h).fderiv
  change fderiv ℝ (fun y : Space => ((y i.succ * y j.succ : ℝ) : ℂ)) y (b[i.succ]) = _
  change fderiv ℝ (fun y : Space => ((y i.succ * y j.succ : ℝ) : ℂ)) y = _ at h'
  rw [h']
  change ((y i.succ * (b[i.succ]) j.succ + y j.succ * (b[i.succ]) i.succ : ℝ) : ℂ) = _
  congr 1
  by_cases hij : i = j
  · subst hij
    simp
  · have hij' : j ≠ i := fun h => hij h.symm
    simp [hij, hij', Fin.succ_inj]

/-- The divergence form of the metric discrepancy. -/
private noncomputable def wavePacketDivergence (R d : ℝ) : End :=
  (-((R ^ 2)⁻¹ : ℝ) : ℂ) • (∑ i, ∑ j,
    wavePacketY i * (CM (wavePacketMonomial i j)).toLinearMap * wavePacketY j) +
    (CM (liftedWaveMetricCoefficient wavePacketAngular R d .zeroth)).toLinearMap

private theorem wavePacketDivergence_apply (R d : ℝ) {hg : (liftedWaveMetricCoefficient
      wavePacketAngular R d .zeroth).HasTemperateGrowth} (f : S) (y : Space) :
    wavePacketDivergence R d f y =
      (-((R ^ 2)⁻¹ : ℝ) : ℂ) * ∑ i, ∑ j, (wavePacketMonomial i j y *
          wavePacketY i (wavePacketY j f) y -
        Complex.I * ((y j.succ + (if i = j then y i.succ else 0) : ℝ) : ℂ) * wavePacketY j f y) +
      liftedWaveMetricCoefficient wavePacketAngular R d .zeroth y * f y := by
  have h (i j : Fin 2) : (wavePacketY i * (CM (wavePacketMonomial i j)).toLinearMap *
      wavePacketY j : End) = (CM (wavePacketMonomial i j)).toLinearMap * wavePacketY i *
        wavePacketY j + (-Complex.I) •
          ((CM (fun y => fderiv ℝ (wavePacketMonomial i j) y (b[i.succ]))).toLinearMap *
            wavePacketY j) := by
    have h := wavePacket_momentum_mul_commutator (b[i.succ]) (wavePacketMonomial_temperate i j)
    change wavePacketY i * _ - _ * wavePacketY i = _ at h
    rw [sub_eq_iff_eq_add'] at h
    rw [h, add_mul, smul_mul_assoc]
  have ht (i j : Fin 2) := hasTemperateGrowth_wavePacket_fderiv (wavePacketMonomial_temperate i j)
    (b[i.succ])
  unfold wavePacketDivergence
  simp only [h]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, add_apply, smul_apply,
    sum_apply]
  have h₁ (i j : Fin 2) : ((CM (wavePacketMonomial i j)).toLinearMap * wavePacketY i *
      wavePacketY j : End) f y = wavePacketMonomial i j y * wavePacketY i (wavePacketY j f) y :=
    SchwartzMap.smulLeftCLM_apply_apply (wavePacketMonomial_temperate i j) _ y
  have h₂ (i j : Fin 2) : ((CM (fun y => fderiv ℝ (wavePacketMonomial i j) y
      (b[i.succ]))).toLinearMap * wavePacketY j : End) f y =
      ((y j.succ + (if i = j then y i.succ else 0) : ℝ) : ℂ) * wavePacketY j f y :=
    (SchwartzMap.smulLeftCLM_apply_apply (ht i j) _ y).trans (by
      rw [fderiv_wavePacketMonomial, smul_eq_mul])
  have h₃ : (CM (liftedWaveMetricCoefficient wavePacketAngular R d .zeroth)).toLinearMap f y =
      liftedWaveMetricCoefficient wavePacketAngular R d .zeroth y * f y :=
    SchwartzMap.smulLeftCLM_apply_apply hg _ y
  simp only [h₁, h₂, h₃, smul_eq_mul]
  congr 2
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem wavePacketMetric_apply {R d : ℝ} (hd : 1 ≤ d) (hR : 12 * d ≤ R) (f : S)
    (y : Space) :
    wavePacketMetric wavePacketAngular R d f y =
      ∑ t, liftedWaveMetricCoefficient wavePacketAngular R d (wavePacketTerm t) y *
        wavePacketWord (wavePacketTerm t) f y := by
  unfold wavePacketMetric
  rw [LinearMap.sum_apply, sum_apply]
  exact Finset.sum_congr rfl fun t _ => SchwartzMap.smulLeftCLM_apply_apply
    (hasTemperateGrowth_liftedWaveMetricCoefficient _ norm_wavePacketAngular_le hd hR _) _ y

private theorem wavePacketMetric_eq_divergence {R d : ℝ} (hd : 1 ≤ d) (hR : 12 * d ≤ R) (f : S)
    {y : Space} (hy : ‖wavePacketAngular y‖ ≤ 5 * d ∨ (f : Space → ℂ) =ᶠ[𝓝 y] 0) :
    wavePacketMetric wavePacketAngular R d f y = wavePacketDivergence R d f y := by
  have hg := hasTemperateGrowth_liftedWaveMetricCoefficient wavePacketAngular
    norm_wavePacketAngular_le hd hR .zeroth
  rw [wavePacketMetric_apply hd hR, wavePacketDivergence_apply R d (hg := hg)]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.univ_unique, Finset.sum_singleton,
    wavePacketTerm, wavePacketWord]
  have hw₂ (i j : Fin 2) : (-(wavePacketY i * wavePacketY j) : End) f y =
      -(wavePacketY i (wavePacketY j f) y) := rfl
  have hw₁ (i : Fin 2) : (Complex.I • wavePacketY i : End) f y = Complex.I * wavePacketY i f y := rfl
  have hw₀ : (1 : End) f y = f y := rfl
  simp only [hw₂, hw₁, hw₀]
  rcases hy with hy | hy
  · have hc (t : ChartMetricTerm) : liftedWaveMetricCoefficient wavePacketAngular R d t y =
        ((chartMetricCoefficient R t (wavePacketAngular y) : ℝ) : ℂ) := by
      change ((extendedChartMetricCoefficient R d t (wavePacketAngular y) : ℝ) : ℂ) = _
      rw [extended_chart_metric_coefficient_eq (zero_lt_one.trans_le hd) t hy]
    have h₂ (i j : Fin 2) : liftedWaveMetricCoefficient wavePacketAngular R d (.second i j) y =
        (((R ^ 2)⁻¹ : ℝ) : ℂ) * wavePacketMonomial i j y := by
      rw [hc]
      simp [chartMetricCoefficient, wavePacketMonomial]
    have h₁ (i : Fin 2) : liftedWaveMetricCoefficient wavePacketAngular R d (.first i) y =
        (((R ^ 2)⁻¹ : ℝ) : ℂ) * (3 * (y i.succ : ℂ)) := by
      rw [hc]
      simp [chartMetricCoefficient]
    simp only [h₂, h₁, Fin.sum_univ_two, Fin.isValue]
    push_cast
    ring
  · have hY (j : Fin 2) := wavePacketY_eventuallyEq_zero j hy
    have hYY (i j : Fin 2) : wavePacketY i (wavePacketY j f) y = 0 :=
      (wavePacketY_eventuallyEq_zero i (hY j)).eq_of_nhds
    have hY₀ (j : Fin 2) : wavePacketY j f y = 0 := (hY j).eq_of_nhds
    simp only [hYY, hY₀, hy.eq_of_nhds, Pi.zero_apply, neg_zero, mul_zero, Finset.sum_const_zero,
      add_zero, sub_zero]

private theorem inner_wavePacketDivergence (R d : ℝ) (hg : (liftedWaveMetricCoefficient
      wavePacketAngular R d .zeroth).HasTemperateGrowth) (f g : S) :
    ⟪e (wavePacketDivergence R d f), e g⟫_ℂ = ⟪e f, e (wavePacketDivergence R d g)⟫_ℂ := by
  have h (i j : Fin 2) :
      ⟪e ((wavePacketY i * (CM (wavePacketMonomial i j)).toLinearMap * wavePacketY j : End) f),
        e g⟫_ℂ =
      ⟪e f, e ((wavePacketY j * (CM (wavePacketMonomial j i)).toLinearMap * wavePacketY i : End)
        g)⟫_ℂ := by
    have hs : wavePacketMonomial j i = wavePacketMonomial i j := by
      funext y
      simp only [wavePacketMonomial, mul_comm]
    rw [hs]
    change ⟪e (wavePacketY i (CM _ (wavePacketY j f))), e g⟫_ℂ =
      ⟪e f, e (wavePacketY j (CM _ (wavePacketY i g)))⟫_ℂ
    rw [inner_wavePacketY, inner_wavePacket_mul (wavePacketMonomial_temperate i j)
      (fun y => Complex.conj_ofReal _), inner_wavePacketY]
  have h₀ : ⟪e (CM (liftedWaveMetricCoefficient wavePacketAngular R d .zeroth) f), e g⟫_ℂ =
      ⟪e f, e (CM (liftedWaveMetricCoefficient wavePacketAngular R d .zeroth) g)⟫_ℂ :=
    inner_wavePacket_mul hg (fun y => Complex.conj_ofReal _) f g
  have hr : conj (-((R ^ 2)⁻¹ : ℝ) : ℂ) = (-((R ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [map_neg, Complex.conj_ofReal]
  unfold wavePacketDivergence
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_add, map_smul,
    map_sum, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, sum_inner,
    inner_sum, h, hr]
  rw [Finset.sum_comm]
  exact congrArg _ h₀

/-- Lemma 5.5: the angular operator of the chart is symmetric against fields carrying a real cutoff
`c` supported over the closed disk of radius `5d`. -/
theorem inner_wavePacket_angular_cutoff {R d : ℝ} (hd : 1 ≤ d) (hR : 12 * d ≤ R)
    {c : Space → ℂ} (hc : c.HasTemperateGrowth) (hcr : ∀ y, conj (c y) = c y)
    (hs : ∀ y ∈ tsupport c, ‖wavePacketAngular y‖ ≤ 5 * d) (f g : S) :
    ⟪e ((wavePacketK + wavePacketMetric wavePacketAngular R d) f), e (CM c g)⟫_ℂ =
      ⟪e f, e ((wavePacketK + wavePacketMetric wavePacketAngular R d) (CM c g))⟫_ℂ := by
  have hg := hasTemperateGrowth_liftedWaveMetricCoefficient wavePacketAngular
    norm_wavePacketAngular_le hd hR .zeroth
  have h₁ : CM c (wavePacketMetric wavePacketAngular R d f) =
      CM c (wavePacketDivergence R d f) := by
    ext y
    rw [SchwartzMap.smulLeftCLM_apply_apply hc, SchwartzMap.smulLeftCLM_apply_apply hc]
    by_cases hy : y ∈ tsupport c
    · rw [wavePacketMetric_eq_divergence hd hR f (Or.inl (hs y hy))]
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_smul, zero_smul]
  have h₂ : wavePacketMetric wavePacketAngular R d (CM c g) =
      wavePacketDivergence R d (CM c g) := by
    ext y
    apply wavePacketMetric_eq_divergence hd hR
    by_cases hy : y ∈ tsupport c
    · exact Or.inl (hs y hy)
    · right
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with x hx
      rw [SchwartzMap.smulLeftCLM_apply_apply hc, hx]
      simp
  have h₃ : ⟪e (wavePacketMetric wavePacketAngular R d f), e (CM c g)⟫_ℂ =
      ⟪e f, e (wavePacketMetric wavePacketAngular R d (CM c g))⟫_ℂ := by
    rw [← inner_wavePacket_mul hc hcr, h₁, inner_wavePacket_mul hc hcr,
      inner_wavePacketDivergence R d hg, h₂]
  rw [LinearMap.add_apply, LinearMap.add_apply, map_add, map_add, inner_add_left, inner_add_right,
    inner_wavePacketK, h₃]

end NLW
