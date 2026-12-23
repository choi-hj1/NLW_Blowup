module

public import NLW.Angular.LineFourier
public import NLW.Angular.ForcedMean
public import NLW.Angular.IncidentLine

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Fourier equations on finite covers of forced Burgers lines

The slow derivative commutes with coefficient extraction by differentiation
under a compact integral. Dilation to the covering generator accounts for
the mixed incident-wave convolution.
-/

public section

open MeasureTheory Set
open scoped ContDiff Topology Interval

namespace NLW

/-- At every point of an open slow domain, the directional derivative of a circle
coefficient is the coefficient of the directional derivative of the family. -/
theorem fderiv_fourierCoeffOn_slow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Set E} (hu : IsOpen u) {x : E} (hx : x ∈ u)
    {f : E → ℝ → ℂ} (hf : ContDiffOn ℝ 1 f.uncurry (u ×ˢ univ))
    (k : ℤ) (w : E) :
    fderiv ℝ (fun y ↦ AddCircle.fourierCoeffOn Real.two_pi_pos (f y) k) x w =
      AddCircle.fourierCoeffOn Real.two_pi_pos
        (fun θ ↦ fderiv ℝ (fun y ↦ f y θ) x w) k := by
  let χ (θ : ℝ) : ℂ := AddCircle.fourier (-k) (θ : AddCircle (2 * Real.pi - 0))
  let G (y : E) (θ : ℝ) := χ θ • f y θ
  let K := Icc (0 : ℝ) (2 * Real.pi)
  let J := Ioc (0 : ℝ) (2 * Real.pi)
  have hχ : Continuous χ := (AddCircle.fourier (-k)).continuous.comp continuous_quotient_mk'
  have hleft (θ : ℝ) : DifferentiableOn ℝ (fun y ↦ f y θ) u := by
    have hmap : DifferentiableOn ℝ (fun y : E ↦ (y, θ)) u := by fun_prop
    exact hf.differentiableOn_one.comp hmap (fun y hy ↦ ⟨hy, mem_univ θ⟩)
  have hG₁ : ContinuousOn G.uncurry (u ×ˢ K) :=
    ((hχ.comp continuous_snd).continuousOn.smul hf.continuousOn).mono
      (prod_mono_right (subset_univ K))
  have hG₂ (θ : ℝ) (hθ : θ ∈ K) : DifferentiableOn ℝ (fun y ↦ G y θ) u :=
    (hleft θ).const_smul (χ θ)
  have hslice (y : E) (hy : y ∈ u) (θ : ℝ) :
      fderiv ℝ (fun z ↦ G z θ) y = χ θ • fderiv ℝ (fun z ↦ f z θ) y :=
    (((hleft θ y hy).differentiableAt (hu.mem_nhds hy)).hasFDerivAt.const_smul (χ θ)).fderiv
  have hG₃ : ContinuousOn (fun p : E × ℝ ↦ fderiv ℝ (fun y ↦ G y p.2) p.1) (u ×ˢ K) := by
    apply (((hχ.comp continuous_snd).continuousOn.smul
      ((hf.fderiv_left hu (n := 0)).continuousOn)).mono
        (prod_mono_right (subset_univ K))).congr
    intro p hp
    exact hslice p.1 hp.1 p.2
  have hint := hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume)
    (hu.mem_nhds hx) (k := K) (s := J) isCompact_Icc measurableSet_Ioc
    measure_Ioc_lt_top.ne Ioc_subset_Icc_self hG₁ hG₂ hG₃
  have hGc : ContinuousOn (fun θ ↦ fderiv ℝ (fun y ↦ G y θ) x) K :=
    hG₃.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun θ hθ ↦ ⟨hx, hθ⟩)
  have hGi : IntegrableOn (fun θ ↦ fderiv ℝ (fun y ↦ G y θ) x) J :=
    hGc.integrableOn_of_subset_isCompact isCompact_Icc
      measurableSet_Ioc Ioc_subset_Icc_self measure_Ioc_lt_top.ne
  have hder := (hint.const_smul (1 / (2 * Real.pi - 0))).fderiv
  simp_rw [AddCircle.fourierCoeffOn_eq_integral, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  change fderiv ℝ (fun y ↦ (1 / (2 * Real.pi - 0)) • ∫ θ in J, G y θ) x w = _
  change fderiv ℝ (fun y ↦ (1 / (2 * Real.pi - 0)) • ∫ θ in J, G y θ) x =
    (1 / (2 * Real.pi - 0)) • ∫ θ in J, fderiv ℝ (fun y ↦ G y θ) x at hder
  rw [hder]
  change (1 / (2 * Real.pi - 0)) • ((∫ θ in J, fderiv ℝ (fun y ↦ G y θ) x) w) = _
  rw [ContinuousLinearMap.integral_apply hGi w]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro θ _
  exact DFunLike.congr_fun (hslice x hx θ) w

/-- Taking the slow derivative of an embedded circle coefficient commutes
with embedding and Fourier extraction, for every lattice mode. -/
theorem fderiv_line_wave_coefficients_slow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : Set E} (hu : IsOpen u) {x : E} (hx : x ∈ u)
    {f : E → ℝ → ℂ} (hf : ContDiffOn ℝ 1 f.uncurry (u ×ˢ univ))
    {p : WaveLattice} (hp : p.1 ≠ 0) (w : E) (r : WaveLattice) :
    fderiv ℝ (fun y ↦ lineWaveCoefficients p (f y) r) x w =
      lineWaveCoefficients p (fun θ ↦ fderiv ℝ (fun y ↦ f y θ) x w) r := by
  by_cases hr : r ∈ range (fun k : ℤ ↦ k • p)
  · obtain ⟨k, rfl⟩ := hr
    simp only [line_wave_coefficients_apply_zsmul hp]
    exact fderiv_fourierCoeffOn_slow hu hx hf k w
  · simp only [lineWaveCoefficients, line_embedding_apply_of_not_mem_range _ hr,
      fderiv_const_apply]
    rfl

private theorem line_wave_coefficients_add {p : WaveLattice} (hp : p.1 ≠ 0)
    {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (r : WaveLattice) :
    lineWaveCoefficients p (fun θ ↦ f θ + g θ) r =
      lineWaveCoefficients p f r + lineWaveCoefficients p g r := by
  by_cases hr : r ∈ range (fun k : ℤ ↦ k • p)
  · obtain ⟨k, rfl⟩ := hr
    let χ (θ : ℝ) : ℂ := AddCircle.fourier (-k) (θ : AddCircle (2 * Real.pi - 0))
    have hχ : Continuous χ := (AddCircle.fourier (-k)).continuous.comp continuous_quotient_mk'
    simp only [line_wave_coefficients_apply_zsmul hp, AddCircle.fourierCoeffOn_eq_integral]
    change (1 / (2 * Real.pi - 0)) • (∫ θ in (0 : ℝ)..(2 * Real.pi), χ θ • (f θ + g θ)) = _
    simp only [smul_add]
    have hf' : Continuous (fun θ ↦ χ θ • f θ) := hχ.smul hf
    have hg' : Continuous (fun θ ↦ χ θ • g θ) := hχ.smul hg
    rw [intervalIntegral.integral_add
      (hf'.intervalIntegrable 0 (2 * Real.pi)) (hg'.intervalIntegrable 0 (2 * Real.pi)), smul_add]
  · simp only [lineWaveCoefficients, line_embedding_apply_of_not_mem_range _ hr, add_zero]

private theorem line_wave_coefficients_const_mul {p : WaveLattice} (hp : p.1 ≠ 0)
    (c : ℂ) (f : ℝ → ℂ) (r : WaveLattice) :
    lineWaveCoefficients p (fun θ ↦ c * f θ) r = c * lineWaveCoefficients p f r := by
  by_cases hr : r ∈ range (fun k : ℤ ↦ k • p)
  · obtain ⟨k, rfl⟩ := hr
    simp only [line_wave_coefficients_apply_zsmul hp, AddCircle.fourierCoeffOn_const_mul]
  · simp only [lineWaveCoefficients, line_embedding_apply_of_not_mem_range _ hr, mul_zero]

/-- The Fourier transform of a conservative linearized Burgers equation on a
covering circle. The incident profile is carried by the larger generator
`M • p`. The transported profile and source are carried by `p`. -/
theorem line_wave_coefficients_transport
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : Set E} (hu : IsOpen u) {x : E} (hx : x ∈ u) (w : E)
    {p : WaveLattice} (hp : p.1 ≠ 0) {M : ℕ} (hM : 0 < M) (d : ℕ)
    {q S : ℝ → ℂ} {U : E → ℝ → ℂ}
    (hq : ContDiff ℝ ∞ q) (hqp : Function.Periodic q (2 * Real.pi))
    (hU : ContDiffOn ℝ 1 U.uncurry (u ×ˢ univ))
    (hUs : ContDiff ℝ ∞ (U x)) (hUp : Function.Periodic (U x) (2 * Real.pi))
    (b c : ℂ)
    (heq : ∀ θ, fderiv ℝ (fun y ↦ U y θ) x w +
      (b * U x θ + c * ((↑(-(quadValue p.2 / (d : ℝ))) : ℂ) *
        deriv (fun t ↦ q ((M : ℝ) * t) * U x t) θ)) = S θ)
    (r : WaveLattice) :
    fderiv ℝ (fun y ↦ lineWaveCoefficients p (U y) r) x w +
      (b * lineWaveCoefficients p (U x) r +
        c * latticeAxialDerivative d
          (latticeConv (lineWaveCoefficients (M • p) q) (lineWaveCoefficients p (U x))) r) =
    lineWaveCoefficients p S r := by
  let D (θ : ℝ) := fderiv ℝ (fun y ↦ U y θ) x w
  let A (θ : ℝ) := (↑(-(quadValue p.2 / (d : ℝ))) : ℂ) *
    deriv (fun t ↦ q ((M : ℝ) * t) * U x t) θ
  have hD : Continuous D := by
    apply continuousOn_univ.mp
    exact ((hU.fderiv_left hu (n := 0)).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun θ _ ↦ ⟨hx, mem_univ θ⟩)).clm_apply continuousOn_const
  have hprod : ContDiff ℝ 1 (fun t ↦ q ((M : ℝ) * t) * U x t) :=
    ((hq.comp (contDiff_const.mul contDiff_id)).mul hUs).of_le (by simp)
  have hA : Continuous A := continuous_const.mul (hprod.continuous_deriv le_rfl)
  have hS : S = fun θ ↦ D θ + (b * U x θ + c * A θ) := funext fun θ ↦ (heq θ).symm
  rw [fderiv_line_wave_coefficients_slow hu hx hU hp,
    lattice_axial_derivative_conv_line_wave_coefficients_nsmul_left hp hM d hqp hUp hq hUs, hS]
  change lineWaveCoefficients p D r + (b * lineWaveCoefficients p (U x) r +
    c * lineWaveCoefficients p A r) = _
  have hbU : Continuous (fun θ ↦ b * U x θ) := continuous_const.mul hUs.continuous
  have hcA : Continuous (fun θ ↦ c * A θ) := continuous_const.mul hA
  rw [line_wave_coefficients_add hp hD (show Continuous (fun θ ↦ b * U x θ + c * A θ)
      from hbU.add hcA), line_wave_coefficients_add hp hbU hcA,
    line_wave_coefficients_const_mul hp b (U x), line_wave_coefficients_const_mul hp c A]


private theorem forcedBurgWave_cover_transport
    {b n κ₀ κ φ : ℝ} {v y : ℝ × ℝ} {a : ℝ × ℝ → ℝ}
    {F : ℝ × (ℝ × ℝ) × ℝ → ℝ} (hb : 0 < b)
    (ha : ContDiff ℝ ∞ a) (hF : ContDiff ℝ ∞ F)
    (hnc : |n * a (y - (κ - 1) • v) * burgIntegral b κ| < 1)
    {p : WaveLattice} {M d : ℕ} (hs : (M : ℝ) * (quadValue p.2 / d) = n * b)
    (θ : ℝ) :
    let Q := forcedBurgWave b n κ₀ v a F
    let q := burgWave b n v a
    let S := fun t : ℝ ↦ (κ, y, (M : ℝ) * t + φ)
    fderiv ℝ (fun x : ℝ × (ℝ × ℝ) ↦ (Q (x.1, x.2, (S θ).2.2) : ℂ)) (κ, y) (1, v) +
      ((b : ℂ) * (Q (S θ) : ℂ) + (↑(-b * κ ^ 2) : ℂ) *
        ((↑(-(quadValue p.2 / d)) : ℂ) *
          deriv (fun t ↦ (q (S t) : ℂ) * (Q (S t) : ℂ)) θ)) = (F (S θ) : ℂ) := by
  intro Q q S
  let z := (S θ).2.2
  let X := S θ
  let L := fderiv ℝ Q X
  let c := n * b ^ 2 * κ ^ 2 * q X
  have hQ : HasFDerivAt Q L X :=
    ((contDiffAt_forcedBurgWave (p := X) ha hF hnc).differentiableAt (by simp)).hasFDerivAt
  have hq : DifferentiableAt ℝ q X :=
    (contDiffAt_burgWave (p := X) ha hnc).differentiableAt (by simp)
  have hplane : HasFDerivAt (fun x : ℝ × (ℝ × ℝ) ↦ (x.1, x.2, z))
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).prod
          (0 : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ))) (κ, y) :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const z (κ, y)))
  have hslow : fderiv ℝ (fun x : ℝ × (ℝ × ℝ) ↦ (Q (x.1, x.2, z) : ℂ)) (κ, y) (1, v) =
      (L (1, v, 0) : ℂ) := by
    have h := (Complex.ofRealCLM.hasFDerivAt.comp (κ, y) (hQ.comp (κ, y) hplane)).fderiv
    exact DFunLike.congr_fun h (1, v)
  have hangle : HasDerivAt (fun t : ℝ ↦ (κ, y, t)) (0, 0, 1) z :=
    (hasDerivAt_const z κ).prodMk ((hasDerivAt_const z y).prodMk (hasDerivAt_id' z))
  have hqangle := hq.hasFDerivAt.comp_hasDerivAt z hangle
  have hcurve : HasDerivAt S (0, 0, (M : ℝ)) θ := by
    have hz : HasDerivAt (fun t : ℝ ↦ (M : ℝ) * t + φ) (M : ℝ) θ := by
      simpa only [mul_one] using (((hasDerivAt_id' θ).const_mul (M : ℝ)).add_const φ)
    exact (hasDerivAt_const θ κ).prodMk ((hasDerivAt_const θ y).prodMk hz)
  have hscale : ((0, 0, (M : ℝ)) : ℝ × (ℝ × ℝ) × ℝ) =
      (M : ℝ) • ((0, 0, 1) : ℝ × (ℝ × ℝ) × ℝ) := by simp
  have hqcurve := hq.hasFDerivAt.comp_hasDerivAt θ hcurve
  have hQcurve := hQ.comp_hasDerivAt θ hcurve
  rw [hscale, map_smul] at hqcurve hQcurve
  have hprod := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (hqcurve.mul hQcurve)
  have hprod' : deriv (fun t ↦ (q (S t) : ℂ) * (Q (S t) : ℂ)) θ =
      (↑((M : ℝ) * fderiv ℝ q X (0, 0, 1) * Q X + q X * ((M : ℝ) * L (0, 0, 1))) : ℂ) := by
    have hcast : (fun t ↦ (q (S t) : ℂ) * (Q (S t) : ℂ)) =
        (fun t ↦ ((q (S t) * Q (S t) : ℝ) : ℂ)) :=
      funext fun t ↦ (Complex.ofReal_mul _ _).symm
    rw [hcast]
    exact hprod.deriv
  have hsplit : ((1, v, c) : ℝ × (ℝ × ℝ) × ℝ) =
      (1, v, 0) + c • ((0, 0, 1) : ℝ × (ℝ × ℝ) × ℝ) := by simp
  have heq : L (1, v, c) = F X - (b + n * b ^ 2 * κ ^ 2 *
      deriv (fun t ↦ q (κ, y, t)) z) * Q X :=
    fderiv_forcedBurgWave_characteristic hb ha hF hnc
  have hqder : deriv (fun t ↦ q (κ, y, t)) z = fderiv ℝ q X (0, 0, 1) := hqangle.deriv
  rw [hsplit, map_add, map_smul, hqder] at heq
  have halg : L (1, v, 0) + (b * Q X +
      (-b * κ ^ 2) * (-(quadValue p.2 / d) *
        ((M : ℝ) * fderiv ℝ q X (0, 0, 1) * Q X + q X * ((M : ℝ) * L (0, 0, 1))))) =
      F X := by
    calc
      _ = L (1, v, 0) + c * L (0, 0, 1) +
          (b + n * b ^ 2 * κ ^ 2 * fderiv ℝ q X (0, 0, 1)) * Q X := by
        have hh : (-b * κ ^ 2) * -(quadValue p.2 / d) * (M : ℝ) = n * b ^ 2 * κ ^ 2 := by
          calc
            _ = (M : ℝ) * (quadValue p.2 / d) * b * κ ^ 2 := by ring
            _ = _ := by rw [hs]; ring
        unfold c
        linear_combination (fderiv ℝ q X (0, 0, 1) * Q X + q X * L (0, 0, 1)) * hh
      _ = _ := by
        change L (1, v, 0) + c • L (0, 0, 1) + _ = _
        rw [heq, sub_add_cancel]
  rw [hslow, hprod']
  exact_mod_cast halg


/-- Coefficients of a real family on the (M)-turn cover, with its phase
included. The circle for the lattice generator `p` has period `2 * π`. -/
@[expose] noncomputable def coveredLineCoefficients (p : WaveLattice) (M : ℕ) (φ : ℝ)
    (Q : ℝ × (ℝ × ℝ) × ℝ → ℝ) (x : ℝ × (ℝ × ℝ)) : WaveLattice → ℂ :=
  lineWaveCoefficients p (fun θ ↦ (Q (x.1, x.2, (M : ℝ) * θ + φ) : ℂ))

/-- The characteristic solution gives the normalized lattice equation at every
mode. The radial frequency of the full incident generator is `n * b`, so
normalizing the projected coupling gives `-b * κ ^ 2` times its fast radial
derivative. The source uses the same covering angle and phase as the solution. -/
theorem forced_burg_wave_lattice_equation
    {b n κ₀ κ φ : ℝ} {v y : ℝ × ℝ} {a : ℝ × ℝ → ℝ}
    {F : ℝ × (ℝ × ℝ) × ℝ → ℝ} {p : WaveLattice} {M d : ℕ}
    (hp : p.1 ≠ 0) (hM : 0 < M) (hb : 0 < b)
    (hs : quadValue (M • p).2 / (d : ℝ) = n * b)
    (ha : ContDiff ℝ ∞ a) (hF : ContDiff ℝ ∞ F)
    (hFp : ∀ s z, Function.Periodic (fun θ ↦ F (s, z, θ)) (2 * Real.pi * (M : ℝ)))
    (hnc : |n * a (y - (κ - 1) • v) * burgIntegral b κ| < 1)
    (r : WaveLattice) :
    let U := coveredLineCoefficients p M φ (forcedBurgWave b n κ₀ v a F)
    let q := lineWaveCoefficients (M • p) (fun θ ↦ (burgWave b n v a (κ, y, θ + φ) : ℂ))
    fderiv ℝ (fun x ↦ U x r) (κ, y) (1, v) +
      ((b : ℂ) * U (κ, y) r + (↑(-b * κ ^ 2) : ℂ) *
        latticeAxialDerivative d (latticeConv q (U (κ, y))) r) =
      coveredLineCoefficients p M φ F (κ, y) r := by
  intro U q
  let Q := forcedBurgWave b n κ₀ v a F
  let W := burgWave b n v a
  let u : Set (ℝ × (ℝ × ℝ)) :=
    {x | |n * a (x.2 - (x.1 - 1) • v) * burgIntegral b x.1| < 1}
  let P (x : ℝ × (ℝ × ℝ)) (θ : ℝ) := (Q (x.1, x.2, (M : ℝ) * θ + φ) : ℂ)
  let I (θ : ℝ) := (W (κ, y, θ + φ) : ℂ)
  have hI := continuous_burgIntegral b
  have hopen : IsOpen u := isOpen_lt (show Continuous
      (fun x : ℝ × (ℝ × ℝ) ↦ |n * a (x.2 - (x.1 - 1) • v) * burgIntegral b x.1|) by
      fun_prop) continuous_const
  have hP : ContDiffOn ℝ 1 P.uncurry (u ×ˢ univ) := by
    intro x hx
    have hmap : ContDiffAt ℝ 1
        (fun t : (ℝ × (ℝ × ℝ)) × ℝ ↦ (t.1.1, t.1.2, (M : ℝ) * t.2 + φ)) x := by
      fun_prop
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x
      (((contDiffAt_forcedBurgWave ha hF hx.1).of_le (by simp)).comp x
        hmap)).contDiffWithinAt
  have hPs : ContDiff ℝ ∞ (P (κ, y)) := by
    apply contDiff_iff_contDiffAt.mpr
    intro θ
    have hmap : ContDiffAt ℝ ∞ (fun t : ℝ ↦ (κ, y, (M : ℝ) * t + φ)) θ := by fun_prop
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp θ
      ((contDiffAt_forcedBurgWave ha hF hnc).comp θ hmap)
  have hIs : ContDiff ℝ ∞ I := by
    apply contDiff_iff_contDiffAt.mpr
    intro θ
    have hmap : ContDiffAt ℝ ∞ (fun t : ℝ ↦ (κ, y, t + φ)) θ := by fun_prop
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp θ
      ((contDiffAt_burgWave ha hnc).comp θ hmap)
  have hIp : Function.Periodic I (2 * Real.pi) := by
    intro θ
    change (W (κ, y, θ + 2 * Real.pi + φ) : ℂ) = _
    rw [add_right_comm θ (2 * Real.pi) φ]
    exact congrArg Complex.ofReal (periodic_burgWave hnc (θ + φ))
  have hQp : Function.Periodic (fun θ ↦ Q (κ, y, θ)) (2 * Real.pi * (M : ℝ)) := by
    simpa only [Int.cast_natCast] using
      (periodic_forcedBurgWave (κ₀ := κ₀) (m := (M : ℤ)) hnc
        (fun s z ↦ by simpa only [Int.cast_natCast] using hFp s z))
  have hPp : Function.Periodic (P (κ, y)) (2 * Real.pi) := by
    intro θ
    have hangle : (M : ℝ) * (θ + 2 * Real.pi) + φ =
        (M : ℝ) * θ + φ + 2 * Real.pi * (M : ℝ) := by ring
    exact congrArg Complex.ofReal (congrArg (fun t ↦ Q (κ, y, t)) hangle |>.trans (hQp _))
  have hs' : (M : ℝ) * (quadValue p.2 / d) = n * b := by
    rw [← natCast_zsmul] at hs
    change quadValue ((M : ℤ) • p.2) / (d : ℝ) = n * b at hs
    simpa only [quad_value_zsmul, Int.cast_natCast, mul_div_assoc] using hs
  exact line_wave_coefficients_transport hopen (show (κ, y) ∈ u from hnc) (1, v)
    hp hM d hIs hIp hP hPs hPp (b : ℂ) (↑(-b * κ ^ 2) : ℂ)
    (forcedBurgWave_cover_transport hb ha hF hnc hs') r


/-- Zero initial data for the Eulerian solution give zero initial data at
every lattice mode, including the joint constant. -/
@[simp] theorem covered_line_coefficients_forcedBurgWave_initial
    (p : WaveLattice) (M : ℕ) (φ b n κ₀ : ℝ) (v y : ℝ × ℝ)
    (a : ℝ × ℝ → ℝ) (F : ℝ × (ℝ × ℝ) × ℝ → ℝ) :
    coveredLineCoefficients p M φ (forcedBurgWave b n κ₀ v a F) (κ₀, y) = 0 := by
  have hf : AddCircle.fourierCoeffOn Real.two_pi_pos (fun _ : ℝ ↦ (0 : ℂ)) =
      fun _ ↦ 0 := by
    funext k
    simp only [AddCircle.fourierCoeffOn_eq_integral, smul_zero, intervalIntegral.integral_zero]
  simp only [coveredLineCoefficients, forcedBurgWave_initial, Complex.ofReal_zero,
    lineWaveCoefficients, hf]
  funext r
  unfold lineEmbedding Function.extend
  split <;> rfl

/-- For zero-mean forcing, the coefficients of the covered solution are supported
on nonconstant resonances. The angle shift does not change the cover integral. -/
theorem support_covered_line_coefficients_forcedBurgWave_subset
    {b n κ₀ κ φ : ℝ} {v y : ℝ × ℝ} {a : ℝ × ℝ → ℝ}
    {F : ℝ × (ℝ × ℝ) × ℝ → ℝ} {p : WaveLattice} {M P d Λ : ℕ}
    (hp : p.1 ≠ 0) (hres : latticeInwardSymbol P d Λ p = 0) (hM : 0 < M)
    (hκ : κ₀ ≤ κ) (hF : Continuous F)
    (hnc : ∀ s ∈ Icc κ₀ κ, |n * a (y - (κ - 1) • v) * burgIntegral b s| < 1)
    (hFp : ∀ s z, Function.Periodic (fun θ ↦ F (s, z, θ)) (2 * Real.pi * (M : ℝ)))
    (hmean : ∀ s ∈ Icc κ₀ κ,
      (∫ θ in (0 : ℝ)..2 * Real.pi * (M : ℝ),
        F (s, y - (κ - 1) • v + (s - 1) • v, θ)) = 0) :
    Function.support (coveredLineCoefficients p M φ (forcedBurgWave b n κ₀ v a F) (κ, y)) ⊆
      {r | latticeInwardSymbol P d Λ r = 0 ∧ r.1 ≠ 0} := by
  let Q (θ : ℝ) := forcedBurgWave b n κ₀ v a F (κ, y, θ)
  have hpQ : Function.Periodic Q (2 * Real.pi * (M : ℝ)) := by
    simpa only [Q, Int.cast_natCast] using
      (periodic_forcedBurgWave (κ₀ := κ₀) (m := (M : ℤ)) (hnc κ ⟨hκ, le_rfl⟩)
        (fun s z ↦ by simpa only [Int.cast_natCast] using hFp s z))
  have hzero : (∫ θ in (0 : ℝ)..2 * Real.pi * (M : ℝ), Q θ) = 0 :=
    integral_forcedBurgWave_eq_zero hκ hF hnc hFp hmean
  apply support_line_wave_coefficients_subset hp hres
  change (∫ θ in (0 : ℝ)..(2 * Real.pi), (Q ((M : ℝ) * θ + φ) : ℂ)) = 0
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_comp_mul_add _
    (Nat.cast_ne_zero.mpr hM.ne') φ, mul_zero, zero_add, mul_comm (M : ℝ) (2 * Real.pi)]
  rw [add_comm (2 * Real.pi * (M : ℝ)) φ, hpQ.intervalIntegral_add_eq φ 0, zero_add, hzero, smul_zero, Complex.ofReal_zero]

/-- For the incident family, the radial-frequency normalization follows from
the labels themselves. The convolution uses the existing phase-shifted
incident lattice coefficients. -/
theorem IncidentLabels.forced_burg_wave_lattice_equation
    {N Λ M : ℕ} (labels : IncidentLabels N Λ) (hN : 0 < N) (hΛ : 0 < Λ)
    (i : AngularIndex N) {p : WaveLattice} (hp : p.1 ≠ 0) (hM : 0 < M)
    (hcover : labels.q i = M • p)
    {κ₀ κ φ : ℝ} {y : ℝ × ℝ} {lam : ℝ × ℝ → ℝ} (hlam : ContDiff ℝ ∞ lam)
    {F : ℝ × (ℝ × ℝ) × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hFp : ∀ s z, Function.Periodic (fun θ ↦ F (s, z, θ)) (2 * Real.pi * (M : ℝ)))
    (hnc : let b := angularDamping N Λ i
           let n := angularTemporal N i
           let v := incidentVelocity N Λ i
           |n * incidentAmplitude N Λ lam (y - (κ - 1) • v) * burgIntegral b κ| < 1)
    (r : WaveLattice) :
    let b := angularDamping N Λ i
    let n := angularTemporal N i
    let v := incidentVelocity N Λ i
    let U := coveredLineCoefficients p M φ
      (forcedBurgWave b n κ₀ v (incidentAmplitude N Λ lam) F)
    let q := incidentLineCoefficients labels i (incidentWave N Λ lam i) κ y φ
    fderiv ℝ (fun x ↦ U x r) (κ, y) (1, v) +
      ((b : ℂ) * U (κ, y) r + (↑(-b * κ ^ 2) : ℂ) *
        latticeAxialDerivative labels.d (latticeConv q (U (κ, y))) r) =
      coveredLineCoefficients p M φ F (κ, y) r := by
  intro b n v U q
  have hΛ' : (0 : ℝ) < Λ := Nat.cast_pos.mpr hΛ
  have hb : 0 < b :=
    (div_pos (pow_pos hΛ' 2) (by norm_num)).trans_le (angular_damping_bounds hN _ i).1
  have hn : 0 < n := zero_lt_one.trans_le (angular_temporal_bounds hN i).1
  have ha : ContDiff ℝ ∞ (incidentAmplitude N Λ lam) := by
    unfold incidentAmplitude
    exact (contDiff_const.mul hlam).div_const _
  have hs : quadValue (M • p).2 / (labels.d : ℝ) = n * b := by
    rw [← hcover, labels.radial_eq i]
    change angularRadial N Λ i = n * (angularRadial N Λ i / n)
    rw [mul_div_left_comm, div_self hn.ne', mul_one]
  simpa only [q, incidentLineCoefficients, incidentWave, hcover] using
    (_root_.NLW.forced_burg_wave_lattice_equation hp hM hb hs ha hF hFp hnc r)

/-- The same incident-line equation before multiplication by the normalization
factor `-b`. In these variables the coupling is exactly `κ ^ 2` times the
fast radial derivative of the convolution. -/
theorem IncidentLabels.forced_burg_wave_projected_lattice_equation
    {N Λ M : ℕ} (labels : IncidentLabels N Λ) (hN : 0 < N) (hΛ : 0 < Λ)
    (i : AngularIndex N) {p : WaveLattice} (hp : p.1 ≠ 0) (hM : 0 < M)
    (hcover : labels.q i = M • p)
    {κ₀ κ φ : ℝ} {y : ℝ × ℝ} {lam : ℝ × ℝ → ℝ} (hlam : ContDiff ℝ ∞ lam)
    {F : ℝ × (ℝ × ℝ) × ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hFp : ∀ s z, Function.Periodic (fun θ ↦ F (s, z, θ)) (2 * Real.pi * (M : ℝ)))
    (hnc : let b := angularDamping N Λ i
           let n := angularTemporal N i
           let v := incidentVelocity N Λ i
           |n * incidentAmplitude N Λ lam (y - (κ - 1) • v) * burgIntegral b κ| < 1)
    (r : WaveLattice) :
    let b := angularDamping N Λ i
    let n := angularTemporal N i
    let v := incidentVelocity N Λ i
    let U := coveredLineCoefficients p M φ
      (forcedBurgWave b n κ₀ v (incidentAmplitude N Λ lam) F)
    let q := incidentLineCoefficients labels i (incidentWave N Λ lam i) κ y φ
    (-(b : ℂ)⁻¹) * fderiv ℝ (fun x ↦ U x r) (κ, y) (1, v) - U (κ, y) r +
      (κ : ℂ) ^ 2 * latticeAxialDerivative labels.d (latticeConv q (U (κ, y))) r =
      (-(b : ℂ)⁻¹) * coveredLineCoefficients p M φ F (κ, y) r := by
  intro b n v U q
  have hΛ' : (0 : ℝ) < Λ := Nat.cast_pos.mpr hΛ
  have hb : 0 < b :=
    (div_pos (pow_pos hΛ' 2) (by norm_num)).trans_le (angular_damping_bounds hN _ i).1
  have hb₀ : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have heq : fderiv ℝ (fun x ↦ U x r) (κ, y) (1, v) +
      ((b : ℂ) * U (κ, y) r + (↑(-b * κ ^ 2) : ℂ) *
        latticeAxialDerivative labels.d (latticeConv q (U (κ, y))) r) =
      coveredLineCoefficients p M φ F (κ, y) r :=
    labels.forced_burg_wave_lattice_equation hN hΛ i hp hM hcover hlam hF hFp hnc r
  push_cast at heq
  field_simp [hb₀]
  linear_combination -heq

end NLW
