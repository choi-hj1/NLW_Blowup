module

public import NLW.Angular.InverseEquation
public import NLW.Radial.ComplexRegularMode
public import NLW.Radial.SolidHarmonicDensity
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import all NLW.Radial.ComplexRegularMode
import NLW.Radial.HarmonicCenter
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Cartesian reconstruction of a conjugate acoustic mode pair

The spatial coordinates are geodesic normal coordinates, with Euclidean norm equal
to the hyperbolic radius. The operator uses Cartesian derivatives at the center.
-/

public section

open Set Filter
open scoped ContDiff ComplexConjugate Topology BigOperators

namespace NLW

/-- The unscaled lift of a character of the torus with period (2π) in each coordinate. -/
@[expose] noncomputable def acousticTorusCharacter (m : Fin 2 → ℤ) (θ : Fin 2 → ℝ) : ℂ :=
  Complex.exp (Complex.I * ((∑ i, (m i : ℝ) * θ i : ℝ) : ℂ))

/-- The lifted torus character is invariant under every angular lattice translation. -/
theorem acousticTorusCharacter_add_period (m k : Fin 2 → ℤ) (θ : Fin 2 → ℝ) :
    acousticTorusCharacter m (fun i => θ i + 2 * Real.pi * k i) =
      acousticTorusCharacter m θ := by
  have hs : (∑ i, (m i : ℝ) * (θ i + 2 * Real.pi * k i)) =
      (∑ i, (m i : ℝ) * θ i) + 2 * Real.pi * ((∑ i, m i * k i : ℤ) : ℝ) := by
    simp_rw [mul_add, Finset.sum_add_distrib, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [acousticTorusCharacter, acousticTorusCharacter, hs, Complex.ofReal_add, mul_add,
    Complex.exp_add]
  have hphase : Complex.I * ((2 * Real.pi * ((∑ i, m i * k i : ℤ) : ℝ) : ℝ) : ℂ) =
      ((∑ i, m i * k i : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hphase, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The physical frequency of a torus character along the acoustic time flow. -/
@[expose] noncomputable def acousticModeFrequency (m : Fin 2 → ℤ) (Ω : Fin 2 → ℝ)
    (ε : ℝ) : ℝ :=
  (∑ i, (m i : ℝ) * Ω i) / ε

/-- The character on the physical time line, with differentiation eigenvalue (iν). -/
@[expose] noncomputable def acousticTimeCharacter (ν t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ν * t)

/-- Pulling a torus character back along the physical time flow gives precisely the
frequency with one factor of the inverse time scale. -/
theorem acousticTorusCharacter_on_time_line (m : Fin 2 → ℤ) (Ω : Fin 2 → ℝ) (ε t : ℝ) :
    acousticTorusCharacter m (fun i => Ω i * t / ε) =
      acousticTimeCharacter (acousticModeFrequency m Ω ε) t := by
  have h : (∑ i, (m i : ℝ) * (Ω i * t / ε)) = ((∑ i, (m i : ℝ) * Ω i) / ε) * t := by
    rw [div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [acousticTorusCharacter, acousticTimeCharacter, acousticModeFrequency, h, Complex.ofReal_mul,
    mul_assoc]

/-- The derivative of the lifted time character in real time. -/
theorem hasDerivAt_acousticTimeCharacter (ν t : ℝ) :
    HasDerivAt (acousticTimeCharacter ν) (Complex.I * ν * acousticTimeCharacter ν t) t := by
  have h : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    exact Complex.ofRealCLM.hasDerivAt
  rw [acousticTimeCharacter]
  simpa only [mul_one, mul_comm (Complex.exp _)] using!
    (h.const_mul (Complex.I * ν)).cexp

/-- The round spherical Laplacian of a solid harmonic restriction has eigenvalue
(-l(l+1)) on the unit sphere. -/
theorem IsSolidHarmonic.sphereLaplacian_eq {l : ℕ} {P : Space → ℝ}
    (hP : IsSolidHarmonic l P) (y : UnitSphere) :
    sphereLaplacian (fun z : UnitSphere => P z) y = -(l : ℝ) * (l + 1) * P y := by
  rw [sphereLaplacian_restrict hP.contDiff,
    sphericalLaplaceAt_of_homogeneous hP.contDiff hP.homogeneous,
    hP.laplacian_eq_zero, zero_sub, neg_mul, neg_mul]

private noncomputable def ballAngularScale (r : ℝ) : ℝ := (sinhc r ^ 2)⁻¹

private noncomputable def ballAngularCorrection (r : ℝ) : ℝ :=
  modeTaylorQuotient (modeTaylorQuotient (fun s => sinhc s ^ 2)) r / sinhc r ^ 2

private noncomputable def ballCartesianHessian (α : ℝ) (v : ℝ → ℝ) (r : ℝ) : ℝ :=
  ballAngularCorrection r - ballMetricCorrection α v r

private noncomputable def ballCartesianDrift (α : ℝ) (v : ℝ → ℝ) (r : ℝ) : ℝ :=
  -4 * α * modeTaylorQuotient v r * deriv v r / (1 - v r ^ 2) ^ 2 +
    2 * (modeTaylorQuotient (modeTaylorQuotient radialCoth) r + ballAngularCorrection r)

/-- The physical background operator in normal Cartesian coordinates. The Hessian
and gradient are evaluated in the Cartesian vector (x), so their coefficients
have continuous extensions at zero. The time coordinate is physical time. -/
noncomputable def acousticCartesianBallOperator
    (α : ℝ) (v : ℝ → ℝ) (F : ℝ → Space → ℝ) (t : ℝ) (x : Space) : ℝ :=
  ballAngularScale ‖x‖ * Laplacian.laplacian (F t) x +
    ballCartesianHessian α v ‖x‖ * iteratedFDeriv ℝ 2 (F t) x (fun _ => x) +
    ballCartesianDrift α v ‖x‖ * fderiv ℝ (F t) x x -
    2 * (1 + 2 * α) * modeTaylorQuotient v ‖x‖ *
      fderiv ℝ (fun y => deriv (fun s => F s y) t) x x -
    (1 + 2 * α) * (1 - v ‖x‖ ^ 2) * deriv (fun s => deriv (fun a => F a x) s) t

/-- At the center only the Cartesian Laplacian and the pure time derivative remain. -/
theorem acousticCartesianBallOperator_zero (α : ℝ) {v : ℝ → ℝ} (ho : Function.Odd v)
    (F : ℝ → Space → ℝ) (t : ℝ) :
    acousticCartesianBallOperator α v F t 0 =
      Laplacian.laplacian (F t) 0 -
        (1 + 2 * α) * deriv (fun s => deriv (fun a => F a 0) s) t := by
  have hH : iteratedFDeriv ℝ 2 (F t) (0 : Space) (fun _ => 0) = 0 :=
    (iteratedFDeriv ℝ 2 (F t) (0 : Space)).map_coord_zero (0 : Fin 2) rfl
  simp only [acousticCartesianBallOperator, norm_zero, ballAngularScale, sinhc_zero,
    one_pow, inv_one, one_mul, mul_one, hH, map_zero, mul_zero, add_zero, sub_zero,
    ho.map_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]

private theorem ballAngularScale_eq {r : ℝ} (hr : r ≠ 0) :
    ballAngularScale r = r ^ 2 / Real.sinh r ^ 2 := by
  rw [ballAngularScale, ← mul_sinhc, mul_pow]
  field_simp [hr, (sinhc_pos r).ne']

private theorem ballAngularCorrection_eq {r : ℝ} (hr : r ≠ 0) :
    ballAngularCorrection r = (1 - ballAngularScale r) / r ^ 2 := by
  have he : Function.Even (fun s : ℝ => sinhc s ^ 2) := fun s => by simp only [sinhc_even.eq]
  rw [ballAngularCorrection, modeTaylorQuotient_twice_eq (contDiff_sinhc.pow 2) he hr,
    sinhc_zero, one_pow, ballAngularScale]
  field_simp [hr, (sinhc_pos r).ne']

private theorem ballCartesianHessian_eq {α r : ℝ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v) (hr : r ≠ 0)
    (hw : 1 - v r ^ 2 ≠ 0) :
    ballCartesianHessian α v r = (radialA α (v r) - ballAngularScale r) / r ^ 2 := by
  rw [ballCartesianHessian, ballAngularCorrection_eq hr, ballMetricCorrection_eq hv ho hr hw]
  ring

private theorem ballCartesianDrift_eq {α r : ℝ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v) (hr : r ≠ 0)
    (hw : 1 - v r ^ 2 ≠ 0) :
    ballCartesianDrift α v r =
      deriv (fun s => radialA α (v s)) r / r +
        2 * (Real.cosh r / Real.sinh r / r - ballAngularScale r / r ^ 2) := by
  rw [ballCartesianDrift, deriv_radialA_fourier hv hw, modeTaylorQuotient_eq hv hr,
    ho.map_zero, sub_zero, modeTaylorQuotient_twice_eq contDiff_radialCoth radialCoth_even hr,
    radialCoth_zero, radialCoth_eq_mul_cosh_div_sinh hr, ballAngularCorrection_eq hr]
  field_simp [hr]
  ring

/-- Away from the center the operator has the physical radial divergence,
the round angular term, the mixed derivative, and the second time derivative.
The angular jet is the Cartesian trace with the two radial contributions removed. -/
theorem acousticCartesianBallOperator_eq_polar_jets {α : ℝ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v) {x : Space} (hx : x ≠ 0)
    (hw : 1 - v ‖x‖ ^ 2 ≠ 0) (F : ℝ → Space → ℝ) (t : ℝ) :
    let r := ‖x‖
    let G := fderiv ℝ (F t) x x
    let J := iteratedFDeriv ℝ 2 (F t) x (fun _ => x)
    acousticCartesianBallOperator α v F t x =
      radialA α (v r) * (J / r ^ 2) +
        (deriv (fun s => radialA α (v s)) r + 2 * (Real.cosh r / Real.sinh r)) * (G / r) +
        (r ^ 2 * Laplacian.laplacian (F t) x - J - 2 * G) / Real.sinh r ^ 2 -
        2 * (1 + 2 * α) * v r * (fderiv ℝ (fun y => deriv (fun s => F s y) t) x x / r) -
        (1 + 2 * α) * (1 - v r ^ 2) * deriv (fun s => deriv (fun a => F a x) s) t := by
  dsimp only
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hS : Real.sinh ‖x‖ ≠ 0 := fun hz => hr (Real.sinh_eq_zero.mp hz)
  rw [acousticCartesianBallOperator, ballCartesianHessian_eq hv ho hr hw,
    ballCartesianDrift_eq hv ho hr hw, modeTaylorQuotient_eq hv hr, ho.map_zero, sub_zero,
    ballAngularScale_eq hr]
  field_simp [hr, hS]
  ring

private noncomputable def pairRe (c : ℂ) : ℂ →L[ℝ] ℝ :=
  (2 : ℝ) • Complex.reCLM.comp (c • (1 : ℂ →L[ℝ] ℂ))

private theorem pairRe_apply (c z : ℂ) : pairRe c z = 2 * (c * z).re := by
  rfl

/-- The real field obtained by summing opposite characters with conjugate amplitudes
and multiplying by the ambient solid harmonic. -/
@[expose] noncomputable def acousticModePair
    (ν : ℝ) (P : Space → ℝ) (u : ℝ → ℂ) (t : ℝ) (x : Space) : ℝ :=
  P x * (2 * (acousticTimeCharacter ν t * u ‖x‖).re)

private theorem acousticModePair_eq (ν : ℝ) (P : Space → ℝ) (u : ℝ → ℂ)
    (t : ℝ) (x : Space) :
    acousticModePair ν P u t x = P x * pairRe (acousticTimeCharacter ν t) (u ‖x‖) := by
  rw [acousticModePair, pairRe_apply]

/-- The real reconstruction represents the sum of the two complex Fourier modes. -/
theorem ofReal_acousticModePair (ν : ℝ) (P : Space → ℝ) (u : ℝ → ℂ) (t : ℝ) (x : Space) :
    (acousticModePair ν P u t x : ℂ) = (P x : ℂ) *
      (acousticTimeCharacter ν t * u ‖x‖ + acousticTimeCharacter (-ν) t * conj (u ‖x‖)) := by
  have h : acousticTimeCharacter (-ν) t = conj (acousticTimeCharacter ν t) := by
    rw [acousticTimeCharacter, acousticTimeCharacter, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
    ring
  rw [acousticModePair, h, ← map_mul, Complex.add_conj, Complex.ofReal_mul]

private theorem contDiff_acousticTimeCharacter (ν : ℝ) :
    ContDiff ℝ ∞ (acousticTimeCharacter ν) :=
  ((contDiff_const (c := Complex.I * (ν : ℂ))).mul
    (Complex.ofRealCLM.contDiff (n := ∞))).cexp

private theorem contDiffOn_pairRe_solid {R : ℝ} (hR : 0 < R)
    {P : Space → ℝ} (hP : ContDiff ℝ ∞ P) {u : ℝ → ℂ}
    (hu : ContDiffOn ℝ ∞ u (Ioo (-R) R))
    (he : ∀ r ∈ Ioo (-R) R, u (-r) = u r) (c : ℂ) :
    ContDiffOn ℝ ∞ (fun x : Space => P x * pairRe c (u ‖x‖)) (Metric.ball 0 R) :=
  contDiffOn_solid_mul_even_comp_norm hR hP ((pairRe c).contDiff.comp_contDiffOn hu)
    (fun r hr => congrArg (pairRe c) (he r hr))

/-- The real pair is jointly smooth on the time line times the open Cartesian ball,
including at every point on the axis. -/
theorem contDiffOn_acousticModePair {R : ℝ} (hR : 0 < R)
    {P : Space → ℝ} (hP : ContDiff ℝ ∞ P) {u : ℝ → ℂ}
    (hu : ContDiffOn ℝ ∞ u (Ioo (-R) R))
    (he : ∀ r ∈ Ioo (-R) R, u (-r) = u r) (ν : ℝ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Space => acousticModePair ν P u z.1 z.2)
      (univ ×ˢ Metric.ball 0 R) := by
  have hpart (L : ℂ →L[ℝ] ℝ) :=
    contDiffOn_solid_mul_even_comp_norm hR hP (L.contDiff.comp_contDiffOn hu)
      (fun r hr => congrArg L (he r hr))
  have hreal := (Complex.reCLM.contDiff.comp (contDiff_acousticTimeCharacter ν)).comp (contDiff_fst (E := ℝ) (F := Space))
  have himag := (Complex.imCLM.contDiff.comp (contDiff_acousticTimeCharacter ν)).comp (contDiff_fst (E := ℝ) (F := Space))
  have hmaps : MapsTo (Prod.snd : ℝ × Space → Space) (univ ×ˢ Metric.ball 0 R)
      (Metric.ball 0 R) := fun _ hx => hx.2
  have hre := (hpart Complex.reCLM).comp contDiff_snd.contDiffOn hmaps
  have him := (hpart Complex.imCLM).comp contDiff_snd.contDiffOn hmaps
  refine ((contDiffOn_const (c := (2 : ℝ))).mul
    ((hreal.contDiffOn.mul hre).sub (himag.contDiffOn.mul him))).congr ?_
  intro z _
  simp only [acousticModePair, Complex.mul_re, Function.comp_apply, Complex.reCLM_apply,
    Complex.imCLM_apply]
  ring

private theorem acousticModePair_time_deriv (ν : ℝ) (P : Space → ℝ) (u : ℝ → ℂ)
    (t : ℝ) (x : Space) (c : ℂ) :
    HasDerivAt (fun s => P x * pairRe (c * acousticTimeCharacter ν s) (u ‖x‖))
      (P x * pairRe ((Complex.I * ν) * (c * acousticTimeCharacter ν t)) (u ‖x‖)) t := by
  have h := (((hasDerivAt_acousticTimeCharacter ν t).const_mul c).mul_const (u ‖x‖))
  have h' := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h).const_mul (P x * 2)
  convert h' using 1
  · funext s
    simp only [pairRe_apply, Function.comp_apply, Complex.reCLM_apply, mul_assoc]
  · simp only [pairRe_apply, Complex.reCLM_apply, mul_assoc]
    congr 3
    ring

private theorem acousticModePair_time_first (ν : ℝ) (P : Space → ℝ) (u : ℝ → ℂ)
    (t : ℝ) (x : Space) :
    deriv (fun s => acousticModePair ν P u s x) t =
      P x * pairRe ((Complex.I * ν) * acousticTimeCharacter ν t) (u ‖x‖) := by
  simpa only [acousticModePair_eq, one_mul] using
    (acousticModePair_time_deriv ν P u t x 1).deriv

private theorem acousticModePair_time_second (ν : ℝ) (P : Space → ℝ) (u : ℝ → ℂ)
    (t : ℝ) (x : Space) :
    deriv (fun s => deriv (fun a => acousticModePair ν P u a x) s) t =
      -(ν ^ 2) * (P x * pairRe (acousticTimeCharacter ν t) (u ‖x‖)) := by
  simp_rw [acousticModePair_time_first]
  rw [(acousticModePair_time_deriv ν P u t x (Complex.I * ν)).deriv]
  have h : Complex.I * (ν : ℂ) * (Complex.I * (ν : ℂ) * acousticTimeCharacter ν t) =
      ((-(ν ^ 2) : ℝ) : ℂ) * acousticTimeCharacter ν t := by
    rw [Complex.ofReal_neg, Complex.ofReal_pow, ← mul_assoc,
      ← pow_two (Complex.I * (ν : ℂ)), mul_pow, Complex.I_sq]
    ring
  rw [h, pairRe_apply, pairRe_apply, mul_assoc, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem solid_mode_cartesian_jets {l : ℕ} {P : Space → ℝ}
    (hP : IsSolidHarmonic l P) {q : ℝ → ℝ} {x : Space} (hx : x ≠ 0)
    (hq : ContDiffAt ℝ 2 q ‖x‖) :
    let r := ‖x‖
    let F := fun y : Space => P y * q ‖y‖
    fderiv ℝ F x x = P x * (r * deriv q r + l * q r) ∧
    iteratedFDeriv ℝ 2 F x (fun _ => x) =
      P x * (r ^ 2 * deriv (deriv q) r + 2 * l * r * deriv q r +
        (l : ℝ) * (l - 1) * q r) ∧
    Laplacian.laplacian F x = P x * (deriv (deriv q) r + (2 * l + 2) * (deriv q r / r)) := by
  let r := ‖x‖
  let F := fun y : Space => P y * q ‖y‖
  let G := fun s : ℝ => P x * (s ^ l * q (s * r))
  have hF : ContDiffAt ℝ 2 F x :=
    (hP.contDiff.of_le (m := 2) (by simp)).contDiffAt.mul
      (hq.comp x (contDiffAt_norm ℝ hx))
  have hline (s : ℝ) : HasDerivAt (fun a : ℝ => a • x) x s := by
    simpa only [one_smul] using (hasDerivAt_id' s).smul_const x
  have hnear : (fun s : ℝ => F (s • x)) =ᶠ[𝓝 (1 : ℝ)] G := by
    filter_upwards [Ioi_mem_nhds (zero_lt_one' ℝ)] with s hs
    dsimp only [F, G, r]
    rw [hP.homogeneous, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    ring
  have hqnear : ∀ᶠ s : ℝ in 𝓝 1, ContDiffAt ℝ 2 q (s * r) := by
    have ht : Tendsto (fun s : ℝ => s * r) (𝓝 1) (𝓝 r) := by
      have hc : Continuous (fun s : ℝ => s * r) := continuous_id.mul continuous_const
      have ht := hc.continuousAt (x := (1 : ℝ)).tendsto
      rwa [one_mul] at ht
    exact ht.eventually (hq.eventually (by norm_num))
  have hpower (s : ℝ) (hs : s ≠ 0) :
      HasDerivAt (fun a : ℝ => a ^ l) (s ^ l * ((l : ℝ) / s)) s :=
    (hasDerivWithinAt_ballDegreeFactor l (s := univ) hs).hasDerivAt Filter.univ_mem
  have hG' (s : ℝ) (hs : s ≠ 0) (hqs : ContDiffAt ℝ 2 q (s * r)) :
      HasDerivAt G (P x * (s ^ l * (deriv q (s * r) * r + (l : ℝ) / s * q (s * r)))) s := by
    have hq₁ := (hqs.differentiableAt (by norm_num)).hasDerivAt.scomp s
      ((hasDerivAt_id' s).mul_const r)
    simp only [one_mul] at hq₁
    refine (((hpower s hs).mul hq₁).const_mul (P x)).congr_deriv ?_
    simp only [Function.comp_apply, smul_eq_mul]
    ring
  have hG₁ := (hG' 1 one_ne_zero (by simpa only [one_mul] using hq)).deriv
  have hG₂ : deriv (deriv G) 1 =
      P x * (r ^ 2 * deriv (deriv q) r + 2 * (l : ℝ) * r * deriv q r +
        (l : ℝ) * (l - 1) * q r) := by
    have hn : deriv G =ᶠ[𝓝 (1 : ℝ)] fun s =>
        P x * (s ^ l * (deriv q (s * r) * r + (l : ℝ) / s * q (s * r))) := by
      filter_upwards [hqnear, Ioi_mem_nhds (zero_lt_one' ℝ)] with s hs hpos
      exact (hG' s hpos.ne' hs).deriv
    have hscale := (hasDerivAt_id' (1 : ℝ)).mul_const r
    have hs : ‖x‖ = 1 * r := (one_mul r).symm
    have hq₁ := (hq.differentiableAt (by norm_num)).hasDerivAt.scomp_of_eq 1 hscale hs
    have hdq : ContDiffAt ℝ 1 (deriv q) ‖x‖ := hq.derivWithin (by norm_num)
    have hq₂ := (hdq.differentiableAt one_ne_zero).hasDerivAt.scomp_of_eq 1 hscale hs
    have hquot := (hasDerivAt_const (1 : ℝ) (l : ℝ)).fun_div (hasDerivAt_id' 1) one_ne_zero
    rw [hn.deriv_eq]
    have hprod := (((hpower 1 one_ne_zero).mul
      ((hq₂.mul_const r).add (hquot.mul hq₁))).const_mul (P x)).deriv
    change deriv (fun s : ℝ => P x * (s ^ l * (deriv q (s * r) * r +
      (l : ℝ) / s * q (s * r)))) 1 = _ at hprod
    rw [hprod]
    simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, smul_eq_mul, one_mul,
      one_pow, div_one, mul_one, zero_sub, r]
    ring
  have hfirst := (hF.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 1
    (hline 1) (one_smul ℝ x).symm
  have hsmooth : ContDiffAt ℝ 2 (fun s : ℝ => s • x) 1 :=
    contDiffAt_id.smul contDiffAt_const
  have hsecond := iteratedDeriv_vcomp_two (g := F) (by simpa only [one_smul] using hF) hsmooth
  have hlinear : iteratedDeriv 2 (fun s : ℝ => s • x) 1 = 0 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (fun s : ℝ => s • x) = fun _ => x from funext fun s => (hline s).deriv,
      deriv_const]
  have hsecond' : iteratedFDeriv ℝ 2 F x (fun _ => x) = deriv (deriv G) 1 := by
    simp only [one_smul, (hline 1).deriv, hlinear, map_zero, add_zero] at hsecond
    rw [← hsecond]
    change iteratedDeriv 2 (fun s : ℝ => F (s • x)) 1 = _
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one,
      hnear.deriv.deriv_eq]
  change fderiv ℝ F x x = _ ∧ iteratedFDeriv ℝ 2 F x (fun _ => x) = _ ∧ _
  refine ⟨?_, hsecond'.trans hG₂,
    laplacian_solid_harmonic_mul_comp_norm hx ((hP.contDiff.of_le (by simp)).contDiffAt)
      (hP.laplacian_eq_zero x) (fun s y _ => hP.homogeneous s y) hq⟩
  rw [← hfirst.deriv]
  change deriv (fun s : ℝ => F (s • x)) 1 = _
  rw [hnear.deriv_eq, hG₁]
  simp only [one_pow, one_mul, div_one]
  ring

/-- The angular jet in the Cartesian operator agrees off the axis with the
spherical eigenvalue acting on the radial profile times the solid harmonic. -/
theorem IsSolidHarmonic.angularJet_mul_radial {l : ℕ} {P : Space → ℝ}
    (hP : IsSolidHarmonic l P) {q : ℝ → ℝ} {x : Space} (hx : x ≠ 0)
    (hq : ContDiffAt ℝ 2 q ‖x‖) :
    let F := fun y : Space => P y * q ‖y‖
    ‖x‖ ^ 2 * Laplacian.laplacian F x - iteratedFDeriv ℝ 2 F x (fun _ => x) -
      2 * fderiv ℝ F x x = -(l : ℝ) * (l + 1) * F x := by
  dsimp only
  obtain ⟨h₁, h₂, hΔ⟩ := solid_mode_cartesian_jets hP hx hq
  rw [h₁, h₂, hΔ]
  field_simp [norm_ne_zero_iff.mpr hx]
  ring

private theorem pairRe_mul (c j z : ℂ) :
    pairRe (j * c) z = pairRe c (j * z) := by
  rw [pairRe_apply, pairRe_apply, mul_comm j c, mul_assoc]

private theorem cartesian_mode_algebra {α ν r : ℝ} {v : ℝ → ℝ} (l : ℕ)
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v) (hr : r ≠ 0)
    (hw : 1 - v r ^ 2 ≠ 0) (ha : radialA α (v r) ≠ 0)
    (u p q h : ℂ)
    (he : q + (↑(2 * l + 2 : ℕ) / r : ℝ) • p -
      (ballFourierC₁ α ν v r * p + ballFourierC₀ l α ν v r * u) = h) :
    ballAngularScale r • (q + ((2 * (l : ℝ) + 2) / r) • p) +
      ballCartesianHessian α v r •
        (r ^ 2 • q + (2 * (l : ℝ) * r) • p + ((l : ℝ) * (l - 1)) • u) +
      ballCartesianDrift α v r • (r • p + (l : ℝ) • u) -
      (2 * (1 + 2 * α) * modeTaylorQuotient v r) •
        (r • ((Complex.I * ν) * p) + (l : ℝ) • ((Complex.I * ν) * u)) +
      ((1 + 2 * α) * (1 - v r ^ 2) * ν ^ 2) • u = radialA α (v r) • h := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hsub := ballFourierMode_substitution (ν := ν) l hv ho hr hw ha u p q
  have hcast : (q + (↑(2 * l + 2 : ℕ) : ℂ) / r * p -
      (ballFourierC₁ α ν v r * p + ballFourierC₀ l α ν v r * u)) = h := by
    simpa only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_natCast] using he
  rw [hcast] at hsub
  apply mul_left_cancel₀ (pow_ne_zero l hrC)
  rw [show radialA α (v r) • h = (radialA α (v r) : ℂ) * h from rfl]
  rw [mul_left_comm ((r : ℂ) ^ l), ← mul_assoc, ← hsub]
  rw [ballCartesianHessian_eq hv ho hr hw, ballCartesianDrift_eq hv ho hr hw,
    modeTaylorQuotient_eq hv hr, ho.map_zero, sub_zero,
    ballFourierDrift, ballFourierPotential, ballAngularScale_eq hr]
  simp only [Complex.real_smul]
  push_cast
  have hS : Complex.sinh (r : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sinh]
    exact Complex.ofReal_ne_zero.mpr (fun hzero => hr (Real.sinh_eq_zero.mp hzero))
  field_simp [hrC, hS]
  ring

private theorem acousticModePair_operator_of_ne_zero
    {l : ℕ} {R α ν : ℝ} {a : ℂ} {v : ℝ → ℝ} {h u p : ℝ → ℂ}
    (hs : IsComplexRegularCenterSolution l R a h
      (ballFourierC₁ α ν v) (ballFourierC₀ l α ν v) u p)
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v) {P : Space → ℝ}
    (hP : IsSolidHarmonic l P) (hu : ContDiffOn ℝ ∞ u (Ioo (-R) R))
    (t : ℝ) {x : Space} (hx : x ≠ 0) (hr : ‖x‖ ∈ Ioo (-R) R)
    (hw : 1 - v ‖x‖ ^ 2 ≠ 0) (ha : radialA α (v ‖x‖) ≠ 0) :
    acousticCartesianBallOperator α v (acousticModePair ν P u) t x =
      acousticModePair ν P (fun r => radialA α (v r) • h r) t x := by
  let r := ‖x‖
  let c := acousticTimeCharacter ν t
  let j := Complex.I * (ν : ℂ)
  let q := complexRegularCenterSource h (ballFourierC₁ α ν v) (ballFourierC₀ l α ν v) u p r -
    (↑(2 * l + 2 : ℕ) / r : ℝ) • p r
  have hr₀ : r ≠ 0 := norm_ne_zero_iff.mpr hx
  have hmem : Icc (-R) R ∈ 𝓝 r :=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hr) Ioo_subset_Icc_self
  have hpos := (hs.hasDerivWithinAt_position r (Ioo_subset_Icc_self hr)).hasDerivAt hmem
  have hvel : HasDerivAt p q r :=
    (hs.hasDerivWithinAt_velocity r (Ioo_subset_Icc_self hr) hr₀).hasDerivAt hmem
  have hprofile (b : ℂ) : ContDiffAt ℝ 2 (fun z => pairRe b (u z)) r :=
    ((pairRe b).contDiff.comp_contDiffAt r (hu.contDiffAt (isOpen_Ioo.mem_nhds hr))).of_le (by simp)
  have hd (b : ℂ) : deriv (fun z => pairRe b (u z)) r = pairRe b (p r) :=
    ((pairRe b).hasFDerivAt.comp_hasDerivAt r hpos).deriv
  have hdd : deriv (deriv (fun z => pairRe c (u z))) r = pairRe c q := by
    have he : deriv (fun z => pairRe c (u z)) =ᶠ[𝓝 r] fun z => pairRe c (p z) := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with z hz
      have hn := Filter.mem_of_superset (isOpen_Ioo.mem_nhds hz)
        (Ioo_subset_Icc_self (a := -R) (b := R))
      exact ((pairRe c).hasFDerivAt.comp_hasDerivAt z
        ((hs.hasDerivWithinAt_position z (Ioo_subset_Icc_self hz)).hasDerivAt hn)).deriv
    exact he.deriv_eq.trans ((pairRe c).hasFDerivAt.comp_hasDerivAt r hvel).deriv
  obtain ⟨hgrad, hhess, hlap⟩ := solid_mode_cartesian_jets hP hx (hprofile c)
  have hmixed := (solid_mode_cartesian_jets hP hx (hprofile (j * c))).1
  rw [hd] at hgrad hmixed
  rw [hd, hdd] at hhess hlap
  have he : q + (↑(2 * l + 2 : ℕ) / r : ℝ) • p r -
      (ballFourierC₁ α ν v r * p r + ballFourierC₀ l α ν v r * u r) = h r := by
    dsimp only [q, complexRegularCenterSource]
    abel
  have hreal := congrArg (pairRe c)
    (cartesian_mode_algebra l hv ho hr₀ hw ha (u r) (p r) q (h r) he)
  simp only [map_add, map_sub, map_smul, smul_eq_mul] at hreal
  rw [acousticCartesianBallOperator]
  simp_rw [acousticModePair_time_second, acousticModePair_time_first]
  rw [show acousticModePair ν P u t = fun y => P y * pairRe c (u ‖y‖) from
    funext (acousticModePair_eq ν P u t), acousticModePair_eq]
  change ballAngularScale r * _ + ballCartesianHessian α v r * _ +
    ballCartesianDrift α v r * _ - 2 * (1 + 2 * α) * modeTaylorQuotient v r * _ -
      (1 + 2 * α) * (1 - v r ^ 2) * _ = P x * pairRe c (radialA α (v r) • h r)
  rw [hgrad, hhess, hlap, hmixed, pairRe_mul, pairRe_mul, map_smul, smul_eq_mul, ← hreal]
  ring

private theorem continuousOn_acousticModePair_operator {R α ν : ℝ} (hR : 0 < R)
    {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v)
    (hw : ∀ r ∈ Icc (-R) R, 1 - v r ^ 2 ≠ 0)
    {P : Space → ℝ} (hP : ContDiff ℝ ∞ P) {u : ℝ → ℂ}
    (hu : ContDiffOn ℝ ∞ u (Ioo (-R) R))
    (he : ∀ r ∈ Ioo (-R) R, u (-r) = u r) (t : ℝ) :
    ContinuousOn (acousticCartesianBallOperator α v (acousticModePair ν P u) t)
      (Metric.ball 0 R) := by
  let B := Metric.ball (0 : Space) R
  let F := acousticModePair ν P u
  let c := acousticTimeCharacter ν t
  have hn : MapsTo (fun x : Space => ‖x‖) B (Icc (-R) R) := by
    intro x hx
    have hx' : ‖x‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using (show x ∈ Metric.ball (0 : Space) R from hx)
    exact ⟨(neg_nonpos.mpr hR.le).trans (norm_nonneg _), hx'.le⟩
  have hU : ContDiffOn ℝ ∞ (F t) B := by
    exact (contDiffOn_pairRe_solid hR hP hu he c).congr
      (fun x _ => acousticModePair_eq ν P u t x)
  have hT : ContDiffOn ℝ ∞ (fun x => deriv (fun s => F s x) t) B := by
    simp_rw [F, acousticModePair_time_first]
    exact contDiffOn_pairRe_solid hR hP hu he _
  have hTT : ContinuousOn (fun x => deriv (fun s => deriv (fun a => F a x) s) t) B := by
    simp_rw [F, acousticModePair_time_second]
    exact continuousOn_const.mul (contDiffOn_pairRe_solid hR hP hu he c).continuousOn
  have hgrad := (hU.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)).clm_apply
    continuousOn_id
  have hmix := (hT.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)).clm_apply
    continuousOn_id
  have hhess := ContinuousOn.continuousOn_iteratedFDeriv (k := 2) hU Metric.isOpen_ball (by simp)
  have heval (W : Space → Fin 2 → Space) (hW : Continuous W) :
      ContinuousOn (fun x => iteratedFDeriv ℝ 2 (F t) x (W x)) B :=
    continuous_eval.comp_continuousOn (hhess.prodMk hW.continuousOn)
  have hlap : ContinuousOn (Laplacian.laplacian (F t)) B := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin 3) ℝ)]
    exact continuousOn_finsetSum _ fun i _ =>
      heval (fun _ => ![EuclideanSpace.basisFun (Fin 3) ℝ i,
        EuclideanSpace.basisFun (Fin 3) ℝ i]) continuous_const
  have hs : Continuous (fun r => sinhc r ^ 2) := contDiff_sinhc.continuous.pow 2
  have hS : Continuous (fun r => (sinhc r ^ 2)⁻¹) :=
    hs.inv₀ (fun r => pow_ne_zero _ (sinhc_pos r).ne')
  have hQ : Continuous ballAngularCorrection :=
    (contDiff_modeTaylorQuotient (contDiff_modeTaylorQuotient (contDiff_sinhc.pow 2))).continuous.div
      hs (fun r => pow_ne_zero _ (sinhc_pos r).ne')
  have hV := (contDiff_modeTaylorQuotient hv).continuous
  have hd := (ContDiff.deriv' (n := ∞) (by simpa using hv)).continuous
  have hw' : Continuous (fun r => 1 - v r ^ 2) := continuous_const.sub (hv.continuous.pow 2)
  have hH : ContinuousOn (ballCartesianHessian α v) (Icc (-R) R) :=
    hQ.continuousOn.sub
      (((continuous_const.mul (hV.pow 2)).continuousOn).div hw'.continuousOn hw)
  have hD : ContinuousOn (ballCartesianDrift α v) (Icc (-R) R) :=
    ((((continuous_const.mul hV).mul hd).continuousOn).div (hw'.pow 2).continuousOn
      (fun r hr => pow_ne_zero _ (hw r hr))).add
        ((continuous_const.mul
          ((contDiff_modeTaylorQuotient
            (contDiff_modeTaylorQuotient contDiff_radialCoth)).continuous.add hQ)).continuousOn)
  unfold acousticCartesianBallOperator
  exact ((((hS.comp continuous_norm).continuousOn.mul hlap).add
    ((hH.comp continuous_norm.continuousOn hn).mul
      (heval _ (continuous_pi fun _ => continuous_id)))).add
    ((hD.comp continuous_norm.continuousOn hn).mul hgrad)).sub
    ((continuous_const.mul (hV.comp continuous_norm)).continuousOn.mul hmix) |>.sub
    ((continuous_const.mul (hw'.comp continuous_norm)).continuousOn.mul hTT)

/-- On a punctured ball, the Cartesian pair agrees with the Fourier pair in polar
coordinates, including the degree factor in its radial amplitude. -/
theorem IsSolidHarmonic.acousticModePair_eq_polar {l : ℕ} {P : Space → ℝ}
    (hP : IsSolidHarmonic l P) (ν : ℝ) (u : ℝ → ℂ) (t : ℝ) {x : Space} (hx : x ≠ 0) :
    acousticModePair ν P u t x =
      P (‖x‖⁻¹ • x) * (2 * (acousticTimeCharacter ν t * ((‖x‖ : ℂ) ^ l * u ‖x‖)).re) := by
  rw [acousticModePair, solid_eq_radial_pow_mul_unit (fun r y _ => hP.homogeneous r y) hx]
  rw [← Complex.ofReal_pow,
    show acousticTimeCharacter ν t * ((‖x‖ ^ l : ℝ) * u ‖x‖) =
      (‖x‖ ^ l : ℝ) * (acousticTimeCharacter ν t * u ‖x‖) by ring]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- A regular complex solution with smooth even divided forcing gives a real smooth
solution of the background Cartesian equation on the full open ball. The physical
source restores the factor (A_b) removed in the divided radial equation. -/
theorem IsComplexRegularCenterSolution.acousticModePair_cartesian
    {l : ℕ} {R α ν : ℝ} {a : ℂ} {v : ℝ → ℝ} {h u p : ℝ → ℂ}
    (hs : IsComplexRegularCenterSolution l R a h
      (ballFourierC₁ α ν v) (ballFourierC₀ l α ν v) u p)
    (hR : 0 < R) (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v)
    (hw : ∀ r ∈ Icc (-R) R, 1 - v r ^ 2 ≠ 0)
    (ha : ∀ r ∈ Icc (-R) R, radialA α (v r) ≠ 0)
    {P : Space → ℝ} (hP : IsSolidHarmonic l P)
    (hh : ContDiffOn ℝ ∞ h (Icc (-R) R)) (he : Function.Even h) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Space => acousticModePair ν P u z.1 z.2)
        (univ ×ˢ Metric.ball 0 R) ∧
      ∀ t x, x ∈ Metric.ball (0 : Space) R →
        acousticCartesianBallOperator α v (acousticModePair ν P u) t x =
          acousticModePair ν P (fun r => radialA α (v r) • h r) t x := by
  obtain ⟨hc₁, hc₀⟩ := contDiffOn_ballFourierCoefficients (ν := ν) l hv hw ha
  have hu := (hs.contDiffOn hR hh hc₁ hc₀).1.mono Ioo_subset_Icc_self
  obtain ⟨ec₁, ec₀⟩ := ballFourierCoefficients_parity ho l α ν
  have hpar := hs.parity hR hh.continuousOn hc₁.continuousOn hc₀.continuousOn he ec₁ ec₀
  have eu (r : ℝ) (hr : r ∈ Ioo (-R) R) := (hpar r (Ioo_subset_Icc_self hr)).1
  refine ⟨contDiffOn_acousticModePair hR hP.contDiff hu eu ν, ?_⟩
  intro t
  let B := Metric.ball (0 : Space) R
  let g := fun r => radialA α (v r) • h r
  have hg : ContDiffOn ℝ ∞ g (Icc (-R) R) :=
    (contDiffOn_radialA_fourier hv.contDiffOn hw).smul hh
  have eg : Function.Even g := by
    intro r
    simp only [g, radialA, ho.eq, neg_sq, he.eq]
  have hsource : ContinuousOn (acousticModePair ν P g t) B := by
    exact ((contDiffOn_pairRe_solid hR hP.contDiff (hg.mono Ioo_subset_Icc_self)
      (fun r _ => eg r) (acousticTimeCharacter ν t)).congr
        (fun x _ => acousticModePair_eq ν P g t x)).continuousOn
  have hpunctured : EqOn (acousticCartesianBallOperator α v (acousticModePair ν P u) t)
      (acousticModePair ν P g t) (({0}ᶜ : Set Space) ∩ B) := by
    intro x hx
    have hx' : ‖x‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using (show x ∈ Metric.ball (0 : Space) R from hx.2)
    have hr : ‖x‖ ∈ Ioo (-R) R :=
      ⟨(neg_lt_zero.mpr hR).trans_le (norm_nonneg x), hx'⟩
    have hr' := Ioo_subset_Icc_self hr
    exact acousticModePair_operator_of_ne_zero hs hv ho hP hu t hx.1 hr
      (hw _ hr') (ha _ hr')
  exact hpunctured.of_subset_closure
    (continuousOn_acousticModePair_operator hR hv hw hP.contDiff hu eu t)
    hsource inter_subset_right (by
      rw [inter_comm]
      exact (dense_compl_singleton (0 : Space)).open_subset_closure_inter Metric.isOpen_ball)

/-- The complex degree coefficient obtained by projecting the two real components
of an ambient forcing against the same real solid harmonic. -/
@[expose] noncomputable def complexHarmonicModeForcing
    (P : Space → ℝ) (H : Space → ℂ) (r : ℝ) : ℂ :=
  (harmonicModeForcing P (fun x => (H x).re) r : ℂ) +
    Complex.I * (harmonicModeForcing P (fun x => (H x).im) r : ℂ)

/-- A smooth ambient forcing coefficient has a smooth even radial quotient after
removing its degree factor and the radial principal coefficient. Solving that
regular equation reconstructs the physical solution for the projected pair. -/
theorem exists_acousticModePair_projected_forcing
    {l : ℕ} {R α : ℝ} {P : Space → ℝ} {H : Space → ℂ} {v : ℝ → ℝ}
    (hP : IsSolidHarmonic l P) (hH : ContDiff ℝ ∞ H)
    (hR : 0 < R) (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v)
    (hw : ∀ r ∈ Icc (-R) R, 1 - v r ^ 2 ≠ 0)
    (ha : ∀ r ∈ Icc (-R) R, radialA α (v r) ≠ 0)
    (m : Fin 2 → ℤ) (Ω : Fin 2 → ℝ) (ε : ℝ) (a : ℂ) :
    let ν := acousticModeFrequency m Ω ε
    ∃ f u p : ℝ → ℂ,
      ContDiff ℝ ∞ f ∧ Function.Even f ∧
      (∀ r, complexHarmonicModeForcing P H r = (r : ℂ) ^ l * f r) ∧
      IsComplexRegularCenterSolution l R a (fun r => (radialA α (v r))⁻¹ • f r)
        (ballFourierC₁ α ν v) (ballFourierC₀ l α ν v) u p ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × Space => acousticModePair ν P u z.1 z.2)
        (univ ×ˢ Metric.ball 0 R) ∧
      ∀ t x, x ∈ Metric.ball (0 : Space) R →
        acousticCartesianBallOperator α v (acousticModePair ν P u) t x =
          acousticModePair ν P f t x := by
  intro ν
  obtain ⟨f₁, h₁, e₁, hf₁, _⟩ := exists_even_harmonicModeForcing_quotient l
    hP.contDiff hP.homogeneous hP.laplacian_eq_zero (Complex.reCLM.contDiff.comp hH)
  obtain ⟨f₂, h₂, e₂, hf₂, _⟩ := exists_even_harmonicModeForcing_quotient l
    hP.contDiff hP.homogeneous hP.laplacian_eq_zero (Complex.imCLM.contDiff.comp hH)
  let f (r : ℝ) : ℂ := f₁ r + Complex.I * f₂ r
  have hf : ContDiff ℝ ∞ f := (Complex.ofRealCLM.contDiff.comp h₁).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h₂))
  have ef : Function.Even f := fun r => by simp only [f, e₁.eq, e₂.eq]
  let g (r : ℝ) := (radialA α (v r))⁻¹ • f r
  have hg : ContDiffOn ℝ ∞ g (Icc (-R) R) :=
    ((contDiffOn_radialA_fourier hv.contDiffOn hw).inv ha).smul hf.contDiffOn
  have eg : Function.Even g := by
    intro r
    simp only [g, radialA, ho.eq, neg_sq, ef.eq]
  obtain ⟨u, p, hs, _⟩ := exists_complexRegularBallMode l hR a hv ho hw ha hg eg
  obtain ⟨hu, hEq⟩ := hs.acousticModePair_cartesian hR hv ho hw ha hP hg eg
  refine ⟨f, u, p, hf, ef, ?_, hs, hu, ?_⟩
  · intro r
    rw [complexHarmonicModeForcing]
    change (harmonicModeForcing P (Complex.reCLM ∘ H) r : ℂ) +
      Complex.I * (harmonicModeForcing P (Complex.imCLM ∘ H) r : ℂ) = _
    rw [hf₁, hf₂]
    simp only [f, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  · intro t x hx
    have hr : ‖x‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hx
    have hr' : ‖x‖ ∈ Icc (-R) R :=
      ⟨(neg_nonpos.mpr hR.le).trans (norm_nonneg x), hr.le⟩
    rw [hEq t x hx, acousticModePair_eq, acousticModePair_eq]
    simp only [g, smul_smul, mul_inv_cancel₀ (ha _ hr'), one_smul]

end NLW
