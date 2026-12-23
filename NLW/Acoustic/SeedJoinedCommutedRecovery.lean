module

public import NLW.Acoustic.SeedModalPhysicalSolve
public import NLW.Acoustic.SeedPhysicalJetRecovery

import all NLW.Radial.JoinedPhysicalCoreLinear
import Mathlib.Tactic.Ring

/-! # Commuted physical jets on the joined seed core

The separated physical shoots give a dense low source map and compatible
energy jets. Constant modal multipliers preserve the seam and exterior
conditions. On the shell, the second normal derivative is recovered after
forming the real superposition, with the frequency and degree factors in
the differentiated slots.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

namespace NLW

section Core

open JoinedSeparatedModeIndex (frequency degree harmonic ball shell)

variable {R a S α : ℝ} {Ω : ℝ × ℝ} {v : ℝ → ℝ} {c : OuterCoefficients}

local notation "Mode" => JoinedSeparatedModeIndex R a c.xc
local notation "Energy" => JoinedPhysicalModalL2 R a c.xc S
local notation "Src" => JoinedL2Source R a c.xc S 1 1

/-- Section 5.6. The load map is dense in the physical low source space, with the ball coefficient
included before taking the modal sum. -/
theorem denseRange_seedJoinedCommutedPhysicalLoad
    [DecidableEq Mode] (hR : 0 < R) (hv : ContDiff ℝ ∞ v)
    (hden : ∀ x ∈ Icc (-R) R, 1 - v x ^ 2 ≠ 0)
    (hA : ∀ x ∈ Icc (-R) R, radialA α (v x) ≠ 0) :
    let load : (Mode →₀ ℝ) →ₗ[ℝ] Src := joinedModalSuperposition
      (joinedPhysicalModeSource frequency degree harmonic ball shell
        (fun i => i.isSolidHarmonic.contDiff.continuous)
        (contDiffOn_ballForcing_radialA (α := α) hv hden).continuousOn
        (fun i => i.ball_smooth_even.1.continuousOn.mono
          (fun _ hx => ⟨(neg_nonpos.mpr hR.le).trans hx.1, hx.2⟩))
        (fun i => i.shell_continuous.continuousOn))
    DenseRange load := by
  exact denseRange_joinedPhysicalModeSource (a := a) (b := c.xc) (S := S) hR hv hden
    (fun x hx => hA x ⟨(neg_nonpos.mpr hR.le).trans hx.1, hx.2⟩)

/-- Apply a constant complex multiplier to both amplitudes of a joined
mode, preserving the matching value and the zero exterior trace. -/
noncomputable def seedJoinedCommutedScaleMode {b : ℝ}
    (q : JoinedSmoothJetMode R a b) (η : ℂ) : JoinedSmoothJetMode R a b where
  frequency := q.frequency
  degree := q.degree
  harmonic := q.harmonic
  solid := q.solid
  ballQuotient := fun x => η * q.ballQuotient x
  shellValue := fun x => η * q.shellValue x
  ball_smooth := contDiffOn_const.mul q.ball_smooth
  ball_even := fun x hx => congrArg (fun z => η * z) (q.ball_even x hx)
  shell_smooth := contDiffOn_const.mul q.shell_smooth
  seam := by
    rw [← q.seam]
    ring
  outer := by
    rw [q.outer, mul_zero]

/-- Section 5.5. Multiplying each mode by a constant complex symbol, as for a word of phase
derivatives, preserves the joined energy conditions. The seam test reads the same value on the two
sides. -/
theorem exists_seedJoinedCommutedPhysicalEnergy
    (p : ℕ) (_hp : Odd p) {pMin : ℕ} (_hpMin : pMin ≤ p)
    {ε ε₀ K : ℝ} (_hε : ε ∈ Ioo 0 ε₀)
    (hR : 0 < R) (ha : a < c.xc) (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v)
    (hden : ∀ x ∈ Icc (-R) R, 1 - v x ^ 2 ≠ 0)
    (hA : ∀ x ∈ Icc (-R) R, radialA α (v x) ≠ 0)
    (shoot : ∀ i : Mode, PhysicalJoinedDirichletMode ε α a R K S v c
      i.frequency Ω i.degree i.harmonic i.ball i.shell)
    (η : Mode → ℂ) :
    let mode (i : Mode) : JoinedSmoothJetMode R a c.xc := seedJoinedCommutedScaleMode
      ((shoot i).toJoinedSmoothJetMode hR i.isSolidHarmonic hv ho hden hA
        i.ball_smooth_even.1 i.ball_smooth_even.2) (η i)
    let jet : (Mode →₀ ℝ) →ₗ[ℝ] Energy :=
      joinedModalSuperposition (fun i => (mode i).jet ε Ω S hR ha)
    (∀ w, jet w ∈ joinedCompatibleSpace ε Ω S hR ha) ∧
    (∀ w, joinedPhysicalModalTrace ha (jet w) = 0) ∧
    (∀ w (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f), f c.xc = 0 →
      joinedCompatibleShellRadialTest f hf (jet w) = 0) ∧
    (∀ w {u : ℝ} (hu : 0 < u) (huR : u ≤ R) (hS : S ≠ 0)
      (k : C(OuterTorus × UnitSphere, ℝ)) (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f),
      f u = 0 → f R = 1 →
      joinedCompatibleBallRadialTest hu k f hf (jet w) =
        ⟪ContinuousMap.toLp 2 (joinedAngularArea S • outerTransverseMeasure) ℝ k,
          joinedCompatibleShellRadialTest (fun _ => 1) contDiff_const (jet w)⟫_ℝ) := by
  intro mode jet
  have hmem (w : Mode →₀ ℝ) : jet w ∈ joinedCompatibleSpace ε Ω S hR ha := by
    simp only [jet, joinedModalSuperposition, Finsupp.lsum_apply, Finsupp.sum,
      LinearMap.smulRight_apply, LinearMap.id_apply]
    exact (joinedCompatibleSpace ε Ω S hR ha).sum_mem fun i _ =>
      (joinedCompatibleSpace ε Ω S hR ha).smul_mem _ ((mode i).jet_mem_joinedCompatibleSpace hR ha)
  refine ⟨hmem, ?_, ?_, ?_⟩
  · intro w
    exact joinedPhysicalModalTrace_eq_zero_of_mem_joinedCompatibleSpace hR ha (hmem w)
  · intro w f hf hfb
    exact joinedCompatibleShellRadialTest_eq_zero hR ha (hmem w) hf hfb
  · intro w u hu huR hS k f hf hfu hfR
    exact joinedCompatibleSeam_eq hR ha (hmem w) hu huR hS k hf hfu hfR

end Core

section Shell

variable {ι : Type*} {ε α a R K S : ℝ} {Ω : ℝ × ℝ} {v : ℝ → ℝ}
  {c : OuterCoefficients} {m : ι → ℤ × ℤ} {l : ι → ℕ} {Y : ι → Space → ℝ}
  {h g : ι → ℝ → ℂ}

local notation "ShellChart" => ℝ × (OuterTorus × UnitSphere)

/-- The four shell profiles of lower normal order. The mixed and angular
profiles carry the time symbol and the spherical eigenvalue. -/
noncomputable def seedJoinedShellLower (a b ε : ℝ) (Ω : ℝ × ℝ)
    (m : ι → ℤ × ℤ) (l : ι → ℕ) (F : ι → ℝ → ℂ) :
    Fin 4 → ι → ℝ → ℂ :=
  ![fun i => derivWithin (F i) (Icc a b),
    fun i x => (Complex.I * ((ε * matchedBallFrequency (m i) Ω ε : ℝ) : ℂ)) *
      derivWithin (F i) (Icc a b) x,
    fun i x => ((-(l i : ℝ) * ((l i : ℝ) + 1) : ℝ) : ℂ) * F i x,
    F]

/-- The coefficients of the lower normal slots in the expanded shell
operator. They are common to the whole modal superposition. -/
noncomputable def seedJoinedShellLowerCoeff (ε S : ℝ) (c : OuterCoefficients)
    (P₁ : ℝ → ℝ) (x : ℝ) : Fin 4 → ℝ :=
  ![P₁ x - ε * c.B, c.k, c.b x / (4 * S ^ 2), -c.q x]

/-- Section 5.5. Expansion of the physical shell flux equation gives a second-normal recovery
identity for the real superposition of commuted shoots, up to both endpoints. -/
theorem seedJoinedShellNormal_eq_of_commutedShoots
    (shoot : ∀ i, PhysicalJoinedDirichletMode ε α a R K S v c
      (m i) Ω (l i) (Y i) (h i) (g i))
    (s : Finset ι) (η : ι → ℂ) (ha : a < c.xc)
    (hP₀ : ∀ x ∈ Icc a c.xc, c.P x ≠ 0) {P₁ : ℝ → ℝ}
    (hP : ∀ x ∈ Icc a c.xc,
      HasDerivWithinAt (fun r => (c.P r : ℂ)) (P₁ x : ℂ) (Icc a c.xc) x)
    (z : ShellChart) (hz : z.1 ∈ Icc a c.xc) :
    let F := fun i x => η i * (shoot i).shellAmplitude x
    let U := fun i => derivWithin (F i) (Icc a c.xc)
    let W := fun i => derivWithin (U i) (Icc a c.xc)
    let trace := fun A => joinedModalTrace s m Y A z.1 z.2.1 z.2.2
    c.P z.1 * trace W = trace (fun i x => η i * g i x) -
      ∑ j : Fin 4, seedJoinedShellLowerCoeff ε S c P₁ z.1 j *
        trace (seedJoinedShellLower a c.xc ε Ω m l F j) := by
  intro F U W trace
  simp only [trace, joinedModalTrace, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hF₀ : ContDiffOn ℝ ∞ (F i) (Icc a c.xc) :=
    contDiffOn_const.mul (shoot i).smoothShell
  have hF : ContDiffOn ℝ 2 (F i) (Icc a c.xc) := hF₀.of_le (by simp)
  have hmode := (shoot i).matched.shell.const_mul (η i)
  have he := hmode.mul_derivWithin_radial_eq ha hP₀ hP hF hz
  let x := z.1
  let D := Complex.I * ((ε * matchedBallFrequency (m i) Ω ε : ℝ) : ℂ)
  let L : ℂ := ((-(l i : ℝ) * ((l i : ℝ) + 1) : ℝ) : ℂ)
  have hexpand : (c.P x : ℂ) * W i x = η i * g i x -
      (((P₁ x - ε * c.B : ℝ) : ℂ) * U i x +
        (c.k : ℂ) * (D * U i x) +
        ((c.b x / (4 * S ^ 2) : ℝ) : ℂ) * (L * F i x) +
        ((-c.q x : ℝ) : ℂ) * F i x) := by
    change (c.P x : ℂ) * derivWithin (derivWithin (F i) (Icc a c.xc)) (Icc a c.xc) x = _
    rw [he]
    simp only [shellFourierDrift, shellFourierPotential, D, L, F, U,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_one]
    ring
  rw [Fin.sum_univ_four]
  let ev := matchedTorusPair (m i) z.2.1 (Y i z.2.2)
  change c.P x * ev (W i x) = ev (η i * g i x) -
    ((P₁ x - ε * c.B) * ev (U i x) + c.k * ev (D * U i x) +
      c.b x / (4 * S ^ 2) * ev (L * F i x) + (-c.q x) * ev (F i x))
  simpa only [matchedTorusPair_add_amplitude, matchedTorusPair_sub_amplitude,
    matchedTorusPair_real_mul, ev] using congrArg ev hexpand

/-- Section 5.5. Second-normal recovery in any shell center measure uses only bounds on the shared
shell coefficients. The estimate is independent of the number, frequencies, and degrees of the
shoots in the commuted field. -/
theorem norm_seedJoinedShellNormal_toLp_le
    (p : ℕ) (_hp : Odd p) {pMin : ℕ} (_hpMin : pMin ≤ p)
    {ε₀ : ℝ} (_hε : ε ∈ Ioo 0 ε₀)
    (shoot : ∀ i, PhysicalJoinedDirichletMode ε α a R K S v c
      (m i) Ω (l i) (Y i) (h i) (g i))
    (s : Finset ι) (η : ι → ℂ) (ha : a < c.xc) {P₁ : ℝ → ℝ}
    (hP : ∀ x ∈ Icc a c.xc,
      HasDerivWithinAt (fun r => (c.P r : ℂ)) (P₁ x : ℂ) (Icc a c.xc) x)
    {p₀ M : ℝ} (hp₀ : 0 < p₀) (hM : 0 ≤ M)
    (hlo : ∀ x ∈ Icc a c.xc, p₀ ≤ c.P x)
    (hcoef : ∀ x ∈ Icc a c.xc, ∀ j, |seedJoinedShellLowerCoeff ε S c P₁ x j| ≤ M)
    {μ : Measure ShellChart} (hμ : ∀ᵐ z ∂μ, z.1 ∈ Icc a c.xc) :
    let F := fun i x => η i * (shoot i).shellAmplitude x
    let U := fun i => derivWithin (F i) (Icc a c.xc)
    let W := fun i => derivWithin (U i) (Icc a c.xc)
    let trace := fun A (z : ShellChart) => joinedModalTrace s m Y A z.1 z.2.1 z.2.2
    let src := trace (fun i x => η i * g i x)
    let lower := fun j => trace (seedJoinedShellLower a c.xc ε Ω m l F j)
    ∀ (hs : MemLp src 2 μ) (hl : ∀ j, MemLp (lower j) 2 μ) (hw : MemLp (trace W) 2 μ),
      ‖hw.toLp _‖ ≤ p₀⁻¹ * (‖hs.toLp _‖ + M * ∑ j : Fin 4, ‖(hl j).toLp _‖) := by
  intro F U W trace src lower hs hl hw
  have hP₀ (x : ℝ) (hx : x ∈ Icc a c.xc) : c.P x ≠ 0 :=
    (hp₀.trans_le (hlo x hx)).ne'
  have hslots : ∀ᵐ z ∂μ, ∀ j : Fin 4, ((hl j).toLp _) z = lower j z :=
    ae_all_iff.2 fun j => (hl j).coeFn_toLp
  refine Lp.norm_le_of_ae_norm_le Finset.univ (g := hw.toLp _) (s := hs.toLp _)
    (h := fun j : Fin 4 => (hl j).toLp _) (inv_nonneg.2 hp₀.le) hM ?_
  filter_upwards [hμ, hw.coeFn_toLp, hs.coeFn_toLp, hslots] with z hz hwz hsz hlz
  have he := seedJoinedShellNormal_eq_of_commutedShoots shoot s η ha hP₀ hP z hz
  refine norm_le_of_smul_eq_sub_sum Finset.univ hp₀ (hlo z.1 hz)
    (fun j _ => hcoef z.1 hz j) ?_
  simpa only [smul_eq_mul, hwz, hsz, hlz] using he

end Shell

end NLW
