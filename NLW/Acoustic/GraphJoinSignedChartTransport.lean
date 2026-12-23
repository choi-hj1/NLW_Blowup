module

public import NLW.Acoustic.GraphJoinSignedDiagonal
public import NLW.Scalar.GraphScalarFaceExtraction

import all NLW.Acoustic.GraphJoinRealizedLarge
import all NLW.Acoustic.GraphJoinRealizedSigned
import all NLW.Acoustic.GraphJoinSignedDiagonal
import all NLW.Acoustic.GraphJoinSignedExtraction
import all NLW.Scalar.AdjointCoercivity
import all NLW.Scalar.HighRiccatiWeylEnvelope
import Mathlib.Tactic.FieldSimp

/-! # Physical and compact coordinates of the signed graph current -/

public section

noncomputable section

open Filter Function MeasureTheory Set Metric
open scoped ContDiff ComplexConjugate ComplexOrder Topology FourierTransform InnerProductSpace Matrix ENNReal NNReal

namespace NLW

local notation "FT" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))

/-- Convert the complex circles used in extraction to the sine-cosine
coordinates used in the graph Hamiltonian. -/
@[expose] def graphJoinChartPhase (p : WeylPhaseAmbient) : TorusPhase :=
  ((p.1.im, p.1.re), (p.2.im, p.2.re))

/-- The physical rebased phase has precisely the two rotation rates of the
normalized graph chart. -/
theorem hasDerivAt_graph_join_chart_phase (rate : ℝ × ℝ) (L₁ L₂ s t : ℝ) :
    let Ω := (2 * Real.pi * rate.1 / L₁, 2 * Real.pi * rate.2 / L₂)
    let phase := graphJoinChartPhase ∘ graphJoinLargeRebasedPhase rate L₁ L₂ s
    HasDerivAt phase (torusAngularVelocity Ω (phase t)) t := by
  intro Ω phase
  have h (vRate L : ℝ) :
      HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * ((t + s) * vRate / L)) (2 * Real.pi * vRate / L) t := by
    convert ((((hasDerivAt_id t).add_const s).mul_const vRate).div_const L).const_mul (2 * Real.pi) using 1
    all_goals simp only [id_eq, one_mul, mul_div_assoc]
  have ht₁ := (h rate.1 L₁).sin.prodMk (h rate.1 L₁).cos
  have ht₂ := (h rate.2 L₂).sin.prodMk (h rate.2 L₂).cos
  have hangle (a : ℝ) :
      (Complex.exp ((a : ℂ) * Complex.I)).im = Real.sin a ∧
        (Complex.exp ((a : ℂ) * Complex.I)).re = Real.cos a := by
    rw [Complex.exp_ofReal_mul_I]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, - Complex.ofReal_sin, - Complex.ofReal_cos]
  have he : phase = (fun t : ℝ ↦
      ((Real.sin (2 * Real.pi * ((t + s) * rate.1 / L₁)),
        Real.cos (2 * Real.pi * ((t + s) * rate.1 / L₁))),
      (Real.sin (2 * Real.pi * ((t + s) * rate.2 / L₂)),
        Real.cos (2 * Real.pi * ((t + s) * rate.2 / L₂))))) := by
    funext x
    exact Prod.ext (Prod.ext (hangle _).1 (hangle _).2) (Prod.ext (hangle _).1 (hangle _).2)
  rw [he]
  convert ht₁.prodMk ht₂ using 1
  ext <;> simp [Ω, torusAngularVelocity] <;> ring

/-- The physical angular covector sees the entries of the graph metric
without a Fourier normalization factor. -/
theorem graph_join_signed_angular_root_eq_chart_length
    (d : Fin 3 → Fin 3 → Space → ℝ) (y ξ : Space) :
    let M := Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (Matrix.of fun i j ↦ d i j y)
    graphMetricRoot d y ((2 * Real.pi : ℝ)⁻¹ • ξ) =
      Real.sqrt (1 + inner ℝ (M ξ) ξ) := by
  intro M
  have hc : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  unfold graphMetricRoot graphMetricQuadratic
  rw [real_inner_comm, show M = Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)
      (Matrix.of fun i j ↦ d i j y) from rfl, Matrix.inner_toEuclideanCLM]
  congr 2
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change (2 * Real.pi) ^ 2 * (d i j y * (((2 * Real.pi)⁻¹ * ξ i) *
    ((2 * Real.pi)⁻¹ * ξ j))) = ξ i * (d i j y * ξ j)
  field_simp

/-- The extractor's second magnitude coordinate imposes the physical
logarithmic separation threshold, including on probes near the corner. -/
theorem graph_join_chart_log_support_iff {H N L a : ℝ}
    (hH : 0 < H) (hN : 0 < N) (hL : 0 ≤ L) (ha : 0 ≤ a) :
    a / (1 + a) < (twoScaleCoordinates (H * L) N).2 ↔ a * N < H * L := by
  change a / (1 + a) < (H * L / N) / (1 + H * L / N) ↔ _
  have h₀ : 0 ≤ H * L / N := div_nonneg (mul_nonneg hH.le hL) hN.le
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor
  · intro h
    apply (lt_div_iff₀ hN).mp
    linarith only [h]
  · intro h
    have h' := (lt_div_iff₀ hN).mpr h
    linarith only [h']

/-- The reciprocal chart variable represented by the second magnitude
coordinate is exactly `N / H` in the unnormalized physical covector. -/
theorem graph_join_chart_log_radius_eq {P : Type*}
    (b : P × (TorusPhase × Space) → Space →L[ℝ] Space)
    (Q : ResolvedRayPhase Space → ℝ) (p : P) (z : TorusRayPhase Space)
    {H N : ℝ} (hH : 0 < H) (hN : 0 < N)
    (hL : 0 < highGraphChartLength b p 1 z) :
    highGraphChartTest b Q ((p, N / H, 1), z) =
      Q (z.1, z.2.1, (twoScaleCoordinates (H * highGraphChartLength b p 1 z) N).2,
        ‖z.2.2‖⁻¹ • z.2.2) := by
  let L := highGraphChartLength b p 1 z
  have hd : 0 < N / H + L := add_pos (div_pos hN hH) hL
  have he : 0 < 1 + H * L / N := by positivity
  unfold highGraphChartTest
  apply congrArg (fun r : ℝ ↦ Q (z.1, z.2.1, r, ‖z.2.2‖⁻¹ • z.2.2))
  change L / (N / H + L) = (H * L / N) / (1 + H * L / N)
  field_simp

/-- A logarithmic chart probe uses the second scale coordinate of the
matrix extraction. It is a smooth ambient probe whenever the ray probe is. -/
@[expose] def graphJoinLogChartProbe (Q : ResolvedRayPhase Space → ℝ) (w : WeylTestAmbient) : ℝ :=
  Q (graphJoinChartPhase w.1, w.2.1, w.2.2.2.2, w.2.2.1)

theorem contDiff_graphJoinLogChartProbe {Q : ResolvedRayPhase Space → ℝ}
    (hQ : ContDiff ℝ ∞ Q) : ContDiff ℝ ∞ (graphJoinLogChartProbe Q) := by
  have hp : ContDiff ℝ ∞ graphJoinChartPhase :=
    ((Complex.imCLM.contDiff.comp contDiff_fst).prodMk (Complex.reCLM.contDiff.comp contDiff_fst)).prodMk
      ((Complex.imCLM.contDiff.comp contDiff_snd).prodMk (Complex.reCLM.contDiff.comp contDiff_snd))
  exact hQ.comp ((hp.comp contDiff_fst).prodMk
    (contDiff_snd.fst.prodMk (contDiff_snd.snd.snd.snd.prodMk contDiff_snd.snd.fst)))

/-- The cycles-to-radians scale belongs in the metric used by extraction.
With this metric the measured logarithmic probe is the physical chart test
exactly, including both plateau factors. -/
theorem graph_join_measured_log_probe_eq_physical {P : Type*}
    (b : P × (TorusPhase × Space) → Space →L[ℝ] Space) (p : P)
    (Q : ResolvedRayPhase Space → ℝ) (χ ρ : Space → ℂ)
    (ph : WeylPhaseAmbient) (y ξ : Space) {H N : ℝ} (hH : 0 < H) (hN : 0 < N)
    (hL : 0 < highGraphChartLength b p 1 (graphJoinChartPhase ph, y, ξ)) :
    let c : ℝ := 2 * Real.pi
    let M := fun u : WeylPhaseAmbient × Space ↦ c ^ 2 • b (p, graphJoinChartPhase u.1, u.2)
    compactWeylTestWithDirection M χ ρ (fun x ↦ (graphJoinLogChartProbe Q x : ℂ))
      ph H N (c⁻¹ • ξ) y =
      ρ (c⁻¹ • ξ) * (χ y * (highGraphChartTest b Q
        ((p, N / H, 1), graphJoinChartPhase ph, y, ξ) : ℂ)) := by
  intro c M
  have hc : 0 < c := Real.two_pi_pos
  have hs :
      inner ℝ (c⁻¹ • ξ) (M (ph, y) (c⁻¹ • ξ)) =
        inner ℝ (b (p, graphJoinChartPhase ph, y) ξ) ξ := by
    change inner ℝ (c⁻¹ • ξ) (c ^ 2 • (b (p, graphJoinChartPhase ph, y)) (c⁻¹ • ξ)) = _
    rw [real_inner_comm, map_smul, smul_smul,
      real_inner_smul_left, real_inner_smul_right]
    field_simp [hc.ne']
  have hdir : ‖c⁻¹ • ξ‖⁻¹ • (c⁻¹ • ξ) = ‖ξ‖⁻¹ • ξ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), mul_inv_rev, inv_inv,
      smul_smul, mul_assoc, mul_inv_cancel₀ hc.ne', mul_one]
  rw [graph_join_chart_log_radius_eq b Q p (graphJoinChartPhase ph, y, ξ) hH hN hL]
  simp only [compactWeylTestWithDirection, compactWeylTest, graphJoinLogChartProbe,
    highGraphChartLength, hs, hdir]

/-- The two physical transport derivatives of a graph probe use precisely
the reciprocal logarithmic radius and inhomogeneous inverse square of the
normalized chart. -/
theorem graph_join_chart_transport_physical_normalization
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {b : P × (TorusPhase × Space) → Space →L[ℝ] Space}
    {B : P × (TorusPhase × Space) → Space} {Q : ResolvedRayPhase Space → ℝ}
    (hb : ContDiff ℝ 1 b) (hB : ContDiff ℝ 1 B) (hQ : ContDiff ℝ 1 Q)
    (Ω : ℝ × ℝ) (δ rate : ℝ) (p pd : P) (ph : TorusPhase) (y : Space)
    {ξ : Space} (hξ : ξ ≠ 0) {H N : ℝ} (hH : 0 < H) (hN : 0 < N)
    (hp : 0 ≤ inner ℝ (b (p, ph, y) ξ) ξ) :
    let R := ‖ξ‖
    let u := R⁻¹ • ξ
    highGraphChartTransport b B Q Ω δ (((p, N / H, 1), pd, rate), ph, y, ξ) =
      highGraphChartTransport b B Q Ω δ (((p, (H / N * R)⁻¹, R⁻¹ ^ 2), pd, rate), ph, y, u) := by
  intro R u
  have hR : 0 < R := norm_pos_iff.mpr hξ
  have hu : u ≠ 0 := smul_ne_zero (inv_ne_zero hR.ne') hξ
  have hτ : 0 < (H / N * R)⁻¹ := inv_pos.mpr (mul_pos (div_pos hH hN) hR)
  have hpu : 0 ≤ inner ℝ (b (p, ph, y) u) u := by
    change 0 ≤ inner ℝ (b (p, ph, y) (R⁻¹ • ξ)) (R⁻¹ • ξ)
    rw [map_smul, real_inner_smul_left, real_inner_smul_right]
    exact mul_nonneg (inv_nonneg.mpr hR.le) (mul_nonneg (inv_nonneg.mpr hR.le) hp)
  have he : 0 < R⁻¹ ^ 2 + inner ℝ (b (p, ph, y) u) u :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos (inv_pos.mpr hR)) hpu
  have h := high_graph_chart_transport_dilation (Ω := Ω) (δ := δ) (rate := rate) (pd := pd)
    hb hB hQ hR hτ.le (z := (ph, y, u)) hu he
  have hs : R * (H / N * R)⁻¹ = N / H := by field_simp [hR.ne', hN.ne', hH.ne']
  have hk : R ^ 2 * (R⁻¹ ^ 2) = 1 := by rw [← mul_pow, mul_inv_cancel₀ hR.ne', one_pow]
  have hd : torusRayFiberScale R (ph, y, u) = (ph, y, ξ) := by
    change (ph, y, R • (R⁻¹ • ξ)) = (ph, y, ξ)
    rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  rwa [hs, hk, hd] at h

/-- The slow derivative of the evaluated logarithmic probe follows the
actual rebased phase. The scale-rate term is the same one that tends to
zero in the diagonal current. -/
theorem eventually_graph_join_chart_physical_slow
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {b : P × (TorusPhase × Space) → Space →L[ℝ] Space}
    (B : P × (TorusPhase × Space) → Space) {Q : ResolvedRayPhase Space → ℝ}
    (hb : ContDiff ℝ ∞ b) (hQ : ContDiff ℝ ∞ Q)
    (rate : ℝ × ℝ) (L₁ L₂ : ℝ) (s : ℕ → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) {k : ℕ → ℝ} (hk : ∀ n, 0 < k n)
    (hk₀ : Tendsto k atTop (𝓝 0)) (p pd : ℕ → ℝ → P)
    (hp : ∀ n t, HasDerivAt (p n) (pd n t) t) :
    let Ω := (2 * Real.pi * rate.1 / L₁, 2 * Real.pi * rate.2 / L₂)
    let phase := fun n ↦ graphJoinChartPhase ∘ graphJoinLargeRebasedPhase rate L₁ L₂ (s n)
    let H := fun n ↦ carrierScale (k n) δ
    let N := fun n t ↦ max 1 (Real.log (1 / H n t))
    ∀ᶠ n in atTop, ∀ t ≥ 0, ∀ y ξ,
      ξ ≠ 0 → 0 < 1 + inner ℝ (b (p n t, phase n t, y) ξ) ξ →
      let w := ((p n t, N n t / H n t, 1), phase n t, y, ξ)
      deriv (fun a ↦ highGraphChartTest b Q ((p n a, N n a / H n a, 1), phase n a, y, ξ)) t +
        fderiv ℝ (highGraphChartTest b Q) w
          (0, highGraphHamilton (graphHamiltonianM (fun z ↦ B (p n t, z))) w.2) =
        (highGraphChartTransport b B Q Ω δ ((w.1, pd n t, δ / N n t), w.2)).2 := by
  intro Ω phase H N
  filter_upwards [(graph_join_signed_diagonal_log_rate hδ hk hk₀).1] with n hn
  intro t ht y ξ hξ he w
  have hH : 0 < H n t := scale_pos (hk n) δ t
  have hN : 0 < N n t := zero_lt_one.trans_le (le_max_left _ _)
  have h := high_signed_slow_add_graph_drift (B := B) (Ω := Ω) (R := 1)
    hH hN zero_lt_one (hasDerivAt_carrierScale (k n) δ t) (hn t ht).1
    (hp n t) (hasDerivAt_graph_join_chart_phase rate L₁ L₂ (s n) t)
    hb hQ hξ he
  simpa only [div_one] using h

/-- A logarithmically separated physical probe lies above the original
ordinary-bracket cutoff once the logarithmic threshold exceeds the upper
comparison constant of the two magnitudes. -/
theorem graph_join_log_probe_ordinary_cutoff {H N L C : ℝ} {ξ : Space}
    (hH : 0 < H) (hN : 0 < N) (hL : 0 ≤ L) (hC : 0 < C)
    (hcmp : L ≤ C * scalarBracketFrequency ξ) (hNC : 2 * C ≤ 10 * N)
    (h : (10 : ℝ) / 11 < (twoScaleCoordinates (H * L) N).2) :
    graphJoinSignedCutoff H ξ = 1 := by
  have he : (1 : ℝ) + 10 = 11 := by norm_num
  rw [← he] at h
  have hcut := (graph_join_chart_log_support_iff hH hN hL (by norm_num : (0 : ℝ) ≤ 10)).mp h
  have hhi : 2 * C < H * (C * scalarBracketFrequency ξ) :=
    (hNC.trans_lt hcut).trans_le (mul_le_mul_of_nonneg_left hcmp hH.le)
  have ho : 2 < H * scalarBracketFrequency ξ := by
    apply lt_of_mul_lt_mul_left _ hC.le
    simpa only [mul_left_comm H C, mul_comm (2 : ℝ) C] using hhi
  exact Real.smoothTransition.one_of_one_le (by linarith only [ho])

/-- On the measured logarithmic band the inhomogeneous material rate
agrees with the signed torus rate up to an inverse square. Multiplication
by a diagonal test preserves this bound and cancels the common damping. -/
theorem graph_join_log_chart_lower_probe_error
    {k m : TorusRayPhase Space → ℝ} (Ω : ℝ × ℝ) {z : TorusRayPhase Space}
    (hk : DifferentiableAt ℝ k z) (hp : 0 < k z)
    {H N : ℝ} (hH : 0 < H) (hN : 0 < N)
    (h : (10 : ℝ) / 11 < (twoScaleCoordinates (H * Real.sqrt (1 + k z ^ 2)) N).2)
    (c Q : ℝ) :
    let r := fderiv ℝ (fun w ↦ Real.log (Real.sqrt (1 + k w ^ 2))) z
      ((torusAngularVelocity Ω z.1, 0, 0) + highGraphHamilton m z)
    |(r - 2 * c) * Q - (-torusRayError k m Ω z - 2 * c) * Q| ≤
      |Q| * |torusRayError k m Ω z| * (H / (10 * N)) ^ 2 := by
  intro r
  have he : (1 : ℝ) + 10 = 11 := by norm_num
  rw [← he] at h
  let L := Real.sqrt (1 + k z ^ 2)
  have hL : 0 < L := Real.sqrt_pos.mpr (by positivity)
  have hcut := (graph_join_chart_log_support_iff hH hN hL.le (by norm_num : (0 : ℝ) ≤ 10)).mp h
  have hrec : L⁻¹ ≤ H / (10 * N) := by
    rw [inv_eq_one_div, div_le_div_iff₀ hL (mul_pos (by norm_num) hN), one_mul]
    exact hcut.le
  have hsq : L ^ 2 = 1 + k z ^ 2 := Real.sq_sqrt (by positivity)
  have heq : (r - 2 * c) * Q - (-torusRayError k m Ω z - 2 * c) * Q =
      (r + torusRayError k m Ω z) * Q := by ring
  rw [heq, abs_mul, high_graph_inhomogeneous_log_rate_error Ω hk hp, ← hsq, div_eq_mul_inv,
    ← inv_pow, mul_right_comm, mul_comm |torusRayError k m Ω z|]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hL.le) hrec 2)
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))

private theorem graph_join_evaluated_pairing_eq_of_forward_support
    (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (χ ρ : Space → ℝ)
    (Q : WeylTestAmbient → ℝ) (p : ℝ → WeylPhaseAmbient)
    {H N H' N' : ℝ → ℝ} (he : ∀ t ≥ 0, H t = H' t ∧ N t = N' t)
    {u : FT → ℂ} (hu : ∀ t < 0, ∀ ξ, u (t, ξ) = 0) :
    evaluatedWeylPairing (volume : Measure ℝ) B χ ρ Q p H N u =
      evaluatedWeylPairing (volume : Measure ℝ) B χ ρ Q p H' N' u := by
  unfold evaluatedWeylPairing
  congr 1
  apply integral_congr_ae
  refine .of_forall fun x ↦ ?_
  by_cases hx : 0 ≤ x.1
  · obtain ⟨hH, hN⟩ := he x.1 hx
    unfold timeWeylShiftIntegral weylShiftIntegral
    simp only [hH, hN]
  · have hz : u x = 0 := hu x.1 (lt_of_not_ge hx) x.2
    simp only [hz, map_zero, mul_zero]

/-- The compact matrix of an extracted forward sequence is supported on
the two scale faces and on unit directions. Freezing the time scale for
negative times leaves every pairing unchanged. -/
theorem graph_join_signed_extraction_faces
    {r : ℝ} (hr : 0 < r) (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space)
    (p : ℕ → ℝ → WeylPhaseAmbient) {k : ℕ → ℝ} (hk : ∀ n, 0 < k n)
    (hk₀ : Tendsto k atTop (𝓝 0)) {δ : ℝ} (hδ : 0 ≤ δ)
    {X Y : ℕ → FT → ℂ}
    (hX₀ : ∀ n t, t < 0 → ∀ ξ, X n (t, ξ) = 0)
    (hY₀ : ∀ n t, t < 0 → ∀ ξ, Y n (t, ξ) = 0)
    (hl : GraphJoinMetricSignedLimit r hr B p (fun n ↦ carrierScale (k n) δ) X Y) :
    let χ := graphSourceCutoff hr (lt_add_one r)
    let ρ := fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x
    let S := weylPolynomialTestSet (r + 1) (closedBall (0 : Space) 1)
    let H := fun n ↦ carrierScale (k n) δ
    let N := fun n t ↦ max 1 (Real.log (1 / H n t))
    ∃ (σ : ℕ → ℕ) (μ : Fin 4 → Measure S) (E : ℝ) (mPlus mMinus : Measure S),
      StrictMono σ ∧ 0 < E ∧ (∀ i, IsFiniteMeasure (μ i)) ∧
      (∀ i, (μ i).Regular) ∧ IsFiniteMeasure mPlus ∧ IsFiniteMeasure mMinus ∧
      (∀ A, MeasurableSet A → (weylMatrixMeasure μ A).PosSemidef) ∧
      (Matrix.trace (weylMatrixMeasure μ univ)).re = E ∧
      mPlus = (1 / 4 : ℝ≥0) • μ 3 ∧
      mPlus + mMinus = (1 / 2 : ℝ≥0) • (μ 0 + μ 1) ∧
      mPlus.real univ + mMinus.real univ = E / 2 ∧
      (∀ i, ∀ᵐ x ∂μ i, ‖x.val.2.2.1‖ = 1 ∧
        (x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1)) ∧
      (∀ᵐ x ∂mPlus, ‖x.val.2.2.1‖ = 1 ∧ (x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1)) ∧
      (∀ᵐ x ∂mMinus, ‖x.val.2.2.1‖ = 1 ∧ (x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1)) ∧
      ∀ i {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
        Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) B χ ρ q
          (p (σ n)) (H (σ n)) (N (σ n)) (weylLpPolarization (X (σ n)) (Y (σ n)) i))
          atTop (𝓝 (∫ x : S, q x ∂μ i)) := by
  intro χ ρ S H N
  obtain ⟨σ, μ, E, mPlus, mMinus, hσ, hE, hf, hreg, hμ, htrace, _, hp, hpfin, hmfin,
    hplus, hsum, hmass, _⟩ := hl
  let : ∀ i, IsFiniteMeasure (μ i) := hf
  let H' n t := H n (max t 0)
  let N' n t := N n (max t 0)
  have ht : Tendsto k atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hk₀, .of_forall hk⟩
  have hlog : Tendsto (fun n ↦ Real.log (1 / k n)) atTop atTop := by
    have hj := Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp ht)
    change Tendsto (fun n ↦ Real.log ((k n)⁻¹)) atTop atTop at hj
    simpa only [one_div] using hj
  have hformula (n : ℕ) (t : ℝ) :
      Real.log (1 / H n t) = Real.log (1 / k n) + δ * t := by
    simp only [H, carrierScale, one_div, Real.log_inv,
      Real.log_mul (hk n).ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hNtop (R : ℝ) : ∀ᶠ n in atTop, ∀ t, R ≤ N' (σ n) t := by
    filter_upwards [hσ.tendsto_atTop.eventually (hlog.eventually_ge_atTop R)] with n hn t
    change R ≤ max 1 (Real.log (1 / H (σ n) (max t 0)))
    rw [hformula]
    exact hn.trans ((le_add_of_nonneg_right (mul_nonneg hδ (le_max_right _ _))).trans (le_max_right _ _))
  have hρ₀ : ρ 0 = 0 := by
    obtain ⟨_, _, _, _, h₁⟩ := graph_source_cutoff_spec (zero_lt_one : (0 : ℝ) < 1) one_lt_two
    change 1 - graphSourceCutoff zero_lt_one one_lt_two 0 = 0
    rw [h₁ _ (mem_closedBall_self zero_le_one), sub_self]
  have hface (i : Fin 4) : ∀ᵐ x ∂μ i, ‖x.val.2.2.1‖ = 1 ∧
      (x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1) := by
    have hdir := ae_norm_direction_eq_one_of_evaluatedWeyl_limit (μ i) hρ₀
      (fun {q} hq ↦ hp i hq)
    have hscale := ae_two_scale_faces_of_evaluatedWeylPairing_limits (τ := (volume : Measure ℝ)) (B := B) (χ := χ) (ρ := ρ) (μ i)
      (p := fun n ↦ p (σ n)) (H := fun n ↦ H' (σ n)) (N := fun n ↦ N' (σ n))
      (u := fun n ↦ weylLpPolarization (X (σ n)) (Y (σ n)) i)
      (fun n t ↦ (scale_pos (hk (σ n)) δ (max t 0)).le) hNtop (fun {q} hq ↦ ?_)
    · exact hdir.and hscale
    · refine (hp i hq).congr fun n ↦ ?_
      apply graph_join_evaluated_pairing_eq_of_forward_support
      · intro t ht
        simp only [H', N', H, N, max_eq_left ht, and_self]
      · intro t ht x
        fin_cases i <;> simp [weylLpPolarization, Pi.add_apply, Pi.smul_apply,
          hX₀ _ _ ht, hY₀ _ _ ht]
  have hPlus : ∀ᵐ x ∂mPlus, ‖x.val.2.2.1‖ = 1 ∧
      (x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1) :=
    hplus.symm ▸ Measure.ae_smul_measure (hface 3) (1 / 4 : ℝ≥0)
  have hBoth : ∀ᵐ x ∂(mPlus + mMinus), ‖x.val.2.2.1‖ = 1 ∧
      (x.val.2.2.2.2 = 0 ∨ x.val.2.2.2.1 = 1) := hsum.symm ▸ Measure.ae_smul_measure
    (ae_add_measure_iff.mpr ⟨hface 0, hface 1⟩) (1 / 2 : ℝ≥0)
  exact ⟨σ, μ, E, mPlus, mMinus, hσ, hE, hf, hreg, hpfin, hmfin, hμ, htrace,
    hplus, hsum, hmass, hface, hPlus, (ae_add_measure_iff.mp hBoth).2, hp⟩

/-- The metric signed state has no negative-time contribution. Both fields
use the original normalized physical test and the evaluated transport. -/
theorem graph_join_metric_signed_pair_zero_before_rebase
    (g : ℝ → Fin 3 → Fin 3 → Space → ℝ) (F : AdjointProfiles 3 (2 * Real.pi))
    {δ k K r : ℝ} (hk : 0 < k) (hF : F.EnergyBounds δ 0 1 K)
    {v : CT → ℂ} (hv : IsAdjointTest (graphJoinTestBall r) v) (t : ℝ) (ht : t < 0) (ξ : Space) :
    let Z := graphJoinMetricSignedPair g F δ k v
    Z.1 (t, ξ) = 0 ∧ Z.2 (t, ξ) = 0 := by
  intro Z
  let u := scalarTransport (F.B δ 0 1 k 0) v
  have hu₀ := isTest_transport (hF.smooth_drift k hk 0) ⟨hv.1, hv.2.1⟩
  have hu : IsAdjointTest (graphJoinTestBall r) u :=
    ⟨hu₀.1, hu₀.2, fun x hx ↦ hv.2.2 x (tsupport_scalarTransport_subset _ _ hx)⟩
  constructor
  · unfold Z graphJoinMetricSignedPair weylFourierOp
    have hz : ∀ z : Space, scalarSpatialFourier v (t, ξ - z) = 0 :=
      fun z ↦ graph_join_signed_fourier_zero hv ht.le
    simp only [hz, smul_zero, mul_zero, integral_zero]
  · unfold Z graphJoinMetricSignedPair graphJoinSignedBracketPair
    exact smul_eq_zero_of_right _ (graph_join_signed_fourier_zero hu ht.le)

/-- Every signed transport probe is a compact ray derivative plus its
diagonal lower term. The same formula includes logarithmic radius one,
where the reciprocal chart coordinate is exactly zero. -/
theorem graph_join_chart_transport_probe_eq_compact_ray
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (b : P × (TorusPhase × Space) → Space →L[ℝ] Space)
    (B : P × (TorusPhase × Space) → Space) (Q : ResolvedRayPhase Space → ℝ)
    (Ω : ℝ × ℝ) (δ c rate : ℝ) (p : P)
    (hb : ContDiff ℝ ∞ b) (hB : ContDiff ℝ ∞ B) (hQ : ContDiff ℝ ∞ Q)
    (ph : TorusPhase) (y ξ : Space) {l : ℝ} (hl : l ∈ Ioc (0 : ℝ) 1)
    (hξ : ‖ξ‖ = 1) (hpos : 0 < inner ℝ (b (p, ph, y) ξ) ξ) (other : Bool) :
    let k := graphHamiltonianK (fun w ↦ b (p, w))
    let m := graphHamiltonianM (fun w ↦ B (p, w))
    let z : TorusRayPhase Space := (ph, y, ξ)
    let τ := k z * (1 - l) / l
    let w := (((p, τ, 0), 0, 0), z)
    let e : ℝ := if other then 1 else -1
    highSeparatedTransportTest b B Q Ω δ c (fun _ ↦ rate) other w =
      -e * fderiv ℝ Q (ph, y, l, ξ) (highCompactRayVelocity k m Ω δ (ph, y, l, ξ) e) +
        (rate - 2 * c) * Q (ph, y, l, ξ) := by
  intro k m z τ w e
  have hk : 0 < k z := graph_hamiltonianK_pos hpos
  have hτ : 0 ≤ τ := div_nonneg (mul_nonneg hk.le (sub_nonneg.mpr hl.2)) hl.1.le
  have hrad : k z / (τ + k z) = l := by
    dsimp only [τ]
    field_simp [hl.1.ne', (add_pos_of_nonneg_of_pos hτ hk).ne', hk.ne']
    ring
  have hphase : ((resolvedRayBlowDown ((ph, y, 1, ξ) : ResolvedRayPhase Space))) = z := by
    simp only [resolvedRayBlowDown, one_smul, z]
  have hC := high_graph_chart_transport_eq_compact_ray Ω δ e p hb hB hQ
    (q := (ph, y, 1, ξ)) zero_lt_one hξ hpos hτ
  simp only [hphase] at hC
  change (highGraphChartTransport b B Q Ω δ w).1 -
    e * (highGraphChartTransport b B Q Ω δ w).2 =
      fderiv ℝ Q (ph, y, k z / (τ + k z), ξ)
        (highCompactRayVelocity k m Ω δ (ph, y, k z / (τ + k z), ξ) e) at hC
  rw [hrad] at hC
  have htest : highGraphChartTest b Q (w.1.1, w.2) = Q (ph, y, l, ξ) := by
    unfold highGraphChartTest
    have he : highGraphChartLength b p 0 z = k z := by
      simp only [highGraphChartLength, k, graphHamiltonianK, zero_add]
    change Q (ph, y, highGraphChartLength b p 0 z / (τ + highGraphChartLength b p 0 z),
      ‖ξ‖⁻¹ • ξ) = _
    rw [he]
    rw [hrad, hξ, inv_one, one_smul]
  change (highGraphChartTransport b B Q Ω δ w).2 -
    e * (highGraphChartTransport b B Q Ω δ w).1 +
      (rate - 2 * c) * highGraphChartTest b Q (w.1.1, w.2) = _
  rw [← hC, htest]
  cases other <;> simp [e]
  exact add_comm _ _

/-- The gap test uses the actual angular metric root in its denominator.
The smooth, compact probe is synthesized in the same measure as the
metric generator. -/
@[expose] def graphJoinLogGapAmplitude (Q : Space → Space → ℂ)
    (lam : Space × Space → ℝ) : Space → Space → ℂ :=
  highSignedShiftAmplitude 0 (fun y ξ ↦ Q y ξ / (2 * (lam (y, ξ) : ℂ)))

/-- In the two ordered mixed rows the rapid potential has half of its
second-order strength after passing to the signed fields. -/
@[expose] def graphJoinLogPotentialGenerator (H V : ℝ) (lam : Space × Space → ℝ)
    (p : Space → ℝ) : Space → Space → ℂ :=
  fun z ξ ↦ highSignedGeneratorAmplitude (fun m ↦ Real.smoothTransition (m - 1))
      H (V / 2) lam p z ξ -
    highSignedGeneratorAmplitude (fun m ↦ Real.smoothTransition (m - 1)) H 0 lam p z ξ

/-- The exact mixed principal symbols for a probe separated in the compact
logarithmic chart. The cutoff in the physical rapid potential is already one
throughout this chart. -/
theorem graph_join_log_mixed_symbols
    {K : Set Space} (hK : IsCompact K) {lam : Space × Space → ℝ}
    {p : Space → ℝ} (hext : ∀ y ∉ K, ∀ ξ, lam (y, ξ) = p ξ)
    (hl : ContDiff ℝ ∞ lam) (hl₀ : ∀ w, 0 < lam w)
    {H N V : ℝ} (hH : 0 < H) (hN : 1 ≤ N)
    {Q : Space → Space → ℂ} (hQ : ∀ ξ, ContDiff ℝ 8 (fun y ↦ Q y ξ))
    (hQc : ∀ ξ, HasCompactSupport (fun y ↦ Q y ξ))
    (hsep : ∀ y ξ, Q y ξ ≠ 0 → (10 : ℝ) / 11 <
      (twoScaleCoordinates (H * lam (y, ξ)) N).2) :
    let q := graphJoinLogGapAmplitude Q lam
    let f := highSignedGeneratorAmplitude (fun m ↦ Real.smoothTransition (m - 1)) H 0 lam p
    let P := graphJoinLogPotentialGenerator H V lam p
    ∀ y ξ,
      weylPairShiftSymbol highSignedShiftMeasure highSignedShiftMeasure
        (fun z x ↦ 2 * (q z.1 x * f z.2 x)) y ξ = Q y ξ ∧
      weylPairShiftSymbol highSignedShiftMeasure highSignedShiftMeasure
        (fun z x ↦ q z.1 x * P z.2 x) y ξ =
        weylShiftSymbol radianShiftMeasure
          (highCrossPotentialAmplitude (fun a x ↦ H * lam (a, x)) (fun a x ↦ Q a x / 2) V) y ξ := by
  intro q f P
  have hχ : ContDiff ℝ ∞ (fun m ↦ Real.smoothTransition (m - 1)) :=
    Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hlo (a x : Space) : (lam (a, x) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hl₀ _).ne'
  have hsl (x : Space) : ContDiff ℝ 8 (fun a ↦ lam (a, x)) :=
    (hl.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
  have hq (a x : Space) : weylShiftSymbol highSignedShiftMeasure q a x =
      Q a x / (2 * (lam (a, x) : ℂ)) := by
    unfold q graphJoinLogGapAmplitude
    have hd₀ : ContDiff ℝ 8 (fun b ↦ ((2 * lam (b, x))⁻¹ : ℝ)) :=
      (contDiff_const.mul (hsl x)).inv (fun b ↦ mul_ne_zero (by norm_num) (hl₀ (b, x)).ne')
    have hd : ContDiff ℝ 8 (fun b ↦ Q b x / (2 * (lam (b, x) : ℂ))) := by
      simpa only [Function.comp_apply, Complex.ofRealCLM_apply, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat,
        ← div_eq_mul_inv] using (hQ x).mul (Complex.ofRealCLM.contDiff.comp hd₀)
    have hs : HasCompactSupport (fun b ↦ Q b x / (2 * (lam (b, x) : ℂ))) := by
      simp only [div_eq_mul_inv]
      exact (hQc x).mul_right
    simpa only [Pi.zero_apply, zero_add] using
      (weylShiftSymbol_highSignedShiftAmplitude (a := fun b x ↦ Q b x / (2 * (lam (b, x) : ℂ)))
        0 a x hd hs).2
  have hf (a x : Space) : weylShiftSymbol highSignedShiftMeasure f a x = (lam (a, x) : ℂ) := by
    rw [show f = _ from rfl,
      weylShiftSymbol_highSignedGeneratorAmplitude hK hext hl hχ (fun w ↦ (hl₀ w).ne')]
    simp [cutoffHighSignedProfile]
  have hp (a x : Space) (ha : 10 * N ≤ H * lam (a, x)) :
      weylShiftSymbol highSignedShiftMeasure P a x =
        (lam (a, x) : ℂ) * ((V / (2 * (H * lam (a, x)) ^ 2) : ℝ) : ℂ) := by
    have hχa : Real.smoothTransition (H * lam (a, x) - 1) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith only [ha, hN])
    unfold P graphJoinLogPotentialGenerator weylShiftSymbol
    simp only [mul_sub]
    have hgen (U : ℝ) :=
      (weylShiftSymbol_highSignedShiftAmplitude (a := highSignedCompactGenerator
        (fun m ↦ Real.smoothTransition (m - 1)) H U lam p)
        (highSignedExterior (fun m ↦ Real.smoothTransition (m - 1)) H U p) a x
        (((highSignedCompactGenerator_smooth (H := H) (V := U) hK hext hl hχ
          (fun w ↦ (hl₀ w).ne')).2.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp))
        (hK.of_isClosed_subset (isClosed_tsupport _)
          (highSignedCompactGenerator_support (χ := fun m ↦ Real.smoothTransition (m - 1))
            (H := H) (V := U) hK.isClosed hext x))).1
    have hi (U : ℝ) : Integrable (fun z ↦ radianPhase a z *
        highSignedGeneratorAmplitude (fun m ↦ Real.smoothTransition (m - 1)) H U lam p z x)
        highSignedShiftMeasure := by
      apply (hgen U).norm.mono'
      · have hm : Measurable (radianPhase a) := by unfold radianPhase; fun_prop
        exact hm.aestronglyMeasurable.mul (hgen U).aestronglyMeasurable
      · exact .of_forall fun z ↦ by
          rw [norm_mul, norm_radianPhase, one_mul, highSignedGeneratorAmplitude]
    rw [integral_sub (hi (V / 2)) (hi 0)]
    change weylShiftSymbol highSignedShiftMeasure
      (highSignedGeneratorAmplitude (fun m ↦ Real.smoothTransition (m - 1)) H (V / 2) lam p) a x -
      weylShiftSymbol highSignedShiftMeasure f a x = _
    rw [weylShiftSymbol_highSignedGeneratorAmplitude hK hext hl hχ (fun w ↦ (hl₀ w).ne'), hf]
    simp only [cutoffHighSignedProfile, hχa, one_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    congr 1
    field_simp [hH.ne', (hl₀ (a, x)).ne']
    ring
  intro y ξ
  constructor
  · have he : weylPairShiftSymbol highSignedShiftMeasure highSignedShiftMeasure
        (fun z x ↦ 2 * (q z.1 x * f z.2 x)) y ξ =
        2 * weylPairShiftSymbol highSignedShiftMeasure highSignedShiftMeasure
          (fun z x ↦ q z.1 x * f z.2 x) y ξ := by
      simp only [weylPairShiftSymbol, mul_left_comm (radianPhase y _), integral_const_mul]
    rw [he, low_weyl_pair_zero_order_symbol, hq, hf]
    field_simp [hlo y ξ]
  · refine high_physical_log_potential_symbol (k := fun a x ↦ H * lam (a, x)) (N := N) ?_
      (fun a x _ ↦ (hl₀ (a, x)).ne') hq hp (fun x ↦ ?_)
      (fun a x ↦ (mul_pos hH (hl₀ (a, x))).ne') hQ hQc y ξ
    · intro a x ha
      have hcut := hsep a x ha
      have he : (1 : ℝ) + 10 = 11 := by norm_num
      rw [← he] at hcut
      exact ((graph_join_chart_log_support_iff hH hN₀ (hl₀ (a, x)).le
        (by norm_num : (0 : ℝ) ≤ 10)).mp hcut).le
    · exact contDiff_const.mul ((hl.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp))

/-- The angular metric amplitude used by the extracted sequence is
the free generator in the logarithmic gap identity. -/
theorem graph_join_metric_log_free_generator
    (b : Fin 3 → Fin 3 → Space → ℝ) (H : ℝ) :
    let c := fun ξ : Space ↦ (2 * Real.pi : ℝ)⁻¹ • ξ
    let lam := fun z : Space × Space ↦ graphMetricRoot b z.1 (c z.2)
    let p := fun ξ ↦ graphMetricExteriorRoot (c ξ)
    highSignedGeneratorAmplitude (fun m ↦ Real.smoothTransition (m - 1)) H 0 lam p =
      graphJoinMetricSignedAmplitude b false := by
  intro c lam p
  funext z ξ
  change highSignedShiftAmplitude
    (highSignedExterior (fun m ↦ Real.smoothTransition (m - 1)) H 0 p)
    (highSignedCompactGenerator (fun m ↦ Real.smoothTransition (m - 1)) H 0 lam p) z ξ =
    highSignedShiftAmplitude (fun x ↦ (p x : ℂ))
      (fun y x ↦ (lam (y, x) : ℂ) - (p x : ℂ)) z ξ
  apply congrArg₂ (fun exterior perturbation ↦ highSignedShiftAmplitude exterior perturbation z ξ)
  · funext x
    simp only [highSignedExterior, cutoffHighSignedProfile, zero_div, mul_zero, add_zero]
  · funext y x
    simp only [highSignedCompactGenerator, highSignedExterior, cutoffHighSignedProfile,
      zero_div, mul_zero, add_zero]

/-- Uniform ellipticity bounds the angular metric root below by the
ordinary angular bracket. -/
theorem graph_join_angular_root_ge_bracket
    (b : Fin 3 → Fin 3 → Space → ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hell : ∀ y (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, b i j y * (ξ i * ξ j))
    (y ξ : Space) :
    Real.sqrt (min 1 κ) * japaneseBracket ξ ≤
      graphMetricRoot b y ((2 * Real.pi : ℝ)⁻¹ • ξ) := by
  let c : ℝ := (2 * Real.pi)⁻¹
  unfold japaneseBracket graphMetricRoot graphMetricQuadratic
  rw [← Real.sqrt_mul (le_min zero_le_one hκ)]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_add, mul_one]
  refine add_le_add (min_le_left _ _) ((mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans ?_)
  have hc : 0 < (2 * Real.pi : ℝ) := Real.two_pi_pos
  have he : κ * ‖ξ‖ ^ 2 = (2 * Real.pi) ^ 2 * (κ * ‖c • ξ‖ ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
    field_simp [hc.ne']
  exact he.trans_le (mul_le_mul_of_nonneg_left (hell y (c • ξ)) (sq_nonneg _))

private theorem norm_graph_join_log_spatial_jet_le
    {f : Space → Space → ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (n : ℕ) (y ξ : Space) {M : ℝ}
    (h : ‖iteratedFDeriv ℝ n (fun x : Space × Space ↦ f x.1 (japaneseBracket ξ • x.2))
      (y, (japaneseBracket ξ)⁻¹ • ξ)‖ ≤ M) :
    ‖iteratedFDeriv ℝ n (fun x ↦ f x ξ) y‖ ≤ M := by
  let J := japaneseBracket ξ
  let F : Space × Space → ℝ := fun x ↦ f x.1 (J • x.2)
  let A := ContinuousLinearMap.inl ℝ Space Space
  have hJ : 0 < J := japaneseBracket_pos ξ
  have hF : ContDiff ℝ ∞ F :=
    hf.comp (contDiff_fst.prodMk ((contDiff_const (c := J)).fun_smul contDiff_snd))
  have hA : ‖A‖ ≤ 1 := ContinuousLinearMap.norm_inl_le_one ℝ Space Space
  have hcomp : (fun x ↦ F ((0, J⁻¹ • ξ) + A x)) = fun x ↦ f x ξ := by
    funext x
    simp only [F, A, ContinuousLinearMap.inl_apply, Prod.mk_add_mk, zero_add, add_zero,
      smul_inv_smul₀ hJ.ne']
  have hs := norm_iteratedFDeriv_affine_le hF A hA (0, J⁻¹ • ξ) y n
  rw [hcomp] at hs
  exact hs.trans (by
    simpa only [A, ContinuousLinearMap.inl_apply, Prod.mk_add_mk, zero_add, add_zero] using h)

/-- The realized spatial metric bounds control the relative jets of its
angular root uniformly, as needed for the separated potential envelope. -/
theorem exists_graph_join_metric_log_relative_jets
    {I : Type*} (b : I → Fin 3 → Fin 3 → Space → ℝ) {B κ : ℝ}
    (hB : 0 < B) (hκ : 0 < κ) (hb : ∀ a i j, ContDiff ℝ ∞ (b a i j))
    (hj : ∀ a i j n, n ≤ 30 → ∀ y, ‖iteratedFDeriv ℝ n (b a i j) y‖ ≤ B)
    (hell : ∀ a y (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, b a i j y * (ξ i * ξ j)) :
    let lam := fun a y (ξ : Space) ↦ graphMetricRoot (b a) y ((2 * Real.pi : ℝ)⁻¹ • ξ)
    ∃ D ≥ (1 : ℝ), ∀ a n, n ≤ 8 → ∀ y ξ,
      ‖iteratedFDeriv ℝ n (fun x ↦ lam a x ξ) y‖ ≤ D * lam a y ξ := by
  intro lam
  obtain ⟨hs, hp, C, hC, _, _, hjet, _⟩ :=
    exists_graph_join_metric_angular_normalized_jets b hB hκ hb hj hell
  let l := Real.sqrt (min 1 κ)
  have hl : 0 < l := Real.sqrt_pos.mpr (lt_min zero_lt_one hκ)
  have hlow (a : I) (y ξ : Space) : l * japaneseBracket ξ ≤ lam a y ξ :=
    graph_join_angular_root_ge_bracket (b a) hκ.le (hell a) y ξ
  refine ⟨max 1 (C / l), le_max_left _ _, ?_⟩
  intro a n hn y ξ
  have h := norm_graph_join_log_spatial_jet_le (f := lam a) (hs a) n y ξ
    (hjet a n (hn.trans (by decide)) y ξ)
  exact h.trans (calc
    _ = (C / l) * (l * japaneseBracket ξ) := by field_simp [hl.ne']
    _ ≤ (C / l) * lam a y ξ := mul_le_mul_of_nonneg_left (hlow a y ξ) (div_nonneg hC hl.le)
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (hp a y ξ).le)

/-- The separated rapid principal term has zero limit in any bounded pair
of fields. The separation condition is imposed directly on the logarithmic
coordinate of the extraction, so it applies to tests near the corner. -/
theorem tendsto_graph_join_chart_mixed_principal_potential
    {K : Set Space} (hK : IsCompact K) {δ : ℝ} (hδ : 0 ≤ δ)
    {k : ℕ → ℝ} (hk : ∀ n, 0 < k n) (hk₀ : Tendsto k atTop (𝓝 0))
    {lam : ℕ → ℝ → Space → Space → ℝ} {Q : ℕ → ℝ → Space → Space → ℂ}
    {V : ℕ → ℝ → ℝ} {B D M : ℝ} (hB : 0 ≤ B) (hD : 1 ≤ D) (hM : 0 ≤ M)
    (hV : ∀ n t, |V n t| ≤ M)
    (hl : ∀ n t ξ, ContDiff ℝ ∞ (fun y ↦ lam n t y ξ))
    (hl₀ : ∀ n t y ξ, 0 < lam n t y ξ)
    (hQ : ∀ n t ξ, ContDiff ℝ ∞ (fun y ↦ Q n t y ξ))
    (hs : ∀ n t ξ, tsupport (fun y ↦ Q n t y ξ) ⊆ K)
    (hQ₀ : ∀ n t, t ≤ 0 → Q n t = 0)
    (hj : ∀ n t ξ i, 1 ≤ i → i ≤ 8 → ∀ y ∈ tsupport (fun x ↦ Q n t x ξ),
      ‖iteratedFDeriv ℝ i (fun x ↦ carrierScale (k n) δ t * lam n t x ξ) y‖ ≤
        D * (carrierScale (k n) δ t * lam n t y ξ))
    (hQj : ∀ n t ξ i, i ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ i (fun x ↦ Q n t x ξ) y‖ ≤ B)
    {u v : ℕ → FT → ℂ} {U V₀ : ℝ}
    (hu : ∀ n, Measurable (u n)) (hv : ∀ n, Measurable (v n))
    (hu₂ : ∀ n, MemLp (u n) 2 MFT) (hv₂ : ∀ n, MemLp (v n) 2 MFT)
    (hU : ∀ n, lpNorm (u n) 2 MFT ≤ U) (hV₀ : ∀ n, lpNorm (v n) 2 MFT ≤ V₀) :
    let H := fun n ↦ carrierScale (k n) δ
    let N := fun n t ↦ max 1 (Real.log (1 / H n t))
    let A := fun n t ↦ highCrossPotentialAmplitude (fun y ξ ↦ H n t * lam n t y ξ) (Q n t) (V n t)
    (∀ n, Measurable (fun p : ℝ × Space × Space ↦ A n p.1 p.2.1 p.2.2)) →
    (∀ᶠ n in atTop, ∀ t > 0, ∀ ξ, ∀ y ∈ tsupport (fun x ↦ Q n t x ξ),
      (10 : ℝ) / 11 < (twoScaleCoordinates (H n t * lam n t y ξ) (N n t)).2) →
    Tendsto (fun n ↦ ∫ p, highPhysicalMidpointKernel id (A n) (u n) (v n) p
      ∂(radianShiftMeasure.prod MFT)) atTop (𝓝 0) := by
  intro H N A hAm hsep
  have hpos : ∀ t : ℝ, ∀ n, 0 < H n t := fun t n ↦ scale_pos (hk n) δ t
  obtain ⟨W, hW, hW₀, hA⟩ := exists_high_physical_log_potential_envelope hK
    (a := 1) (k := fun n t y ξ ↦ H n t * lam n t y ξ) (by norm_num) hδ (.of_forall hk) hk₀
    hB hD hM hV (fun n t ξ ↦ contDiff_const.mul (hl n t ξ))
    (fun n t y ξ ↦ mul_pos (hpos t n) (hl₀ n t y ξ)) hQ hs hQ₀ hj hQj (by
      filter_upwards [hsep] with n hn
      intro t ht ξ y hy
      have he : (1 : ℝ) + 10 = 11 := by norm_num
      have hcut := hn t ht ξ y hy
      rw [← he] at hcut
      have hN : 0 < N n t := zero_lt_one.trans_le (le_max_left _ _)
      have h := (graph_join_chart_log_support_iff (hpos t n) hN (hl₀ n t y ξ).le
        (by norm_num : (0 : ℝ) ≤ 10)).mp hcut
      have hNle : Real.log (1 / H n t) ≤ N n t := le_max_right _ _
      rw [div_one]
      change 10 * Real.log (1 / H n t) < H n t * lam n t y ξ
      exact (mul_le_mul_of_nonneg_left hNle (by norm_num : (0 : ℝ) ≤ 10)).trans_lt h)
  exact tendsto_integral_high_physical_midpoint_small (s := id) measurable_id hAm hW hW₀
    (fun _ ↦ sq_nonneg _)
    (eventually_uniform_high_separated_log_inverse_square (a := 1) (by norm_num)
      hδ (.of_forall hk) hk₀).1 hA hu hv hu₂ hv₂ hU hV₀

end NLW
