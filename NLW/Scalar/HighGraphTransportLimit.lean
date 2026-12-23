module

public import NLW.Acoustic.GraphHamiltonian
public import NLW.Acoustic.GraphMetricEllipticity
public import NLW.Scalar.HighCompactTransport
public import NLW.Scalar.PositiveMetricDrift
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # High-frequency graph transport and compactification -/

public section

open ContinuousLinearMap Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

/-- On the late graph tail the quadratic form is uniformly positive in the Euclidean norm. -/
theorem high_graph_quadratic_elliptic
    {ψ : ℝ × Space → ℝ} {a₀ R G wMin : ℝ} (hR : 0 ≤ R) (hG : 0 ≤ G)
    (hwMin : 0 < wMin)
    (hψ : ∀ s ∈ Ioi a₀, ∀ y : Space, DifferentiableAt ℝ ψ (s, y))
    (hrad : ∀ s ∈ Ioi a₀, ∀ y : Space, ‖y‖ ≤ R → 0 < physicalGraphRadicand ψ (s, y))
    (hg : ∀ s ∈ Ioi a₀, ∀ y : Space, ‖y‖ ≤ R → ‖gradient (fun u ↦ ψ (s, u)) y‖ ≤ G)
    (hgOutside : ∀ s ∈ Ioi a₀, ∀ y : Space, R < ‖y‖ →
      gradient (fun u ↦ ψ (s, u)) y = 0)
    (hw : ∀ s ∈ Ioi a₀, ∀ y : Space, wMin ≤ phaseGraphSlope 1 ψ (s, y)) :
    ∃ ell > 0, ∀ s ∈ Ioi a₀, ∀ y ξ : Space, ell * ‖ξ‖ ^ 2 ≤
      ∑ i, ∑ j, graphTrialSpatialMatrix ψ i j (s, y) * (ξ i * ξ j) := by
  obtain ⟨hpos, _, he⟩ :=
    graph_trial_spatial_matrix_late_tail_bounds hR hG hwMin hψ hrad hg hgOutside hw
  refine ⟨_, hpos, fun s hs y ξ ↦ ?_⟩
  have hnorm : (∑ i : Fin 3, ξ i ^ 2) = ‖ξ‖ ^ 2 := by
    simpa only [EuclideanSpace.inner_basisFun_real] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_sq_inner_left ξ
  rw [← hnorm]
  exact he s hs y (fun i ↦ ξ i)

/-- The scaled physical covector has the logarithmic dilation rate
`-(δ + N'/N)` at fixed physical covector. -/
theorem hasDerivAt_high_graph_scaled_covector {H N : ℝ → ℝ} {a δ n' : ℝ}
    (hH : HasDerivAt H (-δ * H a) a) (hN : HasDerivAt N n' a)
    (hn : N a ≠ 0) (ξ : Space) :
    HasDerivAt (fun t ↦ (H t / N t) • ξ)
      (-(δ + n' / N a) • ((H a / N a) • ξ)) a := by
  convert ((hH.div hN hn).smul_const ξ) using 1
  rw [smul_smul]
  congr 1
  field_simp
  ring

/-- At fixed physical covector the relative magnitude contains the scale rate
`-(δ + N'/N)` and the physical metric time derivative. -/
theorem hasDerivAt_high_graph_relative_magnitude
    {b : ℝ → Space → Space →L[ℝ] Space} {b' : Space →L[ℝ] Space}
    {H N : ℝ → ℝ} {a δ n' : ℝ} {y ξ : Space}
    (hH : HasDerivAt H (-δ * H a) a) (hN : HasDerivAt N n' a)
    (hn : N a ≠ 0) (hb : HasDerivAt (fun t ↦ b t y) b' a)
    (hpos : 0 < 1 + inner ℝ ξ (b a y ξ)) :
    HasDerivAt (fun t ↦ H t / N t * metricDispersion b t y ξ)
      ((H a / N a * metricDispersion b a y ξ) *
        (inner ℝ ξ (b' ξ) / (2 * metricDispersion b a y ξ ^ 2) -
          δ - n' / N a)) a := by
  have hlen : metricDispersion b a y ξ ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  convert (hH.div hN hn).mul (hasDerivAt_metricDispersion_of_metric hb hpos) using 1
  simp only [Pi.div_apply]
  field_simp
  ring

/-- Rationalizing the inhomogeneous length gives a relative error bounded by
the inverse square of the homogeneous length. -/
theorem high_graph_relative_length_error {q : ℝ} (hq : 0 < q) :
    0 ≤ Real.sqrt (1 + q) / Real.sqrt q - 1 ∧
      Real.sqrt (1 + q) / Real.sqrt q - 1 ≤ q⁻¹ := by
  have hk := Real.sqrt_pos.2 hq
  have hlen : Real.sqrt q ≤ Real.sqrt (1 + q) := Real.sqrt_le_sqrt (by linarith)
  have hsq := Real.sq_sqrt hq.le
  have hlensq := Real.sq_sqrt (show 0 ≤ 1 + q by linarith)
  have hfac : (Real.sqrt (1 + q) - Real.sqrt q) *
      (Real.sqrt (1 + q) + Real.sqrt q) = 1 := by
    linarith only [show (Real.sqrt (1 + q) - Real.sqrt q) *
      (Real.sqrt (1 + q) + Real.sqrt q) = Real.sqrt (1 + q) ^ 2 - Real.sqrt q ^ 2 by ring,
      hsq, hlensq]
  constructor
  · exact sub_nonneg.mpr ((le_div_iff₀ hk).2 (by simpa only [one_mul] using hlen))
  · have hp := mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Real.sqrt_nonneg q) :
        Real.sqrt (1 + q) ≤ Real.sqrt (1 + q) + Real.sqrt q) (sub_nonneg.mpr hlen)
    have hp' : (Real.sqrt (1 + q) - Real.sqrt q) * Real.sqrt q ≤ 1 :=
      (mul_le_mul_of_nonneg_left hlen (sub_nonneg.mpr hlen)).trans (hp.trans_eq hfac)
    have hrew : Real.sqrt (1 + q) / Real.sqrt q - 1 =
        (Real.sqrt (1 + q) - Real.sqrt q) / Real.sqrt q := by field_simp
    rw [hrew, inv_eq_one_div, div_le_div_iff₀ hk hq, one_mul]
    calc
      _ = ((Real.sqrt (1 + q) - Real.sqrt q) * Real.sqrt q) * Real.sqrt q := by
        rw [mul_assoc, ← pow_two, hsq]
      _ ≤ Real.sqrt q := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hp' hk.le

/-- On the high band the relative length error is uniformly at most
`(H/N)² / η²`, even when the homogeneous length is unbounded. -/
theorem high_graph_relative_length_error_on_band {q H N η : ℝ}
    (hH : 0 < H) (hN : 0 < N) (hη : 0 < η)
    (hl : η ≤ H / N * Real.sqrt q) :
    0 ≤ Real.sqrt (1 + q) / Real.sqrt q - 1 ∧
      Real.sqrt (1 + q) / Real.sqrt q - 1 ≤ (H / N) ^ 2 / η ^ 2 := by
  have hs : 0 < H / N := div_pos hH hN
  have hk : 0 < Real.sqrt q := pos_of_mul_pos_right (hη.trans_le hl) hs.le
  have hq := Real.sqrt_pos.1 hk
  obtain ⟨hlo, hhi⟩ := high_graph_relative_length_error hq
  refine ⟨hlo, hhi.trans ?_⟩
  have hsquare := (sq_le_sq₀ hη.le (mul_nonneg hs.le hk.le)).2 hl
  rw [mul_pow, Real.sq_sqrt hq.le] at hsquare
  rw [inv_eq_one_div, div_le_div_iff₀ hq (sq_pos_of_pos hη), one_mul]
  simpa only [mul_comm] using hsquare

/-- Replacing the inhomogeneous logarithmic rate denominator by the homogeneous
one costs one inverse metric square times the homogeneous rate. The same
coefficient occurs in the signed and sign-separated weak equations. -/
theorem high_graph_log_rate_replacement {A q : ℝ} (hq : 0 < q) :
    |A / (1 + q) - A / q| = |A / q| / (1 + q) ∧
      |A / (1 + q) - A / q| ≤ |A / q| * q⁻¹ := by
  have hq' : 0 < 1 + q := by linarith
  have he : A / (1 + q) - A / q = -(A / q) / (1 + q) := by
    field_simp
    ring
  rw [he, abs_div, abs_neg, abs_of_pos hq']
  exact ⟨rfl, by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hq (by linarith)) (abs_nonneg _)⟩

section CompactTest

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {k m : TorusRayPhase E → ℝ}

/-- Pull back a test on the compact magnitude chart to physical covectors by
the dilation `ζ = σ ξ` and compactification of the metric magnitude. -/
@[expose] noncomputable def highGraphPullback (k : TorusRayPhase E → ℝ)
    (σ : ℝ) (Q : ResolvedRayPhase E → ℝ) : TorusRayPhase E → ℝ :=
  Q ∘ highCompactOfResolved k ∘ resolvedRayOfCovector ∘ torusRayFiberScale σ

omit [FiniteDimensional ℝ E] in
private theorem differentiableAt_highCompactOfResolved
    {q : ResolvedRayPhase E} (hk : DifferentiableAt ℝ k (resolvedRayUnit q))
    (hl : 0 < resolvedRayMagnitude k q) :
    DifferentiableAt ℝ (highCompactOfResolved k) q := by
  have hmag : DifferentiableAt ℝ (resolvedRayMagnitude k) q :=
    (highCompactRadius (E := E)).differentiableAt.mul
      (hk.comp q (resolvedRayUnit (E := E)).differentiableAt)
  have hquot : DifferentiableAt ℝ
      (fun x ↦ resolvedRayMagnitude k x / (1 + resolvedRayMagnitude k x)) q :=
    by
      rw [show (fun x ↦ resolvedRayMagnitude k x / (1 + resolvedRayMagnitude k x)) =
          resolvedRayMagnitude k * (fun x ↦ 1 + resolvedRayMagnitude k x)⁻¹ by
        funext x
        simp only [Pi.mul_apply, Pi.inv_apply, div_eq_mul_inv]]
      exact hmag.mul ((hmag.const_add 1).inv (add_pos zero_lt_one hl).ne')
  exact differentiableAt_fst.prodMk
    (differentiableAt_snd.fst.prodMk (hquot.prodMk differentiableAt_snd.snd.snd))

/-- After positive covector dilation the controlled homogeneous test derivative
is exactly the compact ray derivative on finite magnitudes. In particular
`v = 0` gives the Hamilton derivative and subtracting `v = 1` gives the slow
derivative. The test is differentiated in the ambient compact chart. -/
theorem high_graph_fderiv_pullback
    (Ω : ℝ × ℝ) (δ v : ℝ) {q : ResolvedRayPhase E} {σ : ℝ}
    (hσ : 0 < σ) (hr : 0 < q.2.2.1) (hu : ‖q.2.2.2‖ = 1)
    (hk : torus_ray_pos_homogeneous k) (hm : torus_ray_pos_homogeneous m)
    (hkd : DifferentiableAt ℝ k (resolvedRayUnit q))
    (hmd : DifferentiableAt ℝ m (resolvedRayUnit q))
    (hp : 0 < k (resolvedRayUnit q)) {Q : ResolvedRayPhase E → ℝ}
    (hQ : Differentiable ℝ Q) :
    fderiv ℝ (highGraphPullback k σ Q) (resolvedRayBlowDown q)
        (torusRayVelocity k m Ω δ (resolvedRayBlowDown q) v) =
      fderiv ℝ Q (highCompactOfResolved k (q.1, q.2.1, σ * q.2.2.1, q.2.2.2))
        (highCompactRayVelocity k m Ω δ
          (highCompactOfResolved k (q.1, q.2.1, σ * q.2.2.1, q.2.2.2)) v) := by
  let q' : ResolvedRayPhase E := (q.1, q.2.1, σ * q.2.2.1, q.2.2.2)
  let z := resolvedRayBlowDown q
  let z' := resolvedRayBlowDown q'
  have hr' : 0 < q'.2.2.1 := mul_pos hσ hr
  have hz' : torusRayFiberScaleEquiv σ hσ.ne' z = z' := by
    change (q.1, q.2.1, σ • (q.2.2.1 • q.2.2.2)) =
      (q.1, q.2.1, (σ * q.2.2.1) • q.2.2.2)
    rw [smul_smul]
  have hkd' : DifferentiableAt ℝ k (resolvedRayUnit q') := hkd
  have hmd' : DifferentiableAt ℝ m (resolvedRayUnit q') := hmd
  have hp' : 0 < k (resolvedRayUnit q') := hp
  have hmag : 0 < resolvedRayMagnitude k q' := mul_pos hr' hp'
  have hz_ne : z'.2.2 ≠ 0 := by
    have hz_norm := norm_resolved_rayBlowDown q' hr'.le hu
    exact norm_pos_iff.mp (hz_norm.symm ▸ hr')
  let C := highCompactOfResolved k
  let F := Q ∘ C ∘ resolvedRayOfCovector
  have hres : resolvedRayOfCovector z' = q' :=
    resolved_rayOfCovector_blowDown q' hr' hu
  have hC := differentiableAt_highCompactOfResolved hkd' hmag
  have hF : DifferentiableAt ℝ F z' := by
    have hQC : DifferentiableAt ℝ (Q ∘ C) (resolvedRayOfCovector z') :=
      hres.symm ▸ (hQ (C q')).comp q' hC
    exact hQC.comp z' (contDiffAt_resolved_rayOfCovector (n := 1) hz_ne).differentiableAt_one
  have hkz : DifferentiableAt ℝ k z :=
    torus_ray_differentiableAt_fiberScale hk hr hkd
  have hmz : DifferentiableAt ℝ m z :=
    torus_ray_differentiableAt_fiberScale hm hr hmd
  change fderiv ℝ (F ∘ torusRayFiberScaleEquiv σ hσ.ne') z
    (torusRayVelocity k m Ω δ z v) = _
  rw [torus_ray_fderiv_test_fiberScale Ω δ v z hσ hk hm hkz hmz (hz'.symm ▸ hF), hz']
  rw [← fderiv_resolved_rayBlowDown_velocity Ω δ v q' hr' hk hm hkd' hmd']
  rw [← ContinuousLinearMap.comp_apply,
    ← fderiv_comp q' hF contDiff_resolved_rayBlowDown.differentiable_one.differentiableAt]
  change fderiv ℝ (Q ∘ C ∘ resolvedRayOfCovector ∘ resolvedRayBlowDown) q'
    (resolvedRayVelocity k m Ω δ q' v) = _
  let P : ResolvedRayPhase E → ResolvedRayPhase E :=
    resolvedRayOfCovector ∘ resolvedRayBlowDown
  have hP : DifferentiableAt ℝ P q' :=
    ((contDiffAt_resolved_rayOfCovector (n := 1) hz_ne).differentiableAt_one).comp q'
      contDiff_resolved_rayBlowDown.differentiable_one.differentiableAt
  have hPq : P q' = q' := hres
  have hTw : fderiv ℝ P q' (resolvedRayVelocity k m Ω δ q' v) =
      resolvedRayVelocity k m Ω δ q' v := by
    let W := resolvedRayVelocity k m Ω δ q' v
    let d := q'.2.2.2
    let p : ℝ → ResolvedRayPhase E := fun t ↦
      (q'.1 + t • W.1, q'.2.1 + t • W.2.1, q'.2.2.1 + t * W.2.2.1,
        ‖d + t • W.2.2.2‖⁻¹ • (d + t • W.2.2.2))
    have hd0 : d ≠ 0 := norm_ne_zero_iff.mp (by rw [show ‖d‖ = 1 from hu]; exact one_ne_zero)
    have htangent : ⟪d, W.2.2.2⟫_ℝ = 0 := resolved_rayVelocity_tangent Ω δ v q' hu
    have hdir := ((hasDerivAt_id (0 : ℝ)).smul_const W.2.2.2).const_add d
    have hdir' : HasDerivAt (fun t : ℝ ↦ d + t • W.2.2.2) W.2.2.2 0 := by
      simpa only [id_eq, one_smul] using hdir
    have hn : HasDerivAt (fun t : ℝ ↦ ‖d + t • W.2.2.2‖) 0 0 := by
      have hsq := hdir'.norm_sq
      have hne : ‖d + (0 : ℝ) • W.2.2.2‖ ^ 2 ≠ 0 := by
        rw [zero_smul, add_zero, show ‖d‖ = 1 from hu, one_pow]
        exact one_ne_zero
      simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _), zero_smul,
        add_zero, htangent, mul_zero, zero_div] using hsq.sqrt hne
    have hunit := (hn.inv (by rw [zero_smul, add_zero, show ‖d‖ = 1 from hu]; exact one_ne_zero)).smul hdir'
    change HasDerivAt (fun t : ℝ ↦ ‖d + t • W.2.2.2‖⁻¹ • (d + t • W.2.2.2)) _ 0 at hunit
    have hunit' : HasDerivAt (fun t : ℝ ↦ ‖d + t • W.2.2.2‖⁻¹ •
        (d + t • W.2.2.2)) W.2.2.2 0 := by
      simpa only [Pi.inv_apply, neg_zero, zero_div, zero_smul, add_zero, show ‖d‖ = 1 from hu,
        inv_one, one_smul] using hunit
    have hpath : HasDerivAt p W 0 := by
      have hphase := ((hasDerivAt_id (0 : ℝ)).smul_const W.1).const_add q'.1
      have hbase := ((hasDerivAt_id (0 : ℝ)).smul_const W.2.1).const_add q'.2.1
      have hradius := ((hasDerivAt_id (0 : ℝ)).mul_const W.2.2.1).const_add q'.2.2.1
      simpa only [p, id_eq, one_smul, one_mul] using
        HasDerivAt.prodMk hphase (HasDerivAt.prodMk hbase (HasDerivAt.prodMk hradius hunit'))
    have hp0 : p 0 = q' := by
      simp only [p, zero_smul, zero_mul, add_zero, show ‖d‖ = 1 from hu, inv_one, one_smul]
      rfl
    have hnear : P ∘ p =ᶠ[𝓝 0] p := by
      have hR : ∀ᶠ t : ℝ in 𝓝 0, 0 < q'.2.2.1 + t * W.2.2.1 := by
        have hc : ContinuousAt (fun t : ℝ ↦ q'.2.2.1 + t * W.2.2.1) 0 :=
          (continuous_const.add (continuous_id.mul continuous_const)).continuousAt
        exact hc (Ioi_mem_nhds (by simpa only [zero_mul, add_zero] using hr'))
      have hD : ∀ᶠ t : ℝ in 𝓝 0, d + t • W.2.2.2 ≠ 0 := by
        have hc : ContinuousAt (fun t : ℝ ↦ d + t • W.2.2.2) 0 :=
          (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
        exact hc (eventually_ne_nhds (by simpa only [zero_smul, add_zero] using hd0))
      filter_upwards [hR, hD] with t hrt hdt
      exact resolved_rayOfCovector_blowDown (p t) hrt (norm_smul_inv_norm hdt)
    have hw := hP.hasFDerivAt
    rw [← hp0] at hw
    simpa only [hp0] using
      (hw.comp_hasDerivAt 0 hpath).unique (hpath.congr_of_eventuallyEq hnear)
  change fderiv ℝ ((Q ∘ C) ∘ P) q' (resolvedRayVelocity k m Ω δ q' v) = _
  rw [fderiv_comp q' (hPq.symm ▸ (hQ (C q')).comp q' hC) hP,
    ContinuousLinearMap.comp_apply, hPq, hTw, fderiv_comp q' (hQ (C q')) hC,
    ContinuousLinearMap.comp_apply, fderiv_highCompactOfResolved_velocity q' v hk hkd' hmd' hp' hmag]

/-- At the infinity face the ambient normal component of the ray velocity
vanishes for every control, regardless of the normal derivative of the test. -/
theorem high_graph_compact_test_add_normal_at_one
    (Ω : ℝ × ℝ) (δ v A : ℝ) {q : ResolvedRayPhase E}
    (hr : highCompactRadius q = 1) {Q : ResolvedRayPhase E → ℝ}
    (hQ : DifferentiableAt ℝ Q q) :
    fderiv ℝ (fun x ↦ Q x + A * (highCompactRadius x - 1)) q
        (highCompactRayVelocity k m Ω δ q v) =
      fderiv ℝ Q q (highCompactRayVelocity k m Ω δ q v) := by
  have h := hQ.hasFDerivAt.add
    (((highCompactRadius (E := E)).hasFDerivAt (x := q)).sub_const 1 |>.const_mul A)
  change HasFDerivAt (fun x ↦ Q x + A * (highCompactRadius x - 1)) _ q at h
  rw [h.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul,
    high_compact_radius_velocity_eq_zero_at_one hr, mul_zero, add_zero]

end CompactTest


section SymbolJets

variable {P X Y ι I : Type*}
variable [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem iteratedFDeriv_parameter_slice (F : P × X → Y) (p : P) (x : X) (n : ℕ)
    (hF : ContDiffAt ℝ n F (p, x)) :
    iteratedFDeriv ℝ n (fun u ↦ F (p, u)) x =
      (iteratedFDeriv ℝ n F (p, x)).compContinuousLinearMap
        (fun _ ↦ inr ℝ P X) := by
  let G : P × X → Y := fun z ↦ F ((p, 0) + z)
  have hG : ContDiffAt ℝ n G ((inr ℝ P X) x) := by
    have ha : ContDiff ℝ n (fun z : P × X ↦ (p, 0) + z) :=
      contDiff_const.add contDiff_id
    have hp : (p, (0 : X)) + (inr ℝ P X) x = (p, x) := by simp
    exact (hp.symm ▸ hF).comp _ ha.contDiffAt
  have he : (fun u ↦ F (p, u)) = G ∘ inr ℝ P X := by
    funext u
    simp [G]
  let J := inr ℝ P X
  obtain ⟨U, hU, hUx, hGU'⟩ := hG.contDiffOn' le_rfl (by simp)
  have hGU : ContDiffOn ℝ n G U :=
    hGU'.mono (fun y hy ↦ ⟨mem_insert_of_mem _ (mem_univ y), hy⟩)
  have hJx : x ∈ J ⁻¹' U := hUx
  have hpre : IsOpen (J ⁻¹' U) := hU.preimage J.continuous
  have hcomp : ContDiffAt ℝ n (G ∘ J) x := hG.comp x J.contDiff.contDiffAt
  rw [he, ← iteratedFDerivWithin_eq_iteratedFDeriv hpre.uniqueDiffOn hcomp hJx,
    J.iteratedFDerivWithin_comp_right hGU hU.uniqueDiffOn hpre.uniqueDiffOn hUx le_rfl,
    iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn hG hUx]
  unfold G
  rw [iteratedFDeriv_comp_add_left]
  simp [J]

/-- Uniform convergence of parameters on a compact chart implies uniform
convergence of every fixed slice jet of a jointly smooth symbol. The chart
may meet a compactification face. -/
theorem high_graph_parameter_slice_jets
    (n : ℕ) (F : P × X → Y) {C : Set (P × X)} (hC : IsCompact C)
    (hF : ∀ z ∈ C, ContDiffAt ℝ n F z)
    {L : Filter ι} {p p₀ : ι → I → P} {x : ι → I → X} {A : ι → Set I}
    (hmem : ∀ᶠ t in L, ∀ i ∈ A t, (p t i, x t i) ∈ C ∧ (p₀ t i, x t i) ∈ C)
    (hclose : ∀ ε > (0 : ℝ), ∀ᶠ t in L, ∀ i ∈ A t, dist (p t i) (p₀ t i) < ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in L, ∀ i ∈ A t,
      ‖iteratedFDeriv ℝ n (fun u ↦ F (p t i, u)) (x t i) -
        iteratedFDeriv ℝ n (fun u ↦ F (p₀ t i, u)) (x t i)‖ < ε := by
  have hcont : ContinuousOn (iteratedFDeriv ℝ n F) C := fun z hz ↦
    ((hF z hz).continuousAt_iteratedFDeriv le_rfl).continuousWithinAt
  obtain ⟨d, hd, hdist⟩ :=
    Metric.uniformContinuousOn_iff.mp (hC.uniformContinuousOn_of_continuous hcont) ε hε
  filter_upwards [hmem, hclose d hd] with t ht hnear
  intro i hi
  obtain ⟨h₁, h₀⟩ := ht i hi
  have hj := hdist (p t i, x t i) h₁ (p₀ t i, x t i) h₀
    (by simpa only [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg)] using hnear i hi)
  rw [dist_eq_norm] at hj
  rw [iteratedFDeriv_parameter_slice F _ _ n (hF _ h₁),
    iteratedFDeriv_parameter_slice F _ _ n (hF _ h₀)]
  let D := iteratedFDeriv ℝ n F (p t i, x t i) - iteratedFDeriv ℝ n F (p₀ t i, x t i)
  have he : D.compContinuousLinearMap (fun _ ↦ inr ℝ P X) =
      (iteratedFDeriv ℝ n F (p t i, x t i)).compContinuousLinearMap (fun _ ↦ inr ℝ P X) -
      (iteratedFDeriv ℝ n F (p₀ t i, x t i)).compContinuousLinearMap (fun _ ↦ inr ℝ P X) := by
    ext u
    rfl
  rw [← he]
  refine (D.norm_compContinuousLinearMap_le _).trans_lt ?_
  have hp : (∏ _ : Fin n, ‖inr ℝ P X‖) ≤ 1 := by
    simpa only [Finset.prod_const_one] using
      (Finset.prod_le_prod₀ (s := Finset.univ) (g := fun _ : Fin n ↦ (1 : ℝ))
        (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ norm_inr_le_one ℝ P X))
  exact (mul_le_of_le_one_right (norm_nonneg D) hp).trans_lt hj

end SymbolJets


section NormalizedChart

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Metric length in a chart obtained by dividing the physical covector by a
fixed positive reference size. The parameter `e` is the inverse square of
that size. -/
@[expose] noncomputable def highGraphChartLength
    (b : P × (TorusPhase × E) → E →L[ℝ] E)
    (p : P) (e : ℝ) (z : TorusRayPhase E) : ℝ :=
  Real.sqrt (e + inner ℝ (b (p, z.1, z.2.1) z.2.2) z.2.2)

/-- A compact test in the normalized covector chart. At reciprocal scale
`τ = 0` its radius is one and the defining expression remains smooth. -/
@[expose] noncomputable def highGraphChartTest
    (b : P × (TorusPhase × E) → E →L[ℝ] E)
    (Q : ResolvedRayPhase E → ℝ) (s : (P × ℝ × ℝ) × TorusRayPhase E) : ℝ :=
  let (p, τ, e) := s.1
  let z := s.2
  let K := highGraphChartLength b p e z
  Q (z.1, z.2.1, K / (τ + K), ‖z.2.2‖⁻¹ • z.2.2)

omit [FiniteDimensional ℝ E] in
private theorem contDiffAt_highGraphChartLength
    {b : P × (TorusPhase × E) → E →L[ℝ] E} {s : (P × ℝ × ℝ) × TorusRayPhase E}
    {n : ℕ∞ω} (hb : ContDiff ℝ n b)
    (hs : 0 < s.1.2.2 + inner ℝ (b (s.1.1, s.2.1, s.2.2.1) s.2.2.2) s.2.2.2) :
    ContDiffAt ℝ n (fun u : (P × ℝ × ℝ) × TorusRayPhase E ↦
      highGraphChartLength b u.1.1 u.1.2.2 u.2) s := by
  have hbase : ContDiff ℝ n (fun u : (P × ℝ × ℝ) × TorusRayPhase E ↦
      (u.1.1, u.2.1, u.2.2.1)) :=
    contDiff_fst.fst.prodMk (contDiff_snd.fst.prodMk contDiff_snd.snd.fst)
  exact (contDiff_fst.snd.snd.add
    (((hb.comp hbase).clm_apply contDiff_snd.snd.snd).inner ℝ contDiff_snd.snd.snd)
    ).contDiffAt.sqrt hs.ne'

omit [FiniteDimensional ℝ E] in
/-- Smoothness in all parameters and in the full covector chart, including
at reciprocal scale zero. -/
theorem contDiffAt_highGraphChartTest
    {b : P × (TorusPhase × E) → E →L[ℝ] E} {Q : ResolvedRayPhase E → ℝ}
    {s : (P × ℝ × ℝ) × TorusRayPhase E} {n : ℕ∞ω}
    (hb : ContDiff ℝ n b) (hQ : ContDiff ℝ n Q) (hz : s.2.2.2 ≠ 0)
    (hs : 0 < s.1.2.2 + inner ℝ (b (s.1.1, s.2.1, s.2.2.1) s.2.2.2) s.2.2.2)
    (hτ : 0 ≤ s.1.2.1) :
    ContDiffAt ℝ n (highGraphChartTest b Q) s := by
  have hK := contDiffAt_highGraphChartLength hb hs
  have hKpos : 0 < highGraphChartLength b s.1.1 s.1.2.2 s.2 := Real.sqrt_pos.2 hs
  have hR := hK.div (contDiffAt_fst.snd.fst.add hK) (add_pos_of_nonneg_of_pos hτ hKpos).ne'
  have hn := (contDiffAt_snd.snd.snd :
    ContDiffAt ℝ n (fun u : (P × ℝ × ℝ) × TorusRayPhase E ↦ u.2.2.2) s).norm ℝ hz
  exact hQ.contDiffAt.comp s (contDiffAt_snd.fst.prodMk
    (contDiffAt_snd.snd.fst.prodMk (hR.prodMk
      ((hn.inv (norm_ne_zero_iff.mpr hz)).smul contDiffAt_snd.snd.snd))))

/-- Hamilton lift of the spatial momentum or magnitude, with both phase
circles held fixed. -/
@[expose] noncomputable def highGraphHamilton (f : TorusRayPhase E → ℝ)
    (z : TorusRayPhase E) : TorusRayPhase E :=
  (0, torusRayFiberGrad f z, -torusRayBaseGrad f z)

private theorem contDiffAt_highGraphHamilton {A : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] {f : A × TorusRayPhase E → ℝ}
    {s : A × TorusRayPhase E} {n : ℕ∞ω} (hf : ContDiffAt ℝ (n + 1) f s) :
    ContDiffAt ℝ n (fun u ↦ highGraphHamilton (fun z ↦ f (u.1, z)) u.2) s := by
  let D := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv
  let J := inr ℝ A (TorusRayPhase E)
  let Jy := (inr ℝ TorusPhase (E × E)).comp (inl ℝ E E)
  let Jξ := (inr ℝ TorusPhase (E × E)).comp (inr ℝ E E)
  have hd := hf.fderiv_right_succ
  have hpair : ContDiffAt ℝ n (fun u : A × TorusRayPhase E ↦
      ((0 : TorusPhase), D (((fderiv ℝ f u).comp J).comp Jξ),
        -D (((fderiv ℝ f u).comp J).comp Jy))) s :=
    contDiffAt_const.prodMk
      ((D.contDiff.contDiffAt.comp s ((hd.clm_comp contDiffAt_const).clm_comp
        (contDiffAt_const (c := Jξ)))).prodMk
        (D.contDiff.contDiffAt.comp s ((hd.clm_comp contDiffAt_const).clm_comp
          (contDiffAt_const (c := Jy)))).neg)
  refine hpair.congr_of_eventuallyEq ?_
  have hnear := (hf.of_le (show (1 : ℕ∞ω) ≤ n + 1 from
    le_add_of_nonneg_left (show 0 ≤ n from bot_le))).eventually (by simp)
  filter_upwards [hnear] with u hfu
  have hJ : HasFDerivAt (fun z ↦ (u.1, z)) J u.2 := by
    have h := (hasFDerivAt_const u.2 (c := u.1)).prodMk
      (hasFDerivAt_id (𝕜 := ℝ) u.2)
    exact h
  have hpartial : fderiv ℝ (fun z ↦ f (u.1, z)) u.2 = (fderiv ℝ f u).comp J :=
    (hfu.differentiableAt_one.hasFDerivAt.comp u.2 hJ).fderiv
  simp only [highGraphHamilton, torusRayFiberGrad, torusRayBaseGrad, hpartial]
  rfl

/-- The normalized Hamilton derivative and slow derivative of a compact test.
The extra parameter is the slow velocity of the graph parameters together
with the single logarithmic rate `N'/N`. The scale term only acts on the
reciprocal magnitude variable. -/
@[expose] noncomputable def highGraphChartTransport
    (b : P × (TorusPhase × E) → E →L[ℝ] E)
    (B : P × (TorusPhase × E) → E) (Q : ResolvedRayPhase E → ℝ)
    (Ω : ℝ × ℝ) (δ : ℝ)
    (s : ((P × ℝ × ℝ) × P × ℝ) × TorusRayPhase E) : ℝ × ℝ :=
  let ((p, τ, e), pd, rate) := s.1
  let z := s.2
  let L := fderiv ℝ (highGraphChartTest b Q) ((p, τ, e), z)
  (L (0, highGraphHamilton (highGraphChartLength b p e) z),
   L ((pd, (δ + rate) * τ, 0),
      (torusAngularVelocity Ω z.1, 0, 0) +
        highGraphHamilton (graphHamiltonianM (fun w ↦ B (p, w))) z))

/-- Both chart derivatives are jointly `C^n` up to reciprocal magnitude zero
on the positive metric region, from `C^(n+1)` coefficients and test. -/
theorem contDiffAt_highGraphChartTransport
    {b : P × (TorusPhase × E) → E →L[ℝ] E} {B : P × (TorusPhase × E) → E}
    {Q : ResolvedRayPhase E → ℝ} {Ω : ℝ × ℝ} {δ : ℝ}
    {n : ℕ∞ω} {s : ((P × ℝ × ℝ) × P × ℝ) × TorusRayPhase E}
    (hb : ContDiff ℝ (n + 1) b) (hB : ContDiff ℝ (n + 1) B)
    (hQ : ContDiff ℝ (n + 1) Q)
    (hz : s.2.2.2 ≠ 0)
    (hs : 0 < s.1.1.2.2 + inner ℝ (b (s.1.1.1, s.2.1, s.2.2.1) s.2.2.2) s.2.2.2)
    (hτ : 0 ≤ s.1.1.2.1) :
    ContDiffAt ℝ n (highGraphChartTransport b B Q Ω δ) s := by
  let X := ((P × ℝ × ℝ) × P × ℝ) × TorusRayPhase E
  let J : X → (P × ℝ × ℝ) × TorusRayPhase E := fun u ↦ (u.1.1, u.2)
  have hJ : ContDiff ℝ n J := contDiff_fst.fst.prodMk contDiff_snd
  have hD := ((contDiffAt_highGraphChartTest hb hQ hz hs hτ).fderiv_right_succ).comp s hJ.contDiffAt
  have hK := (contDiffAt_highGraphHamilton (contDiffAt_highGraphChartLength hb hs)).comp
    s hJ.contDiffAt
  let m : (P × ℝ × ℝ) × TorusRayPhase E → ℝ := fun u ↦
    graphHamiltonianM (fun w ↦ B (u.1.1, w)) u.2
  have hbase : ContDiff ℝ (n + 1) (fun u : (P × ℝ × ℝ) × TorusRayPhase E ↦
      (u.1.1, u.2.1, u.2.2.1)) :=
    contDiff_fst.fst.prodMk (contDiff_snd.fst.prodMk contDiff_snd.snd.fst)
  have hm : ContDiff ℝ (n + 1) m := (hB.comp hbase).inner ℝ contDiff_snd.snd.snd
  have hM := (contDiffAt_highGraphHamilton (s := J s) hm.contDiffAt).comp s hJ.contDiffAt
  have hω : ContDiff ℝ n (torusAngularVelocity Ω) := by
    unfold torusAngularVelocity
    exact ((contDiff_const.mul contDiff_fst.snd).prodMk
      (contDiff_const.mul contDiff_fst.fst)).prodMk
      ((contDiff_const.mul contDiff_snd.snd).prodMk (contDiff_const.mul contDiff_snd.fst))
  have hV : ContDiff ℝ n (fun u : X ↦
      (u.1.2.1, (δ + u.1.2.2) * u.1.1.2.1, (0 : ℝ))) :=
    contDiff_fst.snd.fst.prodMk (((contDiff_const.add contDiff_fst.snd.snd).mul
      contDiff_fst.fst.snd.fst).prodMk contDiff_const)
  have hphase : ContDiff ℝ n (fun u : X ↦
      (torusAngularVelocity Ω u.2.1, (0 : E × E))) :=
    (hω.comp contDiff_snd.fst).prodMk contDiff_const
  exact (hD.clm_apply (contDiffAt_const.prodMk hK)).prodMk
    (hD.clm_apply (hV.contDiffAt.prodMk (hphase.contDiffAt.add hM)))

/-- Every fixed normalized symbol jet of the physical slow and Hamilton
derivatives converges uniformly as the inverse-square frequency correction,
the scale-rate correction and the graph parameters converge on a compact
chart. The reciprocal magnitude may range all the way down to zero. -/
theorem high_graph_chart_transport_jet_convergence
    (b : P × (TorusPhase × E) → E →L[ℝ] E)
    (B : P × (TorusPhase × E) → E) (Q : ResolvedRayPhase E → ℝ)
    (Ω : ℝ × ℝ) (δ : ℝ) (j : ℕ)
    (hb : ContDiff ℝ ((j : ℕ∞ω) + 1) b) (hB : ContDiff ℝ ((j : ℕ∞ω) + 1) B)
    (hQ : ContDiff ℝ ((j : ℕ∞ω) + 1) Q)
    {C : Set (((P × ℝ × ℝ) × P × ℝ) × TorusRayPhase E)} (hC : IsCompact C)
    (hpos : ∀ s ∈ C, s.2.2.2 ≠ 0 ∧ 0 ≤ s.1.1.2.1 ∧
      0 < s.1.1.2.2 + inner ℝ (b (s.1.1.1, s.2.1, s.2.2.1) s.2.2.2) s.2.2.2)
    {ι I : Type*} {L : Filter ι} {A : ι → Set I}
    {p p₀ : ι → I → (P × ℝ × ℝ) × P × ℝ} {x : ι → I → TorusRayPhase E}
    (hmem : ∀ᶠ t in L, ∀ i ∈ A t, (p t i, x t i) ∈ C ∧ (p₀ t i, x t i) ∈ C)
    (hclose : ∀ ε > (0 : ℝ), ∀ᶠ t in L, ∀ i ∈ A t, dist (p t i) (p₀ t i) < ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in L, ∀ i ∈ A t,
      ‖iteratedFDeriv ℝ j (fun u ↦ highGraphChartTransport b B Q Ω δ (p t i, u)) (x t i) -
        iteratedFDeriv ℝ j (fun u ↦ highGraphChartTransport b B Q Ω δ (p₀ t i, u)) (x t i)‖ < ε :=
  high_graph_parameter_slice_jets j _ hC
    (fun s hs ↦ contDiffAt_highGraphChartTransport hb hB hQ
      (hpos s hs).1 (hpos s hs).2.2 (hpos s hs).2.1)
    hmem hclose hε

end NormalizedChart


section PhysicalChart

variable {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [FiniteDimensional ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- A constant reference dilation pulls the normalized length back to the
physical length after restoring a factor of the reference frequency. -/
theorem high_graph_chart_length_mul
    (b : P × (TorusPhase × E) → E →L[ℝ] E) (p : P)
    {R : ℝ} (hR : 0 < R) (z : TorusRayPhase E) :
    highGraphChartLength b p 1 (torusRayFiberScale R z) =
      R * highGraphChartLength b p (R⁻¹ ^ 2) z := by
  simp only [highGraphChartLength, torusRayFiberScale_apply, map_smul,
    real_inner_smul_left, real_inner_smul_right]
  have he (q : ℝ) : 1 + R * (R * q) = R ^ 2 * (R⁻¹ ^ 2 + q) := by
    field_simp
  rw [he, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le]

omit [FiniteDimensional ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The chart test is exactly the physical test on positive covector
dilations. The inverse frequency and the reciprocal magnitude scale enter
through separate parameters, including at very large relative magnitude. -/
theorem high_graph_chart_test_fiberScale
    (b : P × (TorusPhase × E) → E →L[ℝ] E) (Q : ResolvedRayPhase E → ℝ)
    (p : P) {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ)
    {z : TorusRayPhase E} (hz : z.2.2 ≠ 0)
    (hmetric : 0 ≤ inner ℝ (b (p, z.1, z.2.1) z.2.2) z.2.2) :
    highGraphChartTest b Q ((p, σ⁻¹, 1), torusRayFiberScale R z) =
      highGraphChartTest b Q ((p, (σ * R)⁻¹, R⁻¹ ^ 2), z) := by
  have hl := high_graph_chart_length_mul b p hR z
  have hd : ‖R • z.2.2‖⁻¹ • (R • z.2.2) = ‖z.2.2‖⁻¹ • z.2.2 := by
    rw [norm_smul, Real.norm_of_nonneg hR.le, mul_inv_rev, smul_smul]
    congr 1
    field_simp
  change Q (z.1, z.2.1, highGraphChartLength b p 1 (torusRayFiberScale R z) /
    (σ⁻¹ + highGraphChartLength b p 1 (torusRayFiberScale R z)),
      ‖R • z.2.2‖⁻¹ • (R • z.2.2)) = _
  unfold highGraphChartTest
  rw [hl, hd]
  congr 3
  generalize hk : highGraphChartLength b p (R⁻¹ ^ 2) z = K
  have hK : 0 < K := hk ▸ Real.sqrt_pos.2
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos (inv_pos.mpr hR)) hmetric)
  rw [mul_inv_rev]
  have h₁ : σ⁻¹ + R * K ≠ 0 := (add_pos (inv_pos.mpr hσ) (mul_pos hR hK)).ne'
  have h₂ : R⁻¹ * σ⁻¹ + K ≠ 0 := (add_pos (mul_pos (inv_pos.mpr hR)
    (inv_pos.mpr hσ)) hK).ne'
  field_simp

/-- The tangent space dilation also carries the Hamilton field when the
physical length is a constant multiple of its normalized expression. -/
theorem high_graph_hamilton_fiberScale_of_eventuallyEq
    {f g : TorusRayPhase E → ℝ} {z : TorusRayPhase E} {R : ℝ}
    (hR : 0 < R) (hf : DifferentiableAt ℝ f (torusRayFiberScale R z))
    (hg : DifferentiableAt ℝ g z)
    (he : f ∘ torusRayFiberScale R =ᶠ[𝓝 z] fun u ↦ R * g u) :
    highGraphHamilton f (torusRayFiberScale R z) =
      torusRayFiberScale R (highGraphHamilton g z) := by
  let D := torusRayFiberScale (E := E) R
  have h := (hf.hasFDerivAt.comp z (D.hasFDerivAt (x := z))).unique
    ((hg.hasFDerivAt.const_mul R).congr_of_eventuallyEq he)
  have hy (w : E) : fderiv ℝ f (D z) (0, w, 0) = R * fderiv ℝ g z (0, w, 0) := by
    have hw := DFunLike.congr_fun h (0, w, 0)
    change fderiv ℝ f (D z) ((0, w, R • (0 : E))) = _ at hw
    simpa only [smul_zero, smul_apply, smul_eq_mul] using hw
  have hξ (w : E) : R * fderiv ℝ f (D z) (0, 0, w) = R * fderiv ℝ g z (0, 0, w) := by
    have hw := DFunLike.congr_fun h (0, 0, w)
    change fderiv ℝ f (D z) (0, 0, R • w) = R * fderiv ℝ g z (0, 0, w) at hw
    rw [show ((0, 0, R • w) : TorusRayPhase E) = R • ((0, 0, w) : TorusRayPhase E) by simp,
      map_smul, smul_eq_mul] at hw
    exact hw
  have hbase : torusRayBaseGrad f (D z) = R • torusRayBaseGrad g z := by
    apply ext_inner_right ℝ
    intro w
    rw [real_inner_smul_left, torus_ray_inner_baseGrad, torus_ray_inner_baseGrad]
    exact hy w
  have hfiber : torusRayFiberGrad f (D z) = torusRayFiberGrad g z := by
    apply ext_inner_right ℝ
    intro w
    rw [torus_ray_inner_fiberGrad, torus_ray_inner_fiberGrad]
    exact mul_left_cancel₀ hR.ne' (hξ w)
  change (0, torusRayFiberGrad f (D z), -torusRayBaseGrad f (D z)) =
    (0, torusRayFiberGrad g z, R • (-torusRayBaseGrad g z))
  rw [hfiber, hbase, smul_neg]

end PhysicalChart


section PhysicalTransport

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private noncomputable def highGraphChartDilation (R : ℝ) :
    ((P × ℝ × ℝ) × TorusRayPhase E) →L[ℝ] ((P × ℝ × ℝ) × TorusRayPhase E) :=
  ((ContinuousLinearMap.id ℝ P).prodMap
    ((R • ContinuousLinearMap.id ℝ ℝ).prodMap (R ^ 2 • ContinuousLinearMap.id ℝ ℝ))).prodMap
    (torusRayFiberScale R)

omit [FiniteDimensional ℝ E] in
private theorem highGraphChartDilation_apply (R : ℝ)
    (s : (P × ℝ × ℝ) × TorusRayPhase E) :
    highGraphChartDilation R s =
      ((s.1.1, R * s.1.2.1, R ^ 2 * s.1.2.2), torusRayFiberScale R s.2) := rfl

omit [FiniteDimensional ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P] in
private theorem highGraphChartLength_dilation
    (b : P × (TorusPhase × E) → E →L[ℝ] E) (p : P) (e : ℝ)
    {R : ℝ} (hR : 0 < R) (z : TorusRayPhase E) :
    highGraphChartLength b p (R ^ 2 * e) (torusRayFiberScale R z) =
      R * highGraphChartLength b p e z := by
  simp only [highGraphChartLength, torusRayFiberScale_apply, map_smul,
    real_inner_smul_left, real_inner_smul_right]
  rw [show ∀ q : ℝ, R ^ 2 * e + R * (R * q) = R ^ 2 * (e + q) by intro q; ring,
    Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le]

omit [FiniteDimensional ℝ E] in
private theorem highGraphChartTest_dilation
    (b : P × (TorusPhase × E) → E →L[ℝ] E) (Q : ResolvedRayPhase E → ℝ)
    {R : ℝ} (hR : 0 < R) :
    highGraphChartTest b Q ∘ highGraphChartDilation R = highGraphChartTest b Q := by
  funext s
  simp only [Function.comp_apply, highGraphChartDilation_apply, highGraphChartTest]
  rw [highGraphChartLength_dilation b _ _ hR]
  simp only [torusRayFiberScale_apply, ← mul_add,
    mul_div_mul_left _ _ hR.ne', norm_smul, Real.norm_of_nonneg hR.le, mul_inv_rev,
    smul_smul, mul_assoc, inv_mul_cancel₀ hR.ne', mul_one]

/-- Fixed positive covector dilation transports the actual slow and
Hamilton derivatives to the normalized chart. In physical variables take
`R = ‖ξ‖`, `τ = (H/N * R)⁻¹`, and `e = R⁻¹²`. -/
theorem high_graph_chart_transport_dilation
    {b : P × (TorusPhase × E) → E →L[ℝ] E} {B : P × (TorusPhase × E) → E}
    {Q : ResolvedRayPhase E → ℝ} {Ω : ℝ × ℝ} {δ : ℝ}
    (hb : ContDiff ℝ 1 b) (hB : ContDiff ℝ 1 B) (hQ : ContDiff ℝ 1 Q)
    {p pd : P} {e τ rate R : ℝ} (hR : 0 < R) (hτ : 0 ≤ τ)
    {z : TorusRayPhase E} (hz : z.2.2 ≠ 0)
    (hs : 0 < e + inner ℝ (b (p, z.1, z.2.1) z.2.2) z.2.2) :
    highGraphChartTransport b B Q Ω δ (((p, R * τ, R ^ 2 * e), pd, rate),
      torusRayFiberScale R z) =
      highGraphChartTransport b B Q Ω δ (((p, τ, e), pd, rate), z) := by
  let s : (P × ℝ × ℝ) × TorusRayPhase E := ((p, τ, e), z)
  let D := highGraphChartDilation (P := P) (E := E) R
  have hzR : (D s).2.2.2 ≠ 0 := smul_ne_zero hR.ne' hz
  have hsR : 0 < (D s).1.2.2 + ⟪b ((D s).1.1, (D s).2.1, (D s).2.2.1)
      (D s).2.2.2, (D s).2.2.2⟫_ℝ := by
    change 0 < R ^ 2 * e + ⟪b (p, z.1, z.2.1) (R • z.2.2), R • z.2.2⟫_ℝ
    rw [map_smul, real_inner_smul_left, real_inner_smul_right]
    have he (q : ℝ) : R ^ 2 * e + R * (R * q) = R ^ 2 * (e + q) := by ring
    rw [he]
    exact mul_pos (sq_pos_of_pos hR) hs
  have htest := (contDiffAt_highGraphChartTest hb hQ hzR hsR
    (show 0 ≤ (D s).1.2.1 from mul_nonneg hR.le hτ)).differentiableAt (by simp)
  have hdiff := (htest.hasFDerivAt.comp s (D.hasFDerivAt (x := s))).fderiv
  change fderiv ℝ (highGraphChartTest b Q ∘ highGraphChartDilation R) s =
    (fderiv ℝ (highGraphChartTest b Q) (D s)).comp D at hdiff
  rw [highGraphChartTest_dilation b Q hR] at hdiff
  let K := highGraphChartLength b p e
  let K' := highGraphChartLength b p (R ^ 2 * e)
  have hK : DifferentiableAt ℝ K z :=
    ((contDiffAt_highGraphChartLength (s := s) hb hs).comp z
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hK' : DifferentiableAt ℝ K' (torusRayFiberScale R z) :=
    ((contDiffAt_highGraphChartLength (s := D s) hb hsR).comp (D s).2
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hk := high_graph_hamilton_fiberScale_of_eventuallyEq hR hK' hK
    (.of_forall (highGraphChartLength_dilation b p e hR))
  let m := graphHamiltonianM (fun w ↦ B (p, w))
  have hm : ContDiff ℝ 1 m :=
    contDiff_graph_hamiltonianM (hB.comp (contDiff_const.prodMk contDiff_id))
  have hM := high_graph_hamilton_fiberScale_of_eventuallyEq hR
    (hm.differentiable (by simp) (torusRayFiberScale R z)) (hm.differentiable (by simp) z)
    (.of_forall (fun u ↦ graph_hamiltonianM_pos_homogeneous (fun w ↦ B (p, w)) R hR u))
  change (fderiv ℝ (highGraphChartTest b Q) (D s) (0, highGraphHamilton K' _),
    fderiv ℝ (highGraphChartTest b Q) (D s)
      ((pd, (δ + rate) * (R * τ), 0),
        (torusAngularVelocity Ω z.1, 0, 0) + highGraphHamilton m _)) =
    (fderiv ℝ (highGraphChartTest b Q) s (0, highGraphHamilton K z),
    fderiv ℝ (highGraphChartTest b Q) s
      ((pd, (δ + rate) * τ, 0), (torusAngularVelocity Ω z.1, 0, 0) + highGraphHamilton m z))
  rw [hdiff, hk, hM, comp_apply, comp_apply]
  simp only [D, highGraphChartDilation_apply, Prod.fst_zero, Prod.snd_zero, mul_zero,
    Prod.mk_zero_zero, torusRayFiberScale_apply, Prod.fst_add, Prod.snd_add,
    Prod.mk_add_mk, zero_add]
  ring_nf

end PhysicalTransport


section PhysicalSymbolJets

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem high_graph_chart_transport_jet_dilation
    {b : P × (TorusPhase × E) → E →L[ℝ] E} {B : P × (TorusPhase × E) → E}
    {Q : ResolvedRayPhase E → ℝ} {Ω : ℝ × ℝ} {δ : ℝ}
    (hb : ContDiff ℝ 1 b) (hB : ContDiff ℝ 1 B) (hQ : ContDiff ℝ 1 Q)
    {p pd : P} {e τ rate R : ℝ} (hR : 0 < R) (hτ : 0 ≤ τ)
    {z : TorusRayPhase E} (hz : z.2.2 ≠ 0)
    (hs : 0 < e + ⟪b (p, z.1, z.2.1) z.2.2, z.2.2⟫_ℝ) (j : ℕ) :
    iteratedFDeriv ℝ j (fun u ↦ highGraphChartTransport b B Q Ω δ
        (((p, R * τ, R ^ 2 * e), pd, rate), torusRayFiberScale R u)) z =
      iteratedFDeriv ℝ j (fun u ↦ highGraphChartTransport b B Q Ω δ
        (((p, τ, e), pd, rate), u)) z := by
  have hc : Continuous (fun u : TorusRayPhase E ↦
      e + ⟪b (p, u.1, u.2.1) u.2.2, u.2.2⟫_ℝ) :=
    continuous_const.add (((hb.continuous.comp (continuous_const.prodMk
      (continuous_fst.prodMk continuous_snd.fst))).clm_apply continuous_snd.snd).inner
      continuous_snd.snd)
  have hp : ∀ᶠ u in 𝓝 z, 0 < e + ⟪b (p, u.1, u.2.1) u.2.2, u.2.2⟫_ℝ :=
    hc.continuousAt (Ioi_mem_nhds hs)
  have hne : ∀ᶠ u : TorusRayPhase E in 𝓝 z, u.2.2 ≠ 0 :=
    continuous_snd.snd.continuousAt (eventually_ne_nhds hz)
  have he : (fun u ↦ highGraphChartTransport b B Q Ω δ
        (((p, R * τ, R ^ 2 * e), pd, rate), torusRayFiberScale R u)) =ᶠ[𝓝 z]
      fun u ↦ highGraphChartTransport b B Q Ω δ (((p, τ, e), pd, rate), u) := by
    filter_upwards [hp, hne] with u hu hnu
    exact high_graph_chart_transport_dilation hb hB hQ hR hτ hnu hu
  have he' := he.filter_mono (nhdsWithin_le_nhds (s := univ))
  simpa only [iteratedFDerivWithin_univ] using
    (he'.iteratedFDerivWithin (𝕜 := ℝ) j).self_of_nhdsWithin (mem_univ _)

/-- Fixed order-zero symbol jets converge in physical covectors. The
seminorm uses the norm of the jet after dilating the covector directions by
the reference frequency `R`. Taking `R = √(1 + ‖ξ‖²)` gives the usual
order-zero weight with one factor per covector derivative. The physical
inverse square is restored by `R² e`, which equals one for `e = R⁻²`. -/
theorem high_graph_order_zero_transport_convergence
    (b : P × (TorusPhase × E) → E →L[ℝ] E)
    (B : P × (TorusPhase × E) → E) (Q : ResolvedRayPhase E → ℝ)
    (Ω : ℝ × ℝ) (δ : ℝ) (j : ℕ)
    (hb : ContDiff ℝ ((j : ℕ∞ω) + 1) b) (hB : ContDiff ℝ ((j : ℕ∞ω) + 1) B)
    (hQ : ContDiff ℝ ((j : ℕ∞ω) + 1) Q)
    {C : Set (((P × ℝ × ℝ) × P × ℝ) × TorusRayPhase E)} (hC : IsCompact C)
    (hpos : ∀ s ∈ C, s.2.2.2 ≠ 0 ∧ 0 ≤ s.1.1.2.1 ∧
      0 < s.1.1.2.2 + ⟪b (s.1.1.1, s.2.1, s.2.2.1) s.2.2.2, s.2.2.2⟫_ℝ)
    {ι I : Type*} {L : Filter ι} {A : ι → Set I}
    {p p₀ : ι → I → (P × ℝ × ℝ) × P × ℝ} {x : ι → I → TorusRayPhase E}
    {R : ι → I → ℝ}
    (hR : ∀ᶠ t in L, ∀ i ∈ A t, 0 < R t i)
    (hmem : ∀ᶠ t in L, ∀ i ∈ A t, (p t i, x t i) ∈ C ∧ (p₀ t i, x t i) ∈ C)
    (hclose : ∀ ε > (0 : ℝ), ∀ᶠ t in L, ∀ i ∈ A t, dist (p t i) (p₀ t i) < ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in L, ∀ i ∈ A t,
      let D := fun (P' : (P × ℝ × ℝ) × P × ℝ) (u : TorusRayPhase E) ↦
        highGraphChartTransport b B Q Ω δ
          (((P'.1.1, R t i * P'.1.2.1, R t i ^ 2 * P'.1.2.2), P'.2),
            torusRayFiberScale (R t i) u)
      ‖iteratedFDeriv ℝ j (D (p t i)) (x t i) -
        iteratedFDeriv ℝ j (D (p₀ t i)) (x t i)‖ < ε := by
  filter_upwards [hR, hmem,
    high_graph_chart_transport_jet_convergence b B Q Ω δ j hb hB hQ hC
      hpos hmem hclose hε] with t ht hm hj
  intro i hi
  obtain ⟨ha, h₀⟩ := hm i hi
  obtain ⟨hξ, hτ, hs⟩ := hpos _ ha
  obtain ⟨_, hτ₀, hs₀⟩ := hpos _ h₀
  dsimp only
  have h1 : (1 : ℕ∞ω) ≤ (j : ℕ∞ω) + 1 := le_add_of_nonneg_left (show 0 ≤ (j : ℕ∞ω) from bot_le)
  rw [high_graph_chart_transport_jet_dilation (hb.of_le h1) (hB.of_le h1) (hQ.of_le h1) (ht i hi) hτ hξ hs,
    high_graph_chart_transport_jet_dilation (hb.of_le h1) (hB.of_le h1) (hQ.of_le h1) (ht i hi) hτ₀ hξ hs₀]
  exact hj i hi

end PhysicalSymbolJets


/-- A common coefficient replacement estimate for the two high weak
identities. The errors in the first-jet numerator and the metric square
enter separately, as does the inhomogeneous inverse-square correction. -/
theorem high_graph_log_rate_replace_metric
    {A A₀ q q₀ e ell : ℝ} (hEll : 0 < ell) (hq : ell ≤ q)
    (hq₀ : 0 < q₀) (he : 0 ≤ e) :
    |A / (e + q) - A₀ / q₀| ≤
      |A - A₀| / ell + |A₀ / q₀| * ((e + |q - q₀|) / ell) := by
  have hden : ell ≤ e + q := hq.trans (le_add_of_nonneg_left he)
  have hpos := hEll.trans_le hden
  have hre : A / (e + q) - A₀ / q₀ =
      (A - A₀) / (e + q) - (A₀ / q₀) * ((e + (q - q₀)) / (e + q)) := by
    field_simp
    ring
  rw [hre]
  refine (abs_sub _ _).trans ?_
  simp only [abs_div, abs_mul, abs_of_pos hpos, abs_of_pos hq₀]
  gcongr
  exact (abs_add_le _ _).trans_eq (by rw [abs_of_nonneg he])

section HomogeneousChart

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ E] in
/-- With the inhomogeneous square removed, the normalized chart evaluates the
pullback of the compactified homogeneous test at every positive finite scale. -/
theorem high_graph_chart_test_homogeneous
    (b : P × (TorusPhase × E) → E →L[ℝ] E) (p : P)
    (Q : ResolvedRayPhase E → ℝ) {τ : ℝ} (hτ : 0 < τ)
    {z : TorusRayPhase E} (hz : z.2.2 ≠ 0) :
    highGraphChartTest b Q ((p, τ, 0), z) =
      highGraphPullback (graphHamiltonianK (fun w ↦ b (p, w))) τ⁻¹ Q z := by
  let k := graphHamiltonianK (fun w ↦ b (p, w))
  let D := torusRayFiberScale (E := E) τ⁻¹
  let q := resolvedRayOfCovector (D z)
  have hzD : (D z).2.2 ≠ 0 := smul_ne_zero (inv_ne_zero hτ.ne') hz
  have hrad : 0 < q.2.2.1 := norm_pos_iff.mpr hzD
  have hm : resolvedRayMagnitude k q = τ⁻¹ * k z := by
    rw [resolved_rayMagnitude_eq_blowDown (graph_hamiltonianK_pos_homogeneous _) q hrad,
      resolved_rayBlowDown_ofCovector (D z) hzD]
    exact graph_hamiltonianK_pos_homogeneous _ _ (inv_pos.mpr hτ) z
  have hd : ‖(D z).2.2‖⁻¹ • (D z).2.2 = ‖z.2.2‖⁻¹ • z.2.2 := by
    change ‖τ⁻¹ • z.2.2‖⁻¹ • (τ⁻¹ • z.2.2) = _
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hτ).le, mul_inv_rev, smul_smul,
      mul_assoc, inv_mul_cancel₀ (inv_ne_zero hτ.ne'), mul_one]
  change Q (z.1, z.2.1, highGraphChartLength b p 0 z /
    (τ + highGraphChartLength b p 0 z), ‖z.2.2‖⁻¹ • z.2.2) =
      Q (z.1, z.2.1, resolvedRayMagnitude k q / (1 + resolvedRayMagnitude k q),
        ‖(D z).2.2‖⁻¹ • (D z).2.2)
  have hlen : highGraphChartLength b p 0 z = k z := by
    simp only [highGraphChartLength, zero_add, k, graphHamiltonianK]
  rw [hm, hd, hlen, show 1 + τ⁻¹ * k z = τ⁻¹ * (τ + k z) by
    rw [mul_add, inv_mul_cancel₀ hτ.ne'], mul_div_mul_left _ _ (inv_ne_zero hτ.ne')]

end HomogeneousChart


section TorusCounterpart

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- At zero inhomogeneous correction and zero scale-rate correction, the
Hamilton derivative minus the controlled slow derivative is precisely the
homogeneous torus derivative on the pulled-back test. This keeps the
ambient test derivatives before compactifying with the ray field. -/
theorem high_graph_chart_transport_homogeneous
    {b : P × (TorusPhase × E) → E →L[ℝ] E}
    {B : P × (TorusPhase × E) → E} {Q : ResolvedRayPhase E → ℝ}
    (Ω : ℝ × ℝ) (δ v : ℝ) (p : P) {τ : ℝ} (hτ : 0 < τ)
    {z : TorusRayPhase E} (hz : z.2.2 ≠ 0)
    (hb : ContDiff ℝ ∞ b) (hQ : ContDiff ℝ ∞ Q)
    (hs : 0 < ⟪b (p, z.1, z.2.1) z.2.2, z.2.2⟫_ℝ) :
    let k := graphHamiltonianK (fun w ↦ b (p, w))
    let m := graphHamiltonianM (fun w ↦ B (p, w))
    let U := highGraphChartTransport b B Q Ω δ (((p, τ, 0), 0, 0), z)
    U.1 - v * U.2 = fderiv ℝ (highGraphPullback k τ⁻¹ Q) z
      (torusRayVelocity k m Ω δ z v) := by
  intro k m U
  let s : (P × ℝ × ℝ) × TorusRayPhase E := ((p, τ, 0), z)
  let F := highGraphChartTest b Q
  let D := fderiv ℝ F s
  have hF := (contDiffAt_highGraphChartTest (s := s) hb hQ hz
    (by simpa only [s, zero_add] using hs) hτ.le).differentiableAt (by simp)
  let path (t : ℝ) : (P × ℝ × ℝ) × TorusRayPhase E :=
    ((p, (1 + t) * τ, 0), torusRayFiberScale (1 + t) z)
  have hpath0 : path 0 = s := by simp [path, s]
  have hpath : HasDerivAt path ((0, τ, 0), (0, 0, z.2.2)) 0 := by
    change HasDerivAt (fun t : ℝ ↦ ((p, (1 + t) * τ, (0 : ℝ)),
      z.1, z.2.1, (1 + t) • z.2.2)) _ 0
    have ht : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := (hasDerivAt_id 0).const_add 1
    simpa only [one_mul, one_smul] using
      HasDerivAt.prodMk
        (HasDerivAt.prodMk (hasDerivAt_const 0 p)
          (HasDerivAt.prodMk (ht.mul_const τ) (hasDerivAt_const 0 (0 : ℝ))))
        (HasDerivAt.prodMk (hasDerivAt_const 0 z.1)
          (HasDerivAt.prodMk (hasDerivAt_const 0 z.2.1) (ht.smul_const z.2.2)))
  have hEF : F ∘ path =ᶠ[𝓝 0] fun _ ↦ F s := by
    have hnear : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1 + t :=
      (continuous_const.add continuous_id).continuousAt (Ioi_mem_nhds (by norm_num))
    filter_upwards [hnear] with t ht
    have hpt : path t = highGraphChartDilation (1 + t) s := by
      simp only [path, highGraphChartDilation_apply, s, mul_zero]
    rw [Function.comp_apply, hpt]
    exact congrFun (highGraphChartTest_dilation b Q ht) s
  have hEuler : D ((0, τ, 0), (0, 0, z.2.2)) = 0 := by
    have hh := hF.hasFDerivAt
    rw [← hpath0] at hh
    simpa only [D, hpath0] using
      (hh.comp_hasDerivAt 0 hpath).unique ((hasDerivAt_const 0 (F s)).congr_of_eventuallyEq hEF)
  let J := inr ℝ (P × ℝ × ℝ) (TorusRayPhase E)
  have hJ : HasFDerivAt (fun u ↦ ((p, τ, (0 : ℝ)), u)) J z :=
    (hasFDerivAt_const z (c := (p, τ, (0 : ℝ)))).prodMk (hasFDerivAt_id (𝕜 := ℝ) z)
  have heq : (fun u ↦ F ((p, τ, 0), u)) =ᶠ[𝓝 z] highGraphPullback k τ⁻¹ Q := by
    filter_upwards [continuous_snd.snd.continuousAt (eventually_ne_nhds hz)] with u hu
    exact high_graph_chart_test_homogeneous b p Q hτ hu
  have hP : fderiv ℝ (highGraphPullback k τ⁻¹ Q) z = D.comp J := by
    rw [← heq.fderiv_eq]
    exact (hF.hasFDerivAt.comp z hJ).fderiv
  have hk : highGraphChartLength b p 0 = k := by
    funext u
    simp only [highGraphChartLength, graphHamiltonianK, k, zero_add]
  let W := torusRayVelocity k m Ω δ z v
  let G := highGraphHamilton k z
  let V := (torusAngularVelocity Ω z.1, 0, 0) + highGraphHamilton m z
  have hW : W = G - v • V + (0, 0, (δ * v) • z.2.2) := by
    rw [show W = torusRayVelocity k m Ω δ z v from rfl, torusRayVelocity_apply]
    simp [G, V, highGraphHamilton, sub_eq_add_neg, neg_smul, add_assoc]
  have hvec : (((0, 0, 0), W) : (P × ℝ × ℝ) × TorusRayPhase E) =
      ((0, 0, 0), G) - v • (((0, δ * τ, 0), V) : (P × ℝ × ℝ) × TorusRayPhase E) +
        (δ * v) • (((0, τ, 0), (0, 0, z.2.2)) : (P × ℝ × ℝ) × TorusRayPhase E) := by
    rw [hW]
    simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.mk_sub_mk, smul_zero, zero_sub,
      sub_zero, add_zero]
    have hscale : -(v • (δ * τ)) + (δ * v) • τ = 0 := by
      simp only [smul_eq_mul]
      ring
    rw [hscale]
  rw [hP, comp_apply]
  change D (0, highGraphHamilton (highGraphChartLength b p 0) z) -
    v * D ((0, (δ + 0) * τ, 0), V) = D ((0, 0, 0), W)
  rw [hk, add_zero, hvec, map_add, map_sub, map_smul, map_smul, hEuler]
  simp only [smul_eq_mul, mul_zero, add_zero, G, Prod.mk_zero_zero]

end TorusCounterpart


section PhysicalTime

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Chain rule for the normalized test along physical slow time at fixed
covector. The only extra scale coefficient beyond the exponential law for
`H` is `N'/N`. A fixed covector normalization does not affect that rate. -/
theorem hasDerivAt_high_graph_chart_test_slow_time
    {b : P × (TorusPhase × E) → E →L[ℝ] E} {Q : ResolvedRayPhase E → ℝ}
    {H N : ℝ → ℝ} {p : ℝ → P} {phase : ℝ → TorusPhase}
    {a δ n' R e : ℝ} {pd : P} {Ω : ℝ × ℝ} {y ξ : E}
    (hHpos : 0 < H a) (hNpos : 0 < N a) (hR : 0 < R)
    (hH : HasDerivAt H (-δ * H a) a) (hN : HasDerivAt N n' a)
    (hp : HasDerivAt p pd a)
    (hphase : HasDerivAt phase (torusAngularVelocity Ω (phase a)) a)
    (hb : ContDiff ℝ ∞ b) (hQ : ContDiff ℝ ∞ Q) (hξ : ξ ≠ 0)
    (hmetric : 0 < e + ⟪b (p a, phase a, y) ξ, ξ⟫_ℝ) :
    let τ := N a / H a / R
    HasDerivAt (fun t ↦ highGraphChartTest b Q ((p t, N t / H t / R, e), phase t, y, ξ))
      (fderiv ℝ (highGraphChartTest b Q) ((p a, τ, e), phase a, y, ξ)
        ((pd, (δ + n' / N a) * τ, 0), torusAngularVelocity Ω (phase a), 0, 0)) a := by
  intro τ
  have hτ : HasDerivAt (fun t ↦ N t / H t / R) ((δ + n' / N a) * τ) a := by
    convert (hN.div hH hHpos.ne').div_const R using 1
    dsimp only [τ]
    field_simp
    ring
  have ht : HasDerivAt
      (fun t ↦ ((p t, N t / H t / R, e), phase t, y, ξ))
      ((pd, (δ + n' / N a) * τ, 0), torusAngularVelocity Ω (phase a), 0, 0) a :=
    HasDerivAt.prodMk (HasDerivAt.prodMk hp (HasDerivAt.prodMk hτ (hasDerivAt_const a e)))
      (HasDerivAt.prodMk hphase (HasDerivAt.prodMk (hasDerivAt_const a y) (hasDerivAt_const a ξ)))
  exact ((contDiffAt_highGraphChartTest hb hQ hξ hmetric
    (div_nonneg (div_nonneg hNpos.le hHpos.le) hR.le)).differentiableAt (by simp)
    ).hasFDerivAt.comp_hasDerivAt a ht

end PhysicalTime


section MixedDerivatives

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Evaluating the rescaled jet on base and fiber vectors multiplies a mixed
physical derivative by exactly one reference frequency for each fiber slot. -/
theorem high_graph_iteratedFDeriv_mixed_weight
    {F : TorusRayPhase E → Y} {R : ℝ} {z : TorusRayPhase E} {j : ℕ}
    (hF : ContDiffAt ℝ j F (torusRayFiberScale R z))
    (w : Fin j → TorusRayPhase E) (fiber : Fin j → Bool)
    (hw : ∀ i, if fiber i then (w i).1 = 0 ∧ (w i).2.1 = 0 else (w i).2.2 = 0) :
    iteratedFDeriv ℝ j (F ∘ torusRayFiberScale R) z w =
      (∏ i, if fiber i then R else 1) •
        iteratedFDeriv ℝ j F (torusRayFiberScale R z) w := by
  let D := torusRayFiberScale (E := E) R
  obtain ⟨U, hU, hx, hf'⟩ := hF.contDiffOn' le_rfl (by simp)
  have hf : ContDiffOn ℝ j F U :=
    hf'.mono (fun x hx' ↦ ⟨mem_insert_of_mem _ (mem_univ x), hx'⟩)
  have hpre : IsOpen (D ⁻¹' U) := hU.preimage D.continuous
  have hcomp : ContDiffAt ℝ j (F ∘ D) z := hF.comp z D.contDiff.contDiffAt
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hpre.uniqueDiffOn hcomp
      (show z ∈ D ⁻¹' U from hx),
    D.iteratedFDerivWithin_comp_right hf hU.uniqueDiffOn hpre.uniqueDiffOn hx le_rfl,
    iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn hF hx,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hvec : (fun i ↦ D (w i)) = fun i ↦ (if fiber i then R else 1) • w i := by
    funext i
    specialize hw i
    cases hi : fiber i with
    | false =>
      simp only [hi, Bool.false_eq_true, ite_false] at hw ⊢
      rw [one_smul, show D (w i) = ((w i).1, (w i).2.1, R • (w i).2.2) from rfl]
      exact Prod.ext rfl (Prod.ext rfl (by rw [hw, smul_zero]))
    | true =>
      simp only [hi, ite_true] at hw ⊢
      change ((w i).1, (w i).2.1, R • (w i).2.2) =
        (R • (w i).1, R • (w i).2.1, R • (w i).2.2)
      rw [hw.1, hw.2, smul_zero, smul_zero]
  rw [hvec]
  exact (iteratedFDeriv ℝ j F (D z)).toMultilinearMap.map_smul_univ _ _

end MixedDerivatives


section CompactCounterpart

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The homogeneous derivatives evaluate the full ambient differential of
the compact test on the compact ray field, even at reciprocal magnitude
zero. The normal component vanishes there by the field formula. -/
theorem high_graph_chart_transport_eq_compact_ray
    {b : P × (TorusPhase × E) → E →L[ℝ] E} {B : P × (TorusPhase × E) → E}
    {Q : ResolvedRayPhase E → ℝ} (Ω : ℝ × ℝ) (δ v : ℝ) (p : P)
    (hb : ContDiff ℝ ∞ b) (hB : ContDiff ℝ ∞ B) (hQ : ContDiff ℝ ∞ Q)
    {q : ResolvedRayPhase E} (hr : 0 < q.2.2.1) (hu : ‖q.2.2.2‖ = 1)
    (hs : 0 < ⟪b (p, q.1, q.2.1) q.2.2.2, q.2.2.2⟫_ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    let k := graphHamiltonianK (fun w ↦ b (p, w))
    let m := graphHamiltonianM (fun w ↦ B (p, w))
    let z := resolvedRayBlowDown q
    let U := highGraphChartTransport b B Q Ω δ (((p, τ, 0), 0, 0), z)
    let C : ResolvedRayPhase E := (q.1, q.2.1, k z / (τ + k z), q.2.2.2)
    U.1 - v * U.2 = fderiv ℝ Q C (highCompactRayVelocity k m Ω δ C v) := by
  intro k m z U C
  let b₀ := fun w : TorusPhase × E ↦ b (p, w)
  let B₀ := fun w : TorusPhase × E ↦ B (p, w)
  have hb₀ : ContDiff ℝ ∞ b₀ := hb.comp (contDiff_const.prodMk contDiff_id)
  have hB₀ : ContDiff ℝ ∞ B₀ := hB.comp (contDiff_const.prodMk contDiff_id)
  have hz : z.2.2 ≠ 0 :=
    norm_ne_zero_iff.mp ((norm_resolved_rayBlowDown q hr.le hu).trans_ne hr.ne')
  have hsz : 0 < ⟪b (p, z.1, z.2.1) z.2.2, z.2.2⟫_ℝ := by
    change 0 < ⟪b (p, q.1, q.2.1) (q.2.2.1 • q.2.2.2), q.2.2.1 • q.2.2.2⟫_ℝ
    rw [map_smul, real_inner_smul_left, real_inner_smul_right]
    exact mul_pos hr (mul_pos hr hs)
  have hkq : 0 < k (resolvedRayUnit q) := graph_hamiltonianK_pos hs
  have hkz : 0 < k z := graph_hamiltonianK_pos hsz
  have hkd : DifferentiableAt ℝ k (resolvedRayUnit q) :=
    (contDiffAt_graph_hamiltonianK (q := resolvedRayUnit q) hb₀.contDiffAt hs).differentiableAt (by simp)
  have hmd : DifferentiableAt ℝ m (resolvedRayUnit q) :=
    (contDiffAt_graph_hamiltonianM (q := resolvedRayUnit q) hB₀.contDiffAt).differentiableAt (by simp)
  let L (t : ℝ) : ℝ :=
    let u := highGraphChartTransport b B Q Ω δ (((p, t, 0), 0, 0), z)
    u.1 - v * u.2
  let Ct (t : ℝ) : ResolvedRayPhase E := (q.1, q.2.1, k z / (t + k z), q.2.2.2)
  let M (t : ℝ) : ℝ := fderiv ℝ Q (Ct t) (highCompactRayVelocity k m Ω δ (Ct t) v)
  change L τ = M τ
  have hfinite (t : ℝ) (ht : 0 < t) : L t = M t := by
    have hT := high_graph_chart_transport_homogeneous Ω δ v p ht hz hb hQ hsz (B := B)
    have hP := high_graph_fderiv_pullback Ω δ v (inv_pos.mpr ht) hr hu
      (graph_hamiltonianK_pos_homogeneous b₀) (graph_hamiltonianM_pos_homogeneous B₀)
      hkd hmd hkq (hQ.differentiable (by simp))
    have hC : highCompactOfResolved k (q.1, q.2.1, t⁻¹ * q.2.2.1, q.2.2.2) = Ct t := by
      have hmag : resolvedRayMagnitude k (q.1, q.2.1, t⁻¹ * q.2.2.1, q.2.2.2) =
          t⁻¹ * k z := by
        have hz' : resolvedRayMagnitude k q = k z :=
          resolved_rayMagnitude_eq_blowDown (graph_hamiltonianK_pos_homogeneous b₀) q hr
        rw [← hz']
        change (t⁻¹ * q.2.2.1) * k (resolvedRayUnit q) =
          t⁻¹ * (q.2.2.1 * k (resolvedRayUnit q))
        rw [mul_assoc]
      change (q.1, q.2.1, _ / (1 + _), q.2.2.2) = Ct t
      rw [hmag, show 1 + t⁻¹ * k z = t⁻¹ * (t + k z) by
        rw [mul_add, inv_mul_cancel₀ ht.ne'], mul_div_mul_left _ _ (inv_ne_zero ht.ne')]
    rw [hC] at hP
    exact hT.trans hP
  rcases hτ.eq_or_lt with heq | hτ
  · subst τ
    let J (t : ℝ) : ((P × ℝ × ℝ) × P × ℝ) × TorusRayPhase E := (((p, t, 0), 0, 0), z)
    have hJ : Continuous J :=
      (((continuous_const.prodMk (continuous_id.prodMk continuous_const)).prodMk
        continuous_const).prodMk continuous_const)
    have hU : ContinuousAt (highGraphChartTransport b B Q Ω δ ∘ J) 0 :=
      (contDiffAt_highGraphChartTransport (n := 0) (s := J 0)
        (hb.of_le (by simp)) (hB.of_le (by simp)) (hQ.of_le (by simp)) hz (by simpa only [J, zero_add] using hsz) (le_refl 0)).continuousAt.comp
        (hJ.continuousAt (x := (0 : ℝ)))
    have hL : ContinuousAt L 0 := hU.fst.sub (continuousAt_const.mul hU.snd)
    have hR : ContinuousAt (fun t : ℝ ↦ k z / (t + k z)) 0 :=
      continuousAt_const.div (continuous_id.continuousAt.add continuousAt_const)
        (by simpa only [id_eq, zero_add] using hkz.ne')
    have hCt : ContinuousAt Ct 0 :=
      continuousAt_const.prodMk (continuousAt_const.prodMk (hR.prodMk continuousAt_const))
    let W := highCompactRayVelocity k m Ω δ (Ct 0) v
    let e := resolvedRayError k m Ω (Ct 0)
    have hW (t : ℝ) : highCompactRayVelocity k m Ω δ (Ct t) v =
        (W.1, W.2.1, (k z / (t + k z)) * (1 - k z / (t + k z)) * (δ + e) * v, W.2.2.2) := rfl
    have hc : ContinuousAt (fun t ↦ highCompactRayVelocity k m Ω δ (Ct t) v) 0 := by
      simp only [hW]
      exact continuousAt_const.prodMk (continuousAt_const.prodMk
        (((hR.mul (continuousAt_const.sub hR)).mul continuousAt_const).mul
          continuousAt_const |>.prodMk continuousAt_const))
    have hM : ContinuousAt M 0 :=
      ((hQ.continuous_fderiv (by simp)).continuousAt.comp hCt).clm_apply hc
    have hm : L =ᶠ[𝓝[Ioi (0 : ℝ)] 0] M :=
      Filter.mem_of_superset self_mem_nhdsWithin fun t ht ↦ hfinite t ht
    exact tendsto_nhds_unique_of_eventuallyEq
      (hL.continuousWithinAt : ContinuousWithinAt L (Ioi 0) 0) hM.continuousWithinAt hm
  · exact hfinite τ hτ

end CompactCounterpart


section WeakCoefficient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a fixed graph metric the material logarithmic rate of the regularized
dispersion differs from the negative torus rate by exactly the inverse
inhomogeneous metric square times the torus rate. The direction here is
time plus the drift Hamiltonian, with the covector held in physical units. -/
theorem high_graph_inhomogeneous_log_rate_error
    {k m : TorusRayPhase E → ℝ} (Ω : ℝ × ℝ) {z : TorusRayPhase E}
    (hk : DifferentiableAt ℝ k z) (hp : 0 < k z) :
    let r₁ := fderiv ℝ (fun u ↦ Real.log (Real.sqrt (1 + k u ^ 2))) z
      ((torusAngularVelocity Ω z.1, 0, 0) + highGraphHamilton m z)
    |r₁ + torusRayError k m Ω z| =
      |torusRayError k m Ω z| / (1 + k z ^ 2) := by
  intro r₁
  let W : TorusRayPhase E := (torusAngularVelocity Ω z.1, 0, 0) + highGraphHamilton m z
  have hpos : 0 < 1 + k z ^ 2 := by positivity
  have hroot := Real.sqrt_pos.2 hpos
  have hsq : DifferentiableAt ℝ (fun u ↦ k u ^ 2) z := hk.pow 2
  have hdiff := ((hsq.const_add 1).hasFDerivAt.sqrt hpos.ne').log hroot.ne'
  have hcontract := DFunLike.congr_fun hdiff.fderiv W
  have hW : fderiv ℝ k z W = -(torusRayBracket k m z - torusRayTimeDeriv k Ω z) := by
    have hsplit : W = (torusAngularVelocity Ω z.1, 0, 0) +
        ((0, torusRayFiberGrad m z, 0) - (0, 0, torusRayBaseGrad m z)) := by
      simp only [W, highGraphHamilton, Prod.mk_sub_mk, sub_zero, zero_sub]
    rw [hsplit]
    rw [map_add, map_sub, ← torus_ray_inner_baseGrad, ← torus_ray_inner_fiberGrad]
    unfold torusRayBracket torusRayTimeDeriv
    rw [real_inner_comm (torusRayBaseGrad k z) (torusRayFiberGrad m z),
      real_inner_comm (torusRayFiberGrad k z) (torusRayBaseGrad m z)]
    ring
  have hr : r₁ = -(torusRayError k m Ω z) * (k z ^ 2 / (1 + k z ^ 2)) := by
    change fderiv ℝ (fun u ↦ Real.log (Real.sqrt (1 + k u ^ 2))) z W = _
    rw [hcontract, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      fderiv_const_add, fderiv_fun_pow 2 hk, smul_apply, smul_eq_mul, hW, torusRayError]
    norm_num
    let K := Real.sqrt (1 + k z ^ 2)
    change K⁻¹ * (K⁻¹ * (1 / 2) *
      (2 * k z * (torusRayTimeDeriv k Ω z - torusRayBracket k m z))) =
      -((torusRayBracket k m z - torusRayTimeDeriv k Ω z) / k z *
        (k z ^ 2 / (1 + k z ^ 2)))
    have hsqK : K ^ 2 = 1 + k z ^ 2 := Real.sq_sqrt hpos.le
    have hK : K ≠ 0 := hroot.ne'
    rw [← hsqK]
    field_simp
    ring
  rw [hr, show ∀ x y : ℝ, 0 ≤ y → -x * (y / (1 + y)) + x = x / (1 + y) by
    intro x y hy
    have hn : 1 + y ≠ 0 := (add_pos_of_pos_of_nonneg zero_lt_one hy).ne'
    field_simp
    ring]
  · rw [abs_div, abs_of_pos hpos]
  · exact sq_nonneg _

end WeakCoefficient


/-- A fixed positive homogeneous band and an upper bound for the metric on
unit directions give compact bounds for the reciprocal radius. They also
make the normalized physical dispersion correction uniformly small. -/
theorem high_graph_inverse_scale_bounds {R σ η K M : ℝ}
    (hR : 0 < R) (hσ : 0 < σ) (hη : 0 < η)
    (hK : K ≤ M) (hband : η ≤ σ * R * K) :
    (σ * R)⁻¹ ≤ M / η ∧ R⁻¹ ^ 2 ≤ σ ^ 2 * (M / η) ^ 2 := by
  have hσR := mul_pos hσ hR
  have hτ : (σ * R)⁻¹ ≤ M / η := by
    rw [inv_eq_one_div, div_le_div_iff₀ hσR hη, one_mul]
    exact hband.trans ((mul_le_mul_of_nonneg_left hK hσR.le).trans_eq (mul_comm _ _))
  refine ⟨hτ, ?_⟩
  have h : R⁻¹ ≤ σ * (M / η) := by
    have h' := mul_le_mul_of_nonneg_left hτ hσ.le
    rwa [mul_inv_rev, ← mul_assoc, mul_comm σ R⁻¹, mul_assoc, mul_inv_cancel₀ hσ.ne', mul_one] at h'
  rw [← mul_pow]
  exact (sq_le_sq₀ (inv_nonneg.mpr hR.le) ((inv_nonneg.mpr hR.le).trans h)).2 h


/-- On a fixed positive relative band, the actual chart parameters approach
the homogeneous ones uniformly. The physical inverse-square parameter is
deduced from the high-band condition, and the scale-rate error is separate
from convergence of the graph and its time correction. -/
theorem high_graph_chart_parameters_tendsto_uniformly
    {P ι I : Type*} [NormedAddCommGroup P] {L : Filter ι}
    {A : ι → Set I} {R σ K rate : ι → I → ℝ} {η M : ℝ}
    {p p₀ pd : ι → I → P} (hη : 0 < η)
    (hband : ∀ᶠ t in L, ∀ i ∈ A t, 0 < R t i ∧ 0 < σ t i ∧ K t i ≤ M ∧
      η ≤ σ t i * R t i * K t i)
    (hσ : ∀ ε > (0 : ℝ), ∀ᶠ t in L, ∀ i ∈ A t, σ t i < ε)
    (hp : ∀ ε > (0 : ℝ), ∀ᶠ t in L, ∀ i ∈ A t, dist (p t i) (p₀ t i) < ε)
    (hpd : ∀ ε > (0 : ℝ), ∀ᶠ t in L, ∀ i ∈ A t, ‖pd t i‖ < ε)
    (hrate : ∀ ε > (0 : ℝ), ∀ᶠ t in L, ∀ i ∈ A t, |rate t i| < ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in L, ∀ i ∈ A t,
      dist (((p t i, (σ t i * R t i)⁻¹, (R t i)⁻¹ ^ 2), pd t i, rate t i))
        (((p₀ t i, (σ t i * R t i)⁻¹, 0), 0, 0)) < ε := by
  let C := (M / η) ^ 2
  have ht : Tendsto (fun s : ℝ ↦ s ^ 2 * C) (𝓝 0) (𝓝 0) := by
    have h : ContinuousAt (fun s : ℝ ↦ s ^ 2 * C) 0 :=
      (continuous_id.pow 2 |>.mul continuous_const).continuousAt
    change Tendsto _ _ (𝓝 ((0 : ℝ) ^ 2 * C)) at h
    simpa only [zero_pow (by decide : 2 ≠ 0), zero_mul] using h
  have hnear : ∀ᶠ s : ℝ in 𝓝 0, s ^ 2 * C < ε := ht (Iio_mem_nhds hε)
  obtain ⟨d, hd, hdb⟩ := Metric.mem_nhds_iff.mp hnear
  filter_upwards [hband, hσ d hd, hp ε hε, hpd ε hε, hrate ε hε] with t hbt hst hpt hpdt hrt
  intro i hi
  obtain ⟨hRi, hsi, hKi, hbi⟩ := hbt i hi
  have hinv := (high_graph_inverse_scale_bounds hRi hsi hη hKi hbi).2
  have hσbound : σ t i ∈ Metric.ball 0 d := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hsi]
    exact hst i hi
  have herr := hinv.trans_lt (hdb hσbound)
  simp only [Prod.dist_eq, dist_self, dist_zero_right, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg ((R t i)⁻¹)), max_lt_iff]
  exact ⟨⟨hpt i hi, hε, herr⟩, hpdt i hi, hrt i hi⟩


/-- The physical trial metric acting on Euclidean covectors. -/
@[expose] noncomputable def highGraphSpatialMetric (ψ : ℝ × Space → ℝ)
    (a : ℝ) (y : Space) : Space →L[ℝ] Space :=
  Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)
    (Matrix.of fun i j ↦ graphTrialSpatialMatrix ψ i j (a, y))

/-- Late graph ellipticity in the metric representation used by the
inhomogeneous dispersion and by the normalized transport chart. -/
theorem high_graph_spatial_metric_elliptic
    {ψ : ℝ × Space → ℝ} {a₀ R G wMin : ℝ} (hR : 0 ≤ R) (hG : 0 ≤ G)
    (hwMin : 0 < wMin)
    (hψ : ∀ s ∈ Ioi a₀, ∀ y : Space, DifferentiableAt ℝ ψ (s, y))
    (hrad : ∀ s ∈ Ioi a₀, ∀ y : Space, ‖y‖ ≤ R → 0 < physicalGraphRadicand ψ (s, y))
    (hg : ∀ s ∈ Ioi a₀, ∀ y : Space, ‖y‖ ≤ R → ‖gradient (fun u ↦ ψ (s, u)) y‖ ≤ G)
    (hgOutside : ∀ s ∈ Ioi a₀, ∀ y : Space, R < ‖y‖ →
      gradient (fun u ↦ ψ (s, u)) y = 0)
    (hw : ∀ s ∈ Ioi a₀, ∀ y : Space, wMin ≤ phaseGraphSlope 1 ψ (s, y)) :
    ∃ ell > 0, ∀ s ∈ Ioi a₀, ∀ y ξ : Space,
      ell * ‖ξ‖ ^ 2 ≤ ⟪highGraphSpatialMetric ψ s y ξ, ξ⟫_ℝ := by
  obtain ⟨ell, hEll, hquad⟩ := high_graph_quadratic_elliptic hR hG hwMin hψ hrad hg hgOutside hw
  refine ⟨ell, hEll, fun s hs y ξ ↦ (hquad s hs y ξ).trans_eq ?_⟩
  rw [real_inner_comm, highGraphSpatialMetric, Matrix.inner_toEuclideanCLM]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring


/-- The common replacement bound after multiplying by the test. The
damping constant cancels, and either sign convention has the same error. -/
theorem high_graph_weak_coefficient_replacement
    {A A₀ q q₀ e ell c Q : ℝ} (hEll : 0 < ell) (hq : ell ≤ q)
    (hq₀ : 0 < q₀) (he : 0 ≤ e) :
    |(A / (e + q) - 2 * c) * Q - (A₀ / q₀ - 2 * c) * Q| ≤
      |Q| * (|A - A₀| / ell + |A₀ / q₀| * ((e + |q - q₀|) / ell)) := by
  rw [← sub_mul, sub_sub_sub_cancel_right, abs_mul, mul_comm _ |Q|]
  exact mul_le_mul_of_nonneg_left
    (high_graph_log_rate_replace_metric hEll hq hq₀ he) (abs_nonneg Q)

end NLW
