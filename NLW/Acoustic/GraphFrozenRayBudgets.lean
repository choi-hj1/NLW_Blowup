module

public import NLW.Acoustic.GraphTrialFrozenBase
public import NLW.Acoustic.GraphHighTransportParameters
public import NLW.Scalar.OuterGraphRayEquations
public import NLW.Scalar.SingleBandExclusion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import NLW.Radial.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Frozen seed ray estimates

We separate the chart algebra and scale arithmetic from the uniform sign and
jet estimates of the constructed seed. In particular, the chirp contributes
a radial derivative of the translated angle before the factor `ε / 2` is
applied; small amplitude alone does not give small radial derivatives.

The geometry of the paths needs three further facts, which are not proved in this module:
* The outer comparison for `P,F` must supply the amplitude bound
  `frozenOuterSeedAmplitude`, the signed and differentiated gap-jet bounds
  `frozenOuterSeedGapJets` (with round distances to separated centers), and
  the coefficient bounds in `GraphPositiveRayPacketSegment.hcoeff` and
  `hCgrowth`, including the upper bound at launch. The slow exterior sign
  is not a consequence of the size of the damped correction.
* The radial reference and damped interior comparison must give the core
  null-derivative bound and the first-jet two-sided outer physical quotient
  in `GraphNullExcursionGeometry`, plus the uniform core clock bound.
  The outer clock estimate below is only one part of that package.
* To build `rayPathRegionalEstimates` one needs the canonical covector
  change along absolutely continuous paths (including round connection
  terms), core error estimates relative to the radial frame, and the
  differentiated cosine and cutoff estimates on the overlap. The overlap
  theorem here bounds the primitive mismatch, not those differentiated
  quantities. It uses the radial matching identity of `SeedPhysicalChartMatch`
  and a pointwise bound on the translated, damped `F`.
-/

public section

open Filter Set
open scoped Topology RealInnerProductSpace

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Profile" => ℝ × ℝ × Space
local notation "Seed" => Angles × ℝ × Space

/-- Outer chart of the centered frozen graph, before the similarity change. -/
@[expose] noncomputable def graphTrialFrozenOuterProfile (K ε : ℝ) (Ω θ : Angles)
    (H d Gb : ℝ → ℝ) (P F : Seed → ℝ) : Profile → ℝ :=
  seedOuterGraph K ε Ω (fun a ↦ a • (ε⁻¹ • Ω) + θ) H d Gb
    (fun q ↦ P (q.1 • (ε⁻¹ • Ω) + θ, q.2)) F

/-- In Section 7.3, the outer graph on the matching annulus is a chart germ of the frozen base, not
 merely a pointwise fit of its coefficients. -/
theorem graphTrialFrozenBase_slice_eventuallyEq_outer_on_overlap
    {α L K ε : ℝ} (hα : 0 < α) (hL : 0 < L) (hK : 0 < K)
    (hscale : α * L * K ≤ 1 / 2) (Ω θ : Angles) (H d Gb : ℝ → ℝ)
    (gb : Space → ℝ) (P F : Seed → ℝ) {a : ℝ} {x : Space}
    (hGb : ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ ang : UnitSphere,
      gb (Real.sinh (radialXi α L κ) • (ang : Space)) = radialXi α L κ + α * Gb κ)
    (hx : (nullPlaneCoords (α * L) 1 ‖x‖).2 ∈ Ioo (K / 2) (2 * K)) :
    graphTrialBallSlowSlice (ε⁻¹ • Ω) θ (graphTrialFrozenBase α L K ε Ω H d Gb gb P F)
      =ᶠ[𝓝 (a, x)] outerSimilarityGraph α L (graphTrialFrozenOuterProfile K ε Ω θ H d Gb P F) := by
  rw [graphTrialFrozenBase_slice]
  exact (seed_similarity_graph_eventuallyEq_on_overlap hx fun z hz ↦
    seed_similarity_graph_eq_on_overlap hα hL hK hscale Ω _ H d Gb gb _ F hGb hz).2

/-- The differential of the translated and damped correction in the seed's
radial chart. `D` differentiates `F` in its own (unchirped) arguments. -/
theorem hasDerivAt_frozen_seed_radial_correction
    {ε κ H' d' : ℝ} {Ω θ : Angles} {H d : ℝ → ℝ} {F : Seed → ℝ} {y : Space}
    {D : Seed →L[ℝ] ℝ}
    (hH : HasDerivAt H H' κ) (hd : HasDerivAt d d' κ) (hd₀ : d κ ≠ 0)
    (hF : HasFDerivAt F D (θ + (H κ / ε) • Ω, κ, y)) :
    HasDerivAt (fun u ↦ (ε / 2) * ((d u)⁻¹ * F (θ + (H u / ε) • Ω, u, y)))
      ((ε / 2) * (-(d' / (d κ) ^ 2) * F (θ + (H κ / ε) • Ω, κ, y) +
        (d κ)⁻¹ * D ((H' / ε) • Ω, 1, 0))) κ := by
  have hchart : HasDerivAt (fun u ↦ (θ + (H u / ε) • Ω, u, y))
      ((H' / ε) • Ω, 1, 0) κ :=
    by
      have h := (((hH.div_const ε).smul_const Ω).const_add θ).prodMk
        ((hasDerivAt_id' κ).prodMk (hasDerivAt_const κ y))
      simpa using HasFDerivAt.hasDerivAt h
  have hf := hF.comp_hasDerivAt κ hchart
  have hi : HasDerivAt (fun u ↦ (d u)⁻¹) (-(d' / (d κ) ^ 2)) κ := by
    simpa only [neg_div, Pi.inv_def] using hd.inv hd₀
  exact (hi.mul (show HasDerivAt (fun u ↦ F (θ + (H u / ε) • Ω, u, y))
    (D ((H' / ε) • Ω, 1, 0)) κ from hf)).const_mul (ε / 2)

/-- The overlap position mismatch used in the signed primitive estimate.
The untranslated radial background cancels identically once the nonradial
background has been tapered off. -/
theorem frozen_outer_overlap_mismatch_le {α K ε a κ e₀ : ℝ} {Ω θ : Angles}
    {H d Gb : ℝ → ℝ} {P F : Seed → ℝ} {y : Space}
    (hK : 0 < K) (hκ : K / 2 ≤ κ)
    (hF : |(α * ε / 2) * ((d κ)⁻¹ *
      F (a • (ε⁻¹ • Ω) + θ + (H κ / ε) • Ω, κ, y))| ≤ e₀) :
    |(-2 * α * Gb κ) - (-2 * α * graphTrialFrozenOuterProfile K ε Ω θ H d Gb P F
      (a, κ, y))| ≤ 2 * e₀ := by
  simp only [graphTrialFrozenOuterProfile, seedOuterGraph,
    acousticRamp_eq_one (by linarith only [hK] : K / 4 < K / 2) hκ,
    sub_self, zero_mul, add_zero]
  rw [show (-2 * α * Gb κ) - (-2 * α * (Gb κ + _)) =
    2 * ((α * ε / 2) * ((d κ)⁻¹ *
      F (a • (ε⁻¹ • Ω) + θ + (H κ / ε) • Ω, κ, y))) by ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left hF (by norm_num)

/-- The overlap budget for the actual centered Cartesian base. The quantity
subtracted from `2(log(1+‖x‖) - ψ)` is the radial reference expressed in
the seed overlap coordinate. -/
theorem graphTrialFrozenBase_overlap_primitive_error
    {α L K ε e₀ a : ℝ} (hα : 0 < α) (hL : 0 < L) (hK : 0 < K)
    (hscale : α * L * K ≤ 1 / 2) (Ω θ : Angles) (H d Gb : ℝ → ℝ)
    (gb : Space → ℝ) (P F : Seed → ℝ) {x : Space}
    (hGb : ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ ang : UnitSphere,
      gb (Real.sinh (radialXi α L κ) • (ang : Space)) = radialXi α L κ + α * Gb κ) :
    let κ := (nullPlaneCoords (α * L) 1 ‖x‖).2
    let ψ := graphTrialBallSlowSlice (ε⁻¹ • Ω) θ (graphTrialFrozenBase α L K ε Ω H d Gb gb P F)
    κ ∈ Ioo (K / 2) (2 * K) →
    |(α * ε / 2) * ((d κ)⁻¹ *
      F (a • (ε⁻¹ • Ω) + θ + (H κ / ε) • Ω, κ, (sphereNormalize x : Space)))| ≤ e₀ →
    |(-2 * α * Gb κ) - 2 * (Real.log (1 + ‖x‖) - ψ (a, x))| ≤ 2 * e₀ := by
  intro κ ψ hx hF
  have he := (graphTrialFrozenBase_slice_eventuallyEq_outer_on_overlap (ε := ε) hα hL hK hscale
    Ω θ H d Gb gb P F (a := a) hGb hx).eq_of_nhds
  change ψ (a, x) = _ at he
  rw [he, outerSimilarityGraph]
  change |(-2 * α * Gb κ) - 2 * (Real.log (1 + ‖x‖) -
    (α * graphTrialFrozenOuterProfile K ε Ω θ H d Gb P F (a, κ, (sphereNormalize x : Space)) +
    Real.log (1 + ‖x‖)))| ≤ _
  rw [show ∀ log g : ℝ, 2 * (log - (α * g + log)) = -2 * α * g by intros; ring]
  exact frozen_outer_overlap_mismatch_le hK hx.1.le hF

/-- The radial velocity budget on the outer chart follows from the fiber
Hamiltonian and the first-order estimate on the radial drift. -/
theorem abs_outer_ray_radial_velocity_error_le {α b C v B : ℝ} {U : Space}
    {p : ℝ × Space} (hα : 0 < α) (hk : 0 < rayFiberK α b C U p)
    (hb : |b - 1| ≤ B * α) (hv : |v| ≤ 2) (hC : 0 ≤ C) :
    let n := rayFiberRho α b U p / rayFiberK α b C U p
    |fderiv ℝ (rayFiberHamiltonian α b C v U) p (1, 0) + v - n| ≤ 3 * B * α := by
  intro n
  rw [(ray_motion (v := v) hα hk).1]
  change |(2 - b) * n - v * b + v - n| ≤ _
  have hn : |n| ≤ 1 := by
    change |rayFiberRho α b U p / rayFiberK α b C U p| ≤ 1
    rw [abs_div, abs_of_pos hk, div_le_one hk, rayFiberK]
    exact (Real.le_sqrt (abs_nonneg _) (add_nonneg (sq_nonneg _) (mul_nonneg hC (sq_nonneg _)))).2
      (by rw [sq_abs]; exact le_add_of_nonneg_right (mul_nonneg hC (sq_nonneg _)))
  rw [show (2 - b) * n - v * b + v - n = -(b - 1) * (n + v) by ring, abs_mul, abs_neg]
  have hsum := (abs_add_le n v).trans (add_le_add hn hv)
  calc
    _ ≤ (B * α) * (1 + 2) := mul_le_mul hb hsum (abs_nonneg _) ((abs_nonneg _).trans hb)
    _ = _ := by ring

/-- An exponentially small scale supplies the `√α` versus `ε²` comparison
in the packet force estimates, with any fixed positive reserve. -/
theorem eventually_packet_sqrt_scale_lt {c q C b : ℝ} (hc : 0 < c) (hq : 0 < q)
    (hb : 0 < b) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, C * √(Real.exp (-c / ε ^ q)) < b * ε ^ 2 := by
  have hs := eventually_inv_pow_mul_exp_neg_div_rpow_le_pow 3 0 (C / b)
    (half_pos hc) hq
  have hlt : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 :=
    nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
  filter_upwards [hs, eventually_mem_nhdsWithin, hlt] with ε hε hpos h₁
  have hp : 0 < ε := hpos
  simp only [pow_zero, mul_one] at hε
  have hroot : √(Real.exp (-c / ε ^ q)) = Real.exp (-(c / 2) / ε ^ q) := by
    have heq : Real.exp (-c / ε ^ q) = (Real.exp (-(c / 2) / ε ^ q)) ^ 2 := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [heq, Real.sqrt_sq (Real.exp_pos _).le]
  rw [hroot]
  have hm := mul_le_mul_of_nonneg_right (le_abs_self (C / b)) (Real.exp_pos (-(c / 2) / ε ^ q)).le
  have hle := hm.trans hε
  have ht := mul_le_mul_of_nonneg_left hle hb.le
  have he : b * (C / b * Real.exp (-(c / 2) / ε ^ q)) =
      C * Real.exp (-(c / 2) / ε ^ q) := by field_simp
  rw [he] at ht
  have hh := mul_lt_mul_of_pos_right h₁ (mul_pos hb (sq_pos_of_pos hp))
  exact lt_of_le_of_lt ht (by linarith only [hh])

/-- Bounds on the unshifted outer inputs, sufficient for a uniform bound on
`a + log T` in the outer chart. They are imposed on the arguments of `P` and
`F`, not on physical rays. The two angle arguments can be different. -/
@[expose] def frozenOuterSeedAmplitude (K : ℝ) (d Gb : ℝ → ℝ)
    (P F : Seed → ℝ) (BG BP BF : ℝ) : Prop :=
  ∀ κ ∈ Icc (-(1 / 8 : ℝ)) K, ∀ θ φ : Angles, ∀ y : UnitSphere,
    |Gb κ| ≤ BG ∧ |(1 - acousticRamp (K / 4) (K / 2) κ) * P (θ, κ, (y : Space))| ≤ BP ∧
    |(d κ)⁻¹ * F (φ, κ, (y : Space))| ≤ BF

/-- Control of the clock in the outer chart, as in (7.9) near the cone. The bound does not lose a
power of `ε` under the time translation. -/
theorem abs_outer_frozen_clock_le {α L K ε BG BP BF : ℝ}
    {Ω θ : Angles} {H d Gb : ℝ → ℝ} {P F : Seed → ℝ} {z : ST}
    (hseed : frozenOuterSeedAmplitude K d Gb P F BG BP BF)
    (hz : (nullPlaneCoords (α * L) 1 ‖z.2‖).2 ∈ Icc (-(1 / 8 : ℝ)) K)
    (hx : ‖z.2‖ ≤ 2) :
    |outerSimilarityGraph α L (graphTrialFrozenOuterProfile K ε Ω θ H d Gb P F) z| ≤
      |α| * (BG + BP + |ε / 2| * BF) + 2 := by
  let κ := (nullPlaneCoords (α * L) 1 ‖z.2‖).2
  let ang := sphereNormalize z.2
  let s := z.1 • (ε⁻¹ • Ω) + θ
  obtain ⟨hG, hP, hF⟩ := hseed κ hz s (s + (H κ / ε) • Ω) ang
  have hlog₀ : 0 ≤ Real.log (1 + ‖z.2‖) := Real.log_nonneg (le_add_of_nonneg_right (norm_nonneg _))
  have hlog : |Real.log (1 + ‖z.2‖)| ≤ 2 := by
    rw [abs_of_nonneg hlog₀]
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + ‖z.2‖)
    linarith only [h, hx]
  let pp := (1 - acousticRamp (K / 4) (K / 2) κ) * P (s, κ, (ang : Space))
  let ff := (d κ)⁻¹ * F (s + (H κ / ε) • Ω, κ, (ang : Space))
  change |α * (Gb κ + pp + (ε / 2) * ff) + Real.log (1 + ‖z.2‖)| ≤ _
  refine (abs_add_le _ _).trans (add_le_add ?_ hlog)
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hG hP))
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hF (abs_nonneg _)))

/-- The core graph symbols at an unperturbed radial jet. Here `p` and `l` are the radial and angular
components `ζ_ρ` and `ζ_ω` of the covector in the coframe of Section 7.5. -/
theorem frozen_radial_core_reference_symbols {v p l : ℝ} (hW : 0 < 1 - v ^ 2) :
    let W := 1 - v ^ 2
    let q := W * p
    Real.sqrt ((q ^ 2 + W * l ^ 2) / W + (v * q) ^ 2 / W ^ 2) =
      Real.sqrt (p ^ 2 + l ^ 2) ∧ v * q / W = v * p := by
  dsimp only
  constructor
  · congr 1
    field_simp [hW.ne']
    ring
  · field_simp [hW.ne']

/-- Outer force sign in step 3 of the proof of Lemma 7.5. The reserve must bound the radial
derivative of the *coefficient error*, not just its size. The derivative is taken first at fixed
time and angle in the seed chart, then divided by `∂_κ r₊ = -α R`. -/
theorem frozen_outer_radial_force_le {α κ c ε R' E' : ℝ}
    {R C : ℝ → ℝ} (hα : 0 < α) (hR₀ : 0 < R κ)
    (hR : HasDerivAt R R' κ)
    (hE : HasDerivAt (fun u ↦ C u - (2 * R u)⁻¹) E' κ)
    (hsign : R' ≤ -(4 * c * ε ^ 2 * R κ ^ 3))
    (hreserve : -(c * ε ^ 2 * R κ) ≤ E') :
    deriv C κ / (-α * R κ) ≤ -(c * ε ^ 2 / α) := by
  have hne : 2 * R κ ≠ 0 := (mul_pos (by norm_num) hR₀).ne'
  have hI : HasDerivAt (fun u ↦ (2 * R u)⁻¹) (-(R' / (2 * R κ ^ 2))) κ := by
    have hi := (hasDerivAt_inv hne).comp κ (hR.const_mul 2)
    apply hi.congr_deriv
    field_simp [hR₀.ne']
  have hC : HasDerivAt C (E' + -(R' / (2 * R κ ^ 2))) κ := by
    have heq : (fun u ↦ C u - (2 * R u)⁻¹ + (2 * R u)⁻¹) = C :=
      funext fun u ↦ sub_add_cancel _ _
    rw [← heq]
    exact hE.add hI
  rw [hC.deriv, div_le_iff_of_neg (by nlinarith only [mul_pos hα hR₀] : -α * R κ < 0)]
  have hs : 2 * c * ε ^ 2 * R κ ≤ -(R' / (2 * R κ ^ 2)) := by
    rw [← neg_div, le_div_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos hR₀))]
    linarith only [hsign]
  have heq : -(c * ε ^ 2 / α) * (-α * R κ) = c * ε ^ 2 * R κ := by
    field_simp [hα.ne']
  rw [heq]
  linarith only [hs, hreserve]

/-- Radial jet conditions on `P,F` for packet gaps, expressed in the seed
coordinates. The first inequality is the negative radial slope from the
slow exterior comparison. The second controls the differentiated error in
replacing `C` by `1/(2R)`. Neither inequality involves a ray. -/
@[expose] def frozenOuterSeedGapJets {ι : Type*} (α L K ε A c dist : ℝ)
    (Ω : Angles) (H d Gb : ℝ → ℝ) (P F : Seed → ℝ)
    (gapDistance : UnitSphere → ι → ℝ) : Prop :=
  ∀ θ a κ, κ ∈ Icc (-(1 / 8 : ℝ)) A → ∀ y : UnitSphere,
    (∀ i, dist / 4 ≤ gapDistance y i) →
    let G := graphTrialFrozenOuterProfile K ε Ω θ H d Gb P F
    let R := fun u ↦ phaseGraphRadial G (a, u, (y : Space))
    let C := fun u ↦ (outerGraphCoefficients α L G a u y).2.2
    0 < R κ ∧ ∃ R' E', HasDerivAt R R' κ ∧
      HasDerivAt (fun u ↦ C u - (2 * R u)⁻¹) E' κ ∧
      R' ≤ -(4 * c * ε ^ 2 * R κ ^ 3) ∧ -(c * ε ^ 2 * R κ) ≤ E'

/-- The packet gap force budget is reduced to seed-chart derivatives. The
metric conversion divides by the *negative* derivative of the new radial
coordinate, so the lower bound on `C_κ` gives an upper bound on `C_r`. -/
theorem frozen_outer_gap_force_budget {ι : Type*} {α L K ε A c dist : ℝ}
    {Ω θ : Angles} {H d Gb : ℝ → ℝ} {P F : Seed → ℝ}
    {gapDistance : UnitSphere → ι → ℝ} {a κ : ℝ} {y : UnitSphere}
    (hα : 0 < α) (hseed : frozenOuterSeedGapJets α L K ε A c dist Ω H d Gb P F gapDistance)
    (hκ : κ ∈ Icc (-(1 / 8 : ℝ)) A) (hy : ∀ i, dist / 4 ≤ gapDistance y i) :
    let G := graphTrialFrozenOuterProfile K ε Ω θ H d Gb P F
    deriv (fun u ↦ (outerGraphCoefficients α L G a u y).2.2) κ /
        (-α * phaseGraphRadial G (a, κ, (y : Space))) ≤ -(c * ε ^ 2 / α) := by
  obtain ⟨hpos, R', E', hR, hE, hsign, hreserve⟩ := hseed θ a κ hκ y hy
  exact frozen_outer_radial_force_le
    (R := fun u ↦ phaseGraphRadial (graphTrialFrozenOuterProfile K ε Ω θ H d Gb P F)
      (a, u, (y : Space))) hα hpos hR hE hsign hreserve

/-- At a frozen outer-profile jet the symbol (7.10) gives the radial and angular motion formulas
(7.12). The identification here is in the outer frame, and does not assert a differentiable change
of covector along a Cartesian ray. -/
theorem frozen_outer_ray_motion {α L K ε a κ v : ℝ} (hα : 0 < α)
    (Ω θ : Angles) (H d Gb : ℝ → ℝ) (P F : Seed → ℝ) (y : UnitSphere)
    (p : ℝ × Space) :
    let G := graphTrialFrozenOuterProfile K ε Ω θ H d Gb P F
    let j := outerGraphCoefficients α L G a κ y
    let k := rayFiberK α j.1 j.2.2 j.2.1 p
    let n := rayFiberRho α j.1 j.2.1 p / k
    0 < k →
      fderiv ℝ (rayFiberHamiltonian α j.1 j.2.2 v j.2.1) p (1, 0) =
        (2 - j.1) * n - v * j.1 ∧
      ∀ w : Space, fderiv ℝ (rayFiberHamiltonian α j.1 j.2.2 v j.2.1) p
        (0, (√α)⁻¹ • w) =
        ⟪(j.2.2 / (√α * k)) • p.2 - (n + v) • j.2.1, w⟫ :=
  fun hk ↦ ray_motion hα hk

/-- Numerical packet windows for steps 2 and 3 of the proof of Lemma 7.5. The fixed part of the
 angular budget is paid by `Λ,J` before the small parameter is chosen. The duration of the window is
 proportional to `√α`, whereas the radial force reserve is proportional to `ε²`.

 Here `kMax` is supplied by the null-excursion estimate, not by this lemma. -/
theorem eventually_frozen_packet_window {c q B kMax c₁ d cA speedMax Z Λ J : ℝ}
    (hc : 0 < c) (hq : 0 < q) (hB : 0 < B) (hk : 0 < kMax) (h₁ : 0 < c₁)
    (hd : 0 < d) (hcA : 0 < cA)
    (hangular : (B ^ 3 / (2 * Λ) + speedMax * B / J) *
      (4 * d * B * kMax / c₁ * kMax) ≤ c₁ / 200) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let α := Real.exp (-c / ε ^ q)
      let errorBound := (3 * (B * Z + B ^ 2) + 2 * Z) * kMax
      let angularBound := (B ^ 3 / (2 * Λ) + (3 * (B * Z + B ^ 2) + 2 * B) * √α +
          speedMax * B / J) * kMax / √α
      ∃ T > 0,
        2 * d ≤ c₁ / (2 * B * kMax * √α) * T ∧
        angularBound * T ≤ c₁ / 100 ∧
        3 * B ≤ c₁ / (100 * B * kMax * √α) ∧
        errorBound * √α ≤ cA * ε ^ 2 * c₁ ^ 2 / (4 * kMax) ∧
        80 * kMax * speedMax * (Z * kMax) * √α < cA * ε ^ 2 * c₁ ^ 2 * d := by
  let S := 4 * d * B * kMax / c₁
  have hS : 0 < S := by dsimp [S]; positivity
  have hlt : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 := nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
  filter_upwards [hlt, eventually_mem_nhdsWithin,
    eventually_packet_sqrt_scale_lt (C := (3 * (B * Z + B ^ 2) + 2 * B) * (S * kMax))
      hc hq (b := c₁ / 200) (by positivity),
    eventually_packet_sqrt_scale_lt (C := 3 * B * (100 * B * kMax)) hc hq (b := c₁) h₁,
    eventually_packet_sqrt_scale_lt (C := (3 * (B * Z + B ^ 2) + 2 * Z) * kMax)
      hc hq (b := cA * c₁ ^ 2 / (4 * kMax)) (by positivity),
    eventually_packet_sqrt_scale_lt (C := 80 * kMax * speedMax * (Z * kMax))
      hc hq (b := cA * c₁ ^ 2 * d) (by positivity)] with ε hε hε₀ ha hs he hf
  intro α errorBound angularBound
  have hx : 0 < √α := Real.sqrt_pos.2 (Real.exp_pos _)
  have hep : (0 : ℝ) < ε := hε₀
  have hε₂ : ε ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hep.le hε.le 2
  refine ⟨S * √α, mul_pos hS hx, ?_, ?_, ?_, ?_, ?_⟩
  · apply le_of_eq
    dsimp [S]
    field_simp [hB.ne', hk.ne', hx.ne', h₁.ne']
    ring
  · have heq : angularBound * (S * √α) =
        (B ^ 3 / (2 * Λ) + speedMax * B / J) * (S * kMax) +
          ((3 * (B * Z + B ^ 2) + 2 * B) * (S * kMax)) * √α := by
      dsimp only [angularBound]
      field_simp [hx.ne']
      ring
    rw [heq]
    have hb := ha.le.trans (mul_le_of_le_one_right (by positivity : 0 ≤ c₁ / 200) hε₂)
    change (B ^ 3 / (2 * Λ) + speedMax * B / J) * (S * kMax) ≤ c₁ / 200 at hangular
    change ((3 * (B * Z + B ^ 2) + 2 * B) * (S * kMax)) * √α ≤ c₁ / 200 at hb
    linarith only [hb, hangular]
  · apply (le_div_iff₀ (mul_pos (by positivity : 0 < 100 * B * kMax) hx)).2
    rw [← mul_assoc]
    exact hs.le.trans (mul_le_of_le_one_right h₁.le hε₂)
  · exact he.le.trans_eq (by ring)
  · exact hf.trans_le (by ring_nf; exact le_rfl)

/-- The zero-angle magnitude of the periodic trapping example described in
`GraphJoinPathGeometry`. Its weight increases with the radius, so the force is
centripetal. The phase correction with the opposite sign gives an outward force. -/
@[expose] noncomputable def circularTrapMagnitude (q : TorusRayPhase Space) : ℝ :=
  ((1 + ‖q.2.1‖ ^ 2) / 2) * ‖q.2.2‖

private theorem circularTrap_grads {p : TorusPhase} {x ζ : Space}
    (hx : ‖x‖ = 1) (hζ : ‖ζ‖ = 1) :
    torusRayBaseGrad circularTrapMagnitude (p, x, ζ) = x ∧
    torusRayFiberGrad circularTrapMagnitude (p, x, ζ) = ζ := by
  let q : TorusRayPhase Space := (p, x, ζ)
  have hne : ζ ≠ 0 := by intro h; rw [h, norm_zero] at hζ; exact zero_ne_one hζ
  have hX' := (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).fst
  have hZ' := (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).snd
  have hs := (hasFDerivAt_const (1 : ℝ) q).add hX'.norm_sq
  have hn := (hasFDerivAt_norm_eq_innerSL_sphereNormalize hne).comp q hZ'
  have hd := (hs.const_mul (1 / 2)).mul hn
  have hfun : circularTrapMagnitude = (fun q : TorusRayPhase Space ↦
      (1 / 2) * (1 + ‖q.2.1‖ ^ 2) * ‖q.2.2‖) := by
    funext q
    unfold circularTrapMagnitude
    ring
  have heq : (sphereNormalize ζ : Space) = ζ := by
    rw [coe_sphereNormalize_of_ne_zero hne, hζ, inv_one, one_smul]
  constructor <;> apply ext_inner_right ℝ <;> intro u
  · rw [torus_ray_inner_baseGrad, hfun]
    change (fderiv ℝ _ q) (0, u, 0) = _
    rw [show fderiv ℝ (fun q : TorusRayPhase Space ↦
      1 / 2 * (1 + ‖q.2.1‖ ^ 2) * ‖q.2.2‖) q = _ from hd.fderiv]
    simp [q, hx, hζ, heq]
  · rw [torus_ray_inner_fiberGrad, hfun]
    change (fderiv ℝ _ q) (0, 0, u) = _
    rw [show fderiv ℝ (fun q : TorusRayPhase Space ↦
      1 / 2 * (1 + ‖q.2.1‖ ^ 2) * ‖q.2.2‖) q = _ from hd.fderiv]
    simp [q, hx, hζ, heq]
    ring

/-- The unit-circle trap for the zero-angle symbol, an orbit tangent to a sphere (compare Section
7.4). No drift or dilation can remove this particular orbit at zero control. The realization by the
periodic phase is separate. -/
theorem exists_circularTrap_zero_control (p : TorusPhase) (m : TorusRayPhase Space → ℝ)
    (Ω : Angles) (δ : ℝ) {e f : Space} (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (hef : ⟪e, f⟫ = 0) :
    ∃ y : ℝ → TorusRayPhase Space,
      single_band_admissible_path {q | q.1 = p ∧ ‖q.2.1‖ = 1} circularTrapMagnitude 1 1
        (torusRayVelocity circularTrapMagnitude m Ω δ) y (fun _ ↦ 0) := by
  let x := fun s : ℝ ↦ Real.cos s • e + Real.sin s • f
  let ζ := fun s : ℝ ↦ (-Real.sin s) • e + Real.cos s • f
  let y := fun s : ℝ ↦ (p, x s, ζ s)
  have hunit (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) : ‖a • e + b • f‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    have hi : ⟪a • e, b • f⟫ = 0 := by
      rw [real_inner_smul_left, real_inner_smul_right, hef, mul_zero, mul_zero]
    rw [norm_add_sq_real, hi, mul_zero, add_zero, norm_smul, norm_smul, he, hf,
      mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, h, one_pow]
  have hx (s : ℝ) : ‖x s‖ = 1 := hunit _ _ (by rw [add_comm, Real.sin_sq_add_cos_sq])
  have hz (s : ℝ) : ‖ζ s‖ = 1 := hunit _ _ (by rw [neg_sq, Real.sin_sq_add_cos_sq])
  have hY : ContDiff ℝ 1 y :=
    contDiff_const.prodMk ((Real.contDiff_cos.smul contDiff_const |>.add
      (Real.contDiff_sin.smul contDiff_const)).prodMk
      ((Real.contDiff_sin.neg.smul contDiff_const).add (Real.contDiff_cos.smul contDiff_const)))
  refine ⟨y, fun s _ ↦ ⟨rfl, hx s⟩, ?_, measurable_const,
    fun a b ↦ hY.contDiffOn.absolutelyContinuousOnInterval, .of_forall ?_, .of_forall ?_⟩
  · intro s
    simp [circularTrapMagnitude, y, hx, hz]
  · intro s
    have hdx : HasDerivAt x (ζ s) s :=
      ((Real.hasDerivAt_cos s).smul_const e).add ((Real.hasDerivAt_sin s).smul_const f)
    have hdz : HasDerivAt ζ (-x s) s := by
      have h := (((Real.hasDerivAt_sin s).smul_const e).neg.add
        ((Real.hasDerivAt_cos s).smul_const f))
      apply (h.congr_deriv (by simp only [x, neg_add, neg_smul])).congr_of_eventuallyEq
      exact .of_forall fun t ↦ by simp only [ζ, Pi.add_apply, Pi.neg_apply, neg_smul]
    have hdy := (hasDerivAt_const s p).prodMk (hdx.prodMk hdz)
    obtain ⟨hbase, hfiber⟩ := circularTrap_grads (p := p) (hx s) (hz s)
    rw [torusRayVelocity_apply]
    simp only [y, neg_zero, zero_smul, sub_zero, mul_zero, add_zero, hbase, hfiber]
    exact HasFDerivAt.hasDerivAt hdy |>.congr_deriv (by simp)
  · intro s
    simp

/-- Periodic phase correction with the sign giving a centripetal, rather than
centrifugal, Hamiltonian force at angle zero. -/
@[expose] noncomputable def circularTrapPhase (N : ℝ) (z : ST) : ℝ :=
  (‖z.2‖ ^ 2 - 1) * Real.sin (N * z.1) / (2 * N)

theorem circularTrapPhase_periodic {N : ℝ} (hN : N ≠ 0) :
    Function.Periodic (circularTrapPhase N) (2 * Real.pi / N, 0) := by
  intro z
  unfold circularTrapPhase
  simp only [Prod.fst_add, Prod.snd_add, add_zero, mul_add]
  rw [mul_comm N (2 * Real.pi / N), div_mul_cancel₀ _ hN, Real.sin_add_two_pi]

/-- The phase `circularTrapPhase` meets the endpoint margins in the trapping example.
At angle zero its spatial gradient is zero and its slope is the radially
increasing weight of `circularTrapMagnitude`. -/
theorem circularTrapPhase_endpoint {N a : ℝ} {x : Space} (hN : 10 ≤ N)
    (hx : ‖x‖ ≤ 5 / 4) :
    let g := gradient (fun u ↦ circularTrapPhase N (a, u)) x
    1 / 2 ≤ phaseGraphSlope 1 (circularTrapPhase N) (a, x) ∧
      ‖g‖ + 1 / 2 ≤ 1 - ⟪g, x⟫ ∧
      (a = 0 → g = 0 ∧ phaseGraphSlope 1 (circularTrapPhase N) (a, x) =
        (1 + ‖x‖ ^ 2) / 2) := by
  have hNp : 0 < N := by linarith only [hN]
  let z : ST := (a, x)
  have hR := ((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).norm_sq).sub (hasFDerivAt_const 1 z)
  have hS := (Real.hasDerivAt_sin (N * a)).comp_hasFDerivAt z
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).const_mul N)
  have hd := ((hR.mul hS).const_mul (1 / (2 * N))).fderiv
  have hfun : circularTrapPhase N = (fun z : ST ↦
      (1 / (2 * N)) * ((‖z.2‖ ^ 2 - 1) * Real.sin (N * z.1))) := by
    funext z
    unfold circularTrapPhase
    ring
  have hw : phaseGraphSlope 1 (circularTrapPhase N) z =
      1 + (‖x‖ ^ 2 - 1) * Real.cos (N * a) / 2 := by
    rw [phaseGraphSlope, hfun]
    change 1 + 1 * fderiv ℝ _ z (1, 0) = _
    rw [show fderiv ℝ (fun z : ST ↦ (1 / (2 * N)) *
      ((‖z.2‖ ^ 2 - 1) * Real.sin (N * z.1))) z = _ from hd]
    simp [z]
    field_simp [hNp.ne']
  have hsp := (((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq).sub
    (hasFDerivAt_const 1 x)).const_mul (Real.sin (N * a) / (2 * N))
  have hg : gradient (fun u ↦ circularTrapPhase N (a, u)) x =
      (Real.sin (N * a) / N) • x := by
    rw [hfun]
    have heq : (fun u : Space ↦ 1 / (2 * N) * ((‖u‖ ^ 2 - 1) * Real.sin (N * a))) =
        (fun u : Space ↦ (Real.sin (N * a) / (2 * N)) * (‖u‖ ^ 2 - 1)) := by
      funext u
      ring
    rw [heq]
    apply ext_inner_right ℝ
    intro u
    rw [inner_gradient_left, real_inner_smul_left]
    rw [show fderiv ℝ (fun u : Space ↦ Real.sin (N * a) / (2 * N) * (‖u‖ ^ 2 - 1)) x = _
      from hsp.fderiv]
    simp
    ring
  have hx₂ : ‖x‖ ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hq : |‖x‖ ^ 2 - 1| ≤ 1 := abs_le.mpr ⟨by linarith only [sq_nonneg ‖x‖], by linarith only [hx₂]⟩
  have hcos : |(‖x‖ ^ 2 - 1) * Real.cos (N * a)| ≤ 1 := by
    rw [abs_mul]
    simpa only [one_mul, mul_one] using
      mul_le_mul hq (Real.abs_cos_le_one _) (abs_nonneg _) (zero_le_one : (0 : ℝ) ≤ 1)
  have hcoef : |Real.sin (N * a) / N| ≤ 1 / 10 := by
    rw [abs_div, abs_of_pos hNp]
    exact (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hNp.le).trans
      (one_div_le_one_div_of_le (by norm_num) hN)
  intro g
  change 1 / 2 ≤ phaseGraphSlope 1 (circularTrapPhase N) z ∧ _
  rw [hw]
  change _ ∧ (‖gradient (fun u ↦ circularTrapPhase N (a, u)) x‖ + _ ≤
     1 - ⟪gradient (fun u ↦ circularTrapPhase N (a, u)) x, x⟫) ∧ _
  refine ⟨by linarith only [(abs_le.mp hcos).1], ?_, ?_⟩
  · rw [hg, norm_smul, Real.norm_eq_abs, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have h₁ := mul_le_mul hcoef hx (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 10)
    have h₂ := mul_le_mul ((le_abs_self _).trans hcoef) hx₂ (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 10)
    linarith only [h₁, h₂]
  · intro ha
    change gradient (fun u ↦ circularTrapPhase N (a, u)) x = 0 ∧ _
    rw [hg, ha, mul_zero, Real.sin_zero, Real.cos_zero, zero_div, zero_smul, mul_one]
    exact ⟨rfl, by ring⟩

/-- At a spatially constant phase slice the normalized principal blocks are
`1`, `w x`, and `w² (x xᵀ - I)`. Thus the drift-square subtraction removes
exactly the radial rank-one term, leaving the isotropic trapping symbol. -/
theorem graph_high_principal_of_zero_spatial_jet
    (D : ST →L[ℝ] ℝ) (x : Space) (hD : ∀ u, D (0, u) = 0) :
    let w := 1 + D (1, 0)
    graphHighJetPrincipal D x 0 0 = 1 ∧
      (∀ i : Fin 3, graphHighJetPrincipal D x i.succ 0 = w * x i) ∧
      ∀ i j : Fin 3, graphHighJetPrincipal D x i.succ j.succ =
        w ^ 2 * (x i * x j - if i = j then 1 else 0) := by
  intro w
  have hv (v : ST) : graphHighJetVector D x v = (v.1, w • (v.2 + v.1 • x)) := by
    simp [graphHighJetVector, hD, w]
  have he (i k : Fin 3) : EuclideanSpace.basisFun (Fin 3) ℝ k i =
      if k = i then 1 else 0 := by
    simp [EuclideanSpace.basisFun_apply, eq_comm]
  refine ⟨?_, ?_, ?_⟩
  · simp [graphHighJetPrincipal, hv, graphCoordinateComponent]
  · intro i
    simp [graphHighJetPrincipal, hv, graphCoordinateComponent]
  · intro i j
    have hs : (∑ k : Fin 3, (w * (if k = i then 1 else 0)) *
        (w * (if k = j then 1 else 0))) = w ^ 2 * (if i = j then 1 else 0) := by
      rw [Finset.sum_eq_single i]
      · simp only [ite_true, mul_one]
        split <;> ring
      · intro k _ hk
        simp [hk]
      · simp
    have hh (i : Fin 3) (v : ST) :
        graphCoordinateComponent i.succ (graphHighJetVector D x v) =
          w * (v.2 + v.1 • x) i := by
      simp [hv, graphCoordinateComponent, mul_add]
    simp only [graphHighJetPrincipal, hh, one_smul,
      zero_add, zero_smul, add_zero, he, hs]
    ring

/-- The phase `circularTrapPhase` realizes the trapping principal blocks on
angle zero, with increasing weight `(1 + ‖x‖²)/2`. -/
theorem circularTrapPhase_zero_angle_principal {N : ℝ} {x : Space}
    (hN : 10 ≤ N) (hx : ‖x‖ ≤ 5 / 4) :
    let D := fderiv ℝ (circularTrapPhase N) (0, x)
    let w := (1 + ‖x‖ ^ 2) / 2
    graphHighJetPrincipal D x 0 0 = 1 ∧
      (∀ i : Fin 3, graphHighJetPrincipal D x i.succ 0 = w * x i) ∧
      ∀ i j : Fin 3, graphHighJetPrincipal D x i.succ j.succ =
        w ^ 2 * (x i * x j - if i = j then 1 else 0) := by
  intro D w
  have hd : DifferentiableAt ℝ (circularTrapPhase N) (0, x) := by
    unfold circularTrapPhase
    have hX := (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0 : ℝ), x))).norm_sq
    have hS : DifferentiableAt ℝ (fun z : ST ↦ Real.sin (N * z.1)) (0, x) :=
      Real.differentiableAt_sin.comp _ (differentiableAt_fst.const_mul N)
    have hM : DifferentiableAt ℝ (fun z : ST ↦ (‖z.2‖ ^ 2 - 1) * Real.sin (N * z.1)) (0, x) :=
      (hX.differentiableAt.sub_const 1).mul hS
    simpa only [div_eq_mul_inv] using hM.mul_const (2 * N)⁻¹
  have hzero (u : Space) : D (0, u) = 0 := by
    have hl := ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
      (((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add x))
    have hl' : HasDerivAt (fun t : ℝ ↦ ((0 : ℝ), x + t • u)) (0, u) 0 := by
      simpa using HasFDerivAt.hasDerivAt hl
    have hd' : HasFDerivAt (circularTrapPhase N) D ((fun t : ℝ ↦ ((0 : ℝ), x + t • u)) 0) := by
      simpa only [zero_smul, add_zero] using hd.hasFDerivAt
    have hline := hd'.comp_hasDerivAt 0 hl'
    have hf : circularTrapPhase N ∘ (fun t : ℝ ↦ ((0 : ℝ), x + t • u)) = fun _ ↦ 0 := by
      funext t
      simp [circularTrapPhase]
    rw [hf] at hline
    simpa only [deriv_const] using hline.deriv.symm
  have hw : 1 + D (1, 0) = w := by
    have hh := ((circularTrapPhase_endpoint (a := 0) hN hx).2.2 rfl).2
    simpa only [phaseGraphSlope, one_mul] using hh
  simpa only [hw] using graph_high_principal_of_zero_spatial_jet D x hzero

end NLW
