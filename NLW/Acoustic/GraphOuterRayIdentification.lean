module

public import NLW.Acoustic.GraphTrialGluedBase
public import NLW.Acoustic.GraphFrozenRayBudgets
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Outer ray identification for the frozen graph

The physical Lorentz form gives the outer Hamiltonian in the null radial
coordinate. The overlap calculation differentiates the glued graph along a
Cartesian path, including the radial translation of the correction.
-/

public section

open Filter Set
open scoped ContDiff RealInnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space
local notation "Seed" => Angles × ℝ × Space

/-- The physical time and spatial components of the differential of a scalar. -/
@[expose] noncomputable def outerRayPhysicalCovector
    (F : ℝ → Space → ℝ) (t : ℝ) (x : Space) : ST :=
  (deriv (F · x) t, gradient (F t) x)

/-- The Cartesian Lorentz form divided by the phase square. -/
@[expose] noncomputable def outerRayLorentzForm (M : ℝ) : ST →ₗ[ℝ] ST →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun p q : ST ↦ (p.1 * q.1 - ⟪p.2, q.2⟫) / M)
    (by
      intro p q w
      change ((p.1 + q.1) * w.1 - ⟪p.2 + q.2, w.2⟫) / M = _
      rw [inner_add_left]
      ring)
    (by
      intro c p w
      change ((c * p.1) * w.1 - ⟪c • p.2, w.2⟫) / M = c * _
      rw [real_inner_smul_left]
      ring)
    (by
      intro p q w
      change (p.1 * (q.1 + w.1) - ⟪p.2, q.2 + w.2⟫) / M = _
      rw [inner_add_right]
      ring)
    (by
      intro c p w
      change (p.1 * (c * w.1) - ⟪p.2, c • w.2⟫) / M = c * _
      rw [real_inner_smul_right]
      ring)

private theorem outerRayLorentzForm_comm (M : ℝ) (p q : ST) :
    outerRayLorentzForm M p q = outerRayLorentzForm M q p := by
  change (p.1 * q.1 - ⟪p.2, q.2⟫) / M =
    (q.1 * p.1 - ⟪q.2, p.2⟫) / M
  rw [mul_comm p.1 q.1, real_inner_comm p.2 q.2]

/-- In Lemma 7.4, the physical covector `τ dr₊ + dF`, for an angular test `F`, has drift and
magnitude given by the outer fiber symbols. Here the angular momentum is read in the round metric at
the reference sphere radius. -/
theorem outer_profile_ray_symbols
    {α L T : ℝ} {x : Space} {G a : Profile → ℝ} {F : Space → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hlam : α * L < 1)
    (hq : 0 < T + ‖x‖) (hx : x ≠ 0) (τ v : ℝ)
    (hF : ContDiffAt ℝ 1 F (sphereNormalize x : Space)) :
    let z := nullPlaneCoords (α * L) T ‖x‖
    let ang := sphereNormalize x
    let u : Profile := (z.1, z.2, (ang : Space))
    let j := outerGraphCoefficients α L G (a u) z.2 ang
    let A := nullPullback (α * L) (phaseGraphChartProfile a Prod.fst)
    let S := nullPullback (α * L) (fun q ↦ q.1.1)
    let Y := nullPullback (α * L) (fun q ↦ F q.2)
    let A₀ := outerRayPhysicalCovector A (-T) x
    let Q := τ • ((2 : ℝ) • (A₀ - outerRayPhysicalCovector S (-T) x)) +
      outerRayPhysicalCovector Y (-T) x
    let P := outerRayLorentzForm (phaseLorentzSquare A (-T) x)
    let p := (τ, (√α)⁻¹ • sphericalGradientAtRadius (nullSphereRadius (α * L)) F ang)
    ContDiffAt ℝ 1 a u →
    ContDiffAt ℝ 1 G (a u, u.2) →
    phaseGraphSlope α G (a u, u.2) ≠ 0 →
    (∀ᶠ w in 𝓝 u, a w + α * G (a w, w.2) = w.1) →
    0 < phaseGraphMetricNumerator α L G (a u) z.2 ang →
    P A₀ Q = rayFiberDrift α j.1 j.2.1 p ∧
      Real.sqrt ((P A₀ Q) ^ 2 - P Q Q) - v * P A₀ Q =
        rayFiberHamiltonian α j.1 j.2.2 v j.2.1 p := by
  intro z ang u j A S Y A₀ Q P p ha hG hw hgraph hH
  let S₀ := outerRayPhysicalCovector S (-T) x
  let Y₀ := outerRayPhysicalCovector Y (-T) x
  let r := (2 : ℝ) • (A₀ - S₀)
  let W := sphericalGradientAtRadius (nullSphereRadius (α * L)) F ang
  have hM := (phaseGraph_lorentzSquare hα hL hlam hq hx ha
    hG.differentiableAt_one hw hgraph).2.mpr hH
  have hAA : P A₀ A₀ = 1 := by
    change lorentzPair A A (-T) x / phaseLorentzSquare A (-T) x = 1
    rw [lorentz_pair_self, div_self hM.ne']
  have hAS : P A₀ S₀ = 1 - j.1 / 2 := by
    change lorentzPair A S (-T) x / phaseLorentzSquare A (-T) x = _
    rw [outer_graph_pair_phase_null hα hL hlam hq hx ha hG hw hgraph]
    dsimp only [j, outerGraphCoefficients]
    ring
  obtain ⟨hSS, hSY⟩ := outer_null_angular_orthogonal (mul_pos hα hL) hlam hq hx hF
  have hSS' : P S₀ S₀ = 0 := by
    change lorentzPair S S (-T) x / phaseLorentzSquare A (-T) x = 0
    rw [hSS, zero_div]
  have hSY' : P S₀ Y₀ = 0 := by
    change lorentzPair S Y (-T) x / phaseLorentzSquare A (-T) x = 0
    rw [hSY, zero_div]
  have hAY : P A₀ Y₀ = ⟪j.2.1, W⟫ := by
    change lorentzPair A Y (-T) x / phaseLorentzSquare A (-T) x = _
    exact outer_graph_pair_phase_angular hα hL hlam hq hx ha
      hG.differentiableAt_one hw hgraph hF
  have hYY : P Y₀ Y₀ = -(j.2.2 / α) * ‖W‖ ^ 2 := by
    change lorentzPair Y Y (-T) x / phaseLorentzSquare A (-T) x =
      -(j.2.2 / α) * ‖W‖ ^ 2
    have hp : lorentzPair Y Y (-T) x / phaseLorentzSquare A (-T) x =
        -(j.2.2 / α) * ⟪W, W⟫ :=
      outer_graph_pair_angular_block hα hL hlam hq hx ha
        hG.differentiableAt_one hw hgraph hF hF
    rwa [real_inner_self_eq_norm_sq] at hp
  obtain ⟨hAr, hrr, hrY⟩ := outer_null_radial_gram P A₀ S₀ Y₀ j.1 hAA hAS
    (outerRayLorentzForm_comm _ S₀ A₀) hSS' hSY'
  have hrY' : P r Y₀ = 2 * ⟪j.2.1, W⟫ := by
    rw [show P r Y₀ = 2 * P A₀ Y₀ from hrY, hAY]
  have hYr : P Y₀ r = 2 * ⟪j.2.1, W⟫ :=
    (outerRayLorentzForm_comm _ Y₀ r).trans hrY'
  have hW : √α • p.2 = W := by
    change √α • ((√α)⁻¹ • W) = W
    rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 hα).ne', one_smul]
  have hm : P A₀ Q = rayFiberDrift α j.1 j.2.1 p := by
    change P A₀ (τ • r + Y₀) = _
    simp only [map_add, map_smul, smul_eq_mul, show P A₀ r = j.1 from hAr,
      hAY, rayFiberDrift_apply]
    rw [← real_inner_smul_right, hW]
    exact congrArg (fun s : ℝ ↦ s + ⟪j.2.1, W⟫) (mul_comm τ j.1)
  have hQQ : P Q Q =
      4 * (j.1 - 1) * τ ^ 2 + 4 * τ * ⟪j.2.1, W⟫ - j.2.2 / α * ‖W‖ ^ 2 := by
    change P (τ • r + Y₀) (τ • r + Y₀) = _
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      show P r r = 4 * (j.1 - 1) from hrr, hrY', hYr, hYY]
    ring
  have hC : 0 ≤ j.2.2 :=
    div_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)) hH.le
  have hk := (outer_graph_spatial_symbol (b := j.1) j.2.1 p hα hC).1
  change rayFiberK α j.1 j.2.2 j.2.1 p ^ 2 =
    rayFiberDrift α j.1 j.2.1 p ^ 2 -
      (4 * (j.1 - 1) * τ ^ 2 + 4 * τ * ⟪j.2.1, √α • p.2⟫ -
        j.2.2 / α * ‖√α • p.2‖ ^ 2) at hk
  rw [hW, ← hQQ, ← hm] at hk
  have hkn : 0 ≤ rayFiberK α j.1 j.2.2 j.2.1 p := Real.sqrt_nonneg _
  refine ⟨hm, ?_⟩
  rw [← hk, Real.sqrt_sq hkn, hm, rayFiberHamiltonian]

/-- On the open matching annulus the centered glued base has the outer
graph germ, including at the seam. -/
theorem graphTrialGluedBase_slice_eventuallyEq_outer_on_overlap
    {α L K ε a : ℝ} {x : Space} (hα : 0 < α) (hL : 0 < L) (hK : 0 < K)
    (hscale : α * L * K ≤ 1 / 2) (rate θ : Angles)
    {gb : Space → ℝ} {fb : Angles × Space → ℝ} {Gc : Seed → ℝ}
    (hmatch : ∀ θ' : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ y : UnitSphere,
      gb (Real.sinh (radialXi α L κ) • (y : Space)) +
          (α * ε / 2) * fb (θ', Real.sinh (radialXi α L κ) • (y : Space)) =
        radialXi α L κ + α * Gc (θ', κ, (y : Space)))
    (hx : (nullPlaneCoords (α * L) 1 ‖x‖).2 ∈ Ioo (K / 2) (2 * K)) :
    graphTrialBallSlowSlice rate θ (graphTrialGluedBase α L K ε gb fb Gc)
      =ᶠ[𝓝 (a, x)] outerSimilarityGraph α L
        (fun q : Profile ↦ Gc (q.1 • rate + θ, q.2)) := by
  rw [graphTrialGluedBase_slice]
  exact (seed_similarity_graph_eventuallyEq_on_overlap hx fun z hz ↦
    ballGraph_eq_outerGraph_on_overlap hα hL hK hscale
      (hmatch (z.1 • rate + θ)) hz).2

/-- The signed gap budget, the bound for `∂_{r₊} ϑ` in step 3 of the proof of Lemma 7.5, is a
derivative in the null radial coordinate. The inverse below varies the radial argument while holding
clock and angle fixed. -/
theorem frozen_outer_gap_deriv_le {ι : Type*}
    {α L K ε A c dist a κ : ℝ} {Ω θ : Angles}
    {H d Gb : ℝ → ℝ} {P F : Seed → ℝ}
    {gapDistance : UnitSphere → ι → ℝ} {y : UnitSphere}
    {invRadial : ℝ → ℝ}
    (hα : 0 < α)
    (hseed : frozenOuterSeedGapJets α L K ε A c dist Ω H d Gb P F gapDistance)
    (hκ : κ ∈ Icc (-(1 / 8 : ℝ)) A) (hy : ∀ i, dist / 4 ≤ gapDistance y i) :
    let G := graphTrialFrozenOuterProfile K ε Ω θ H d Gb P F
    let r := fun u ↦ -2 * α * G (a, u, (y : Space))
    let C := fun u ↦ (outerGraphCoefficients α L G a u y).2.2
    DifferentiableAt ℝ G (a, κ, (y : Space)) →
    DifferentiableAt ℝ invRadial (r κ) →
    invRadial (r κ) = κ →
    (∀ᶠ u in 𝓝 (r κ), r (invRadial u) = u) →
    deriv (C ∘ invRadial) (r κ) ≤ -(c * ε ^ 2 / α) := by
  intro G r C hG hi hiκ hinv
  let R := fun u ↦ phaseGraphRadial G (a, u, (y : Space))
  obtain ⟨hR₀, R', E', hR, hE, _, _⟩ := hseed θ a κ hκ y hy
  change 0 < R κ at hR₀
  change HasDerivAt R R' κ at hR
  change HasDerivAt (fun u ↦ C u - (2 * R u)⁻¹) E' κ at hE
  have hline : HasDerivAt (fun u ↦ (a, u, (y : Space))) ((0, 1, 0) : Profile) κ :=
    HasDerivAt.prodMk (hasDerivAt_const κ a)
      (HasDerivAt.prodMk (hasDerivAt_id' κ) (hasDerivAt_const κ (y : Space)))
  have hr : HasDerivAt r (-α * R κ) κ := by
    apply ((hG.hasFDerivAt.comp_hasDerivAt κ hline).const_mul (-2 * α)).congr_deriv
    change -2 * α * fderiv ℝ G (a, κ, (y : Space)) (0, 1, 0) = -α * R κ
    dsimp only [R, phaseGraphRadial]
    ring
  have hri := hr.comp_of_eq (r κ) hi.hasDerivAt hiκ.symm
  have hid : HasDerivAt (r ∘ invRadial) 1 (r κ) :=
    (hasDerivAt_id' (r κ)).congr_of_eventuallyEq hinv
  have hrate : (-α * R κ) * deriv invRadial (r κ) = 1 := hri.unique hid
  have hne : -α * R κ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hα.ne') hR₀.ne'
  have hi' : deriv invRadial (r κ) = (-α * R κ)⁻¹ := by
    rw [← one_div]
    exact (eq_div_iff hne).2 ((mul_comm _ _).trans hrate)
  have hCinv := (hR.const_mul 2).inv (mul_pos (by norm_num) hR₀).ne'
  have hC : DifferentiableAt ℝ C κ := by
    have he : (fun u ↦ C u - (2 * R u)⁻¹ + (2 * R u)⁻¹) = C :=
      funext fun u ↦ sub_add_cancel _ _
    rw [← he]
    exact (hE.add hCinv).differentiableAt
  rw [(hC.hasDerivAt.comp_of_eq (r κ) hi.hasDerivAt hiκ.symm).deriv, hi', ← div_eq_mul_inv]
  exact frozen_outer_gap_force_budget hα hseed hκ hy

/-- The ambient derivative corrected by the round connection is tangent.
The normal term is determined by differentiating the tangency of the
raised angular covector along the curve. -/
theorem inner_round_covariant_derivative_eq_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {y η : ℝ → E} {J t : ℝ} {dy dη : E}
    (hJ : 0 < J) (hy : HasDerivAt y dy t) (hη : HasDerivAt η dη t)
    (hyJ : ‖y t‖ = J) (htan : ∀ᶠ s in 𝓝 t, ⟪y s, η s⟫ = 0) :
    ⟪y t, dη + (⟪dy, η t⟫ / J ^ 2) • y t⟫ = 0 := by
  have he : (fun s ↦ ⟪y s, η s⟫) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := htan
  have hz := (hy.inner ℝ hη).unique
    ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq he)
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hyJ,
    div_mul_cancel₀ _ (pow_ne_zero 2 hJ.ne')]
  exact hz

/-- A fixed tangent test vector projected along the sphere has zero
covariant derivative at the base point. Differentiating the momentum
pairing against this test reads the round covariant force. -/
theorem hasDerivAt_inner_round_projected_test
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {y η : ℝ → E} {J t : ℝ} {dy dη w : E}
    (hy : HasDerivAt y dy t) (hη : HasDerivAt η dη t)
    (hw : ⟪y t, w⟫ = 0) (hηy : ⟪η t, y t⟫ = 0) :
    HasDerivAt (fun s ↦ ⟪η s, w - (⟪y s, w⟫ / J ^ 2) • y s⟫)
      ⟪dη + (⟪dy, η t⟫ / J ^ 2) • y t, w⟫ t := by
  have hc : HasDerivAt (fun s ↦ ⟪y s, w⟫ / J ^ 2) (⟪dy, w⟫ / J ^ 2) t := by
    simpa only [inner_zero_right, zero_add] using
      (hy.inner ℝ (hasDerivAt_const t w)).div_const (J ^ 2)
  have htest : HasDerivAt (fun s ↦ w - (⟪y s, w⟫ / J ^ 2) • y s)
      (-((⟪dy, w⟫ / J ^ 2) • y t)) t := by
    have hd := (hasDerivAt_const t w).fun_sub (hc.fun_smul hy)
    simpa only [hw, zero_div, zero_smul, zero_add, zero_sub] using hd
  have hd := hη.inner ℝ htest
  apply hd.congr_deriv
  simp only [hw, hηy, zero_div, zero_smul, sub_zero, inner_neg_right,
    real_inner_smul_right, mul_zero, neg_zero, zero_add, add_zero, inner_add_left,
    real_inner_smul_left]

/-- The differentiated primitive mismatch on the glued overlap, for the function `F` in Section 7.6.
The path derivatives of the norm and angular label come from the Cartesian position. The correction
jet is evaluated after both angle translations. -/
theorem hasDerivAt_graphTrialGluedBase_overlap_primitive_error
    {α L K ε t a' H' d' : ℝ} {rate θ Ω : Angles}
    {a H d Gb : ℝ → ℝ} {x : ℝ → Space} {x' : Space}
    {gb : Space → ℝ} {fb : Angles × Space → ℝ} {Gc F : Seed → ℝ}
    {D : Seed →L[ℝ] ℝ}
    (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) (hscale : α * L * K ≤ 1 / 2)
    (hGb : ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ y : UnitSphere,
      gb (Real.sinh (radialXi α L κ) • (y : Space)) = radialXi α L κ + α * Gb κ)
    (hglue : ∀ θ' : Angles, ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ y : UnitSphere,
      fb (θ', Real.sinh (radialXi α L κ) • (y : Space)) =
        (d κ)⁻¹ * F (θ' + (H κ / ε) • Ω, κ, (y : Space)))
    (hGc : ∀ θ' : Angles, ∀ κ : ℝ, ∀ y : UnitSphere, κ ∈ Ioo (K / 2) (2 * K) →
      Gc (θ', κ, (y : Space)) =
        Gb κ + (ε / 2) * (d κ)⁻¹ * F (θ' + (H κ / ε) • Ω, κ, (y : Space)))
    (ha : HasDerivAt a a' t) (hx : HasDerivAt x x' t) (hx₀ : x t ≠ 0) :
    let κ := fun s ↦ (nullPlaneCoords (α * L) 1 ‖x s‖).2
    let y := fun s ↦ (sphereNormalize (x s) : Space)
    let κ' := (-2 / (α * L * (1 + ‖x t‖) ^ 2)) * ⟪y t, x'⟫
    let y' := ‖x t‖⁻¹ • (x' - ⟪y t, x'⟫ • y t)
    let q : ℝ → Seed := fun s ↦ (a s • rate + θ + (H (κ s) / ε) • Ω, κ s, y s)
    let q' : Seed := (a' • rate + (H' * κ' / ε) • Ω, κ', y')
    let ψ := graphTrialBallSlowSlice rate θ (graphTrialGluedBase α L K ε gb fb Gc)
    κ t ∈ Ioo (K / 2) (2 * K) →
    HasDerivAt H H' (κ t) →
    HasDerivAt d d' (κ t) →
    d (κ t) ≠ 0 →
    HasFDerivAt F D (q t) →
    HasDerivAt (fun s ↦ -2 * α * Gb (κ s) -
        2 * (Real.log (1 + ‖x s‖) - ψ (a s, x s)))
      (α * ε * (-(d' * κ' / d (κ t) ^ 2) * F (q t) + (d (κ t))⁻¹ * D q')) t := by
  intro κ y κ' y' q q' ψ ht hH hd hd₀ hF
  have hn : HasDerivAt (fun s ↦ ‖x s‖) ⟪y t, x'⟫ t :=
    (hasFDerivAt_norm_eq_innerSL_sphereNormalize hx₀).comp_hasDerivAt t hx
  have hn₁ : 1 + ‖x t‖ ≠ 0 := by positivity
  have hradial := hasDerivAt_nullPlaneCoords_snd_unit (mul_pos hα hL).ne' hn₁
  have hκ : HasDerivAt κ κ' t := by
    have hcomp := HasDerivAt.comp_of_eq
      (h := fun s : ℝ ↦ ‖x s‖)
      (h₂ := fun u : ℝ ↦ (nullPlaneCoords (α * L) 1 u).2) t hradial hn rfl
    simpa only [Function.comp_def, κ, κ'] using hcomp
  have hy : HasDerivAt y y' t := by
    apply ((hasFDerivAt_sphereNormalize hx₀).comp_hasDerivAt t hx).congr_deriv
    simp only [y, y', smul_apply, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  have hAngle : HasDerivAt (fun s ↦ a s • rate + θ + (H (κ s) / ε) • Ω)
      (a' • rate + (H' * κ' / ε) • Ω) t :=
    ((ha.smul_const rate).add_const θ).add (((hH.comp t hκ).div_const ε).smul_const Ω)
  have hq : HasDerivAt q q' t :=
    HasDerivAt.prodMk hAngle (HasDerivAt.prodMk hκ hy)
  have hdi : HasDerivAt (fun s ↦ (d (κ s))⁻¹) (-(d' * κ' / d (κ t) ^ 2)) t := by
    simpa only [Pi.inv_def, neg_div, Function.comp_apply] using (hd.comp t hκ).inv hd₀
  have hcorr : HasDerivAt (fun s ↦ α * ε * ((d (κ s))⁻¹ * F (q s)))
      (α * ε * (-(d' * κ' / d (κ t) ^ 2) * F (q t) + (d (κ t))⁻¹ * D q')) t := by
    simpa only [Pi.mul_apply, Function.comp_apply] using
      (hdi.mul (hF.comp_hasDerivAt t hq)).const_mul (α * ε)
  have hmatch := graphTrialGluedBase_overlap_identity (α := α) (L := L) (K := K) (ε := ε)
    hGb hglue hGc
  have hgerm := (graphTrialGluedBase_slice_eventuallyEq_outer_on_overlap
    hα hL hK hscale rate θ hmatch ht).comp_tendsto (HasDerivAt.prodMk ha hx).continuousAt
  have hAnnulus : ∀ᶠ s in 𝓝 t, κ s ∈ Ioo (K / 2) (2 * K) :=
    hκ.continuousAt.preimage_mem_nhds (Ioo_mem_nhds ht.1 ht.2)
  apply hcorr.congr_of_eventuallyEq
  filter_upwards [hgerm, hAnnulus] with s hs hks
  change ψ (a s, x s) =
    α * Gc (a s • rate + θ, κ s, y s) + Real.log (1 + ‖x s‖) at hs
  have hProfile : Gc (a s • rate + θ, κ s, y s) =
      Gb (κ s) + (ε / 2) * (d (κ s))⁻¹ * F (q s) :=
    hGc (a s • rate + θ) (κ s) (sphereNormalize (x s)) hks
  rw [hs, hProfile]
  ring

end NLW
