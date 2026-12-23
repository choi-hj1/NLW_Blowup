module

public import NLW.Acoustic.NullCoordinates
public import NLW.Acoustic.GraphHessian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The Lorentz metric of the inverse phase graph

The graph profiles use ambient coordinates `(a, κ, ang)`. Angular derivatives hold
both scalars fixed and use the metric of the sphere of radius `J`.
-/

public section

open Filter InnerProductSpace
open scoped ContDiff Topology

namespace NLW

/-- Evaluate a profile in the inverse phase coordinate, in the product
association used by the regular null chart. -/
@[expose] def phaseGraphChartProfile (a F : ℝ × ℝ × Space → ℝ) :
    (ℝ × ℝ) × Space → ℝ :=
  fun y => F (a (y.1.1, y.1.2, y.2), y.1.2, y.2)

/-- The angular gradient of a graph profile with the two scalars fixed. -/
@[expose] noncomputable def phaseGraphAngularGradient (J : ℝ)
    (F : ℝ × ℝ × Space → ℝ) (a κ : ℝ) (ang : UnitSphere) : Space :=
  sphericalGradientAtRadius J (fun y => F (a, κ, y)) ang

/-- The radial coefficient `R = 2 G_κ` of the graph profile. -/
@[expose] noncomputable def phaseGraphRadial (G : ℝ × ℝ × Space → ℝ)
    (p : ℝ × ℝ × Space) : ℝ :=
  2 * fderiv ℝ G p (0, 1, 0)

/-- The numerator of the Lorentz square in the regular null chart. -/
@[expose] noncomputable def phaseGraphMetricNumerator (α L : ℝ)
    (G : ℝ × ℝ × Space → ℝ) (a κ : ℝ) (ang : UnitSphere) : ℝ :=
  let R := phaseGraphRadial G (a, κ, (ang : Space))
  2 * R - α * κ * R ^ 2 - α * nullAngularCoefficient (α * L) κ *
    ‖phaseGraphAngularGradient (nullSphereRadius (α * L)) G a κ ang‖ ^ 2

private theorem fderiv_graph_split (F : ℝ × ℝ × Space → ℝ) (p : ℝ × ℝ × Space)
    (v : ℝ × ℝ × Space) :
    fderiv ℝ F p v =
      v.1 * fderiv ℝ F p (1, 0, 0) + v.2.1 * fderiv ℝ F p (0, 1, 0) +
        fderiv ℝ F p (0, 0, v.2.2) := by
  have hv : v = v.1 • ((1, 0, 0) : ℝ × ℝ × Space) +
      v.2.1 • ((0, 1, 0) : ℝ × ℝ × Space) + (0, 0, v.2.2) := by
    rcases v with ⟨v₁, v₂, v₃⟩
    simp
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, smul_eq_mul]

private theorem hasFDerivAt_graph_angular_slice (F : ℝ × ℝ × Space → ℝ)
    {a κ : ℝ} {y : Space} (hF : DifferentiableAt ℝ F (a, κ, y)) :
    HasFDerivAt (fun u => F (a, κ, u))
      ((fderiv ℝ F (a, κ, y)).comp
        ((0 : Space →L[ℝ] ℝ).prod ((0 : Space →L[ℝ] ℝ).prod
          (ContinuousLinearMap.id ℝ Space)))) y :=
  hF.hasFDerivAt.comp y
    ((hasFDerivAt_const a y).prodMk ((hasFDerivAt_const κ y).prodMk (hasFDerivAt_id y)))

/-- Pairing the radius-`J` angular gradient with an ambient direction evaluates
the graph differential on that direction's tangential projection, divided by `J`. -/
theorem inner_phaseGraphAngularGradient (J : ℝ) {F : ℝ × ℝ × Space → ℝ}
    {a κ : ℝ} {ang : UnitSphere} (hF : DifferentiableAt ℝ F (a, κ, (ang : Space)))
    (v : Space) :
    inner ℝ (phaseGraphAngularGradient J F a κ ang) v =
      J⁻¹ * fderiv ℝ F (a, κ, (ang : Space))
        (0, 0, v - inner ℝ (ang : Space) v • (ang : Space)) := by
  rw [phaseGraphAngularGradient, sphericalGradientAtRadius, real_inner_smul_left,
    inner_sphericalGradientAt, (hasFDerivAt_graph_angular_slice F hF).fderiv]
  rfl

/-- Differentiation of the angularly normalized graph profile relates the ambient
increment at any nonzero radius to the angular gradient on the reference sphere. -/
theorem fderiv_phase_graph_normalized_angular_apply {F : ℝ × ℝ × Space → ℝ}
    {a κ J : ℝ} {y : Space} (hy : y ≠ 0) (hJ : J ≠ 0)
    (hF : DifferentiableAt ℝ F (a, κ, (sphereNormalize y : Space))) (v : Space) :
    fderiv ℝ (fun p : ℝ × ℝ × Space => F (p.1, p.2.1, (sphereNormalize p.2.2 : Space)))
      (a, κ, y) (0, 0, v) =
      (J / ‖y‖) * inner ℝ (phaseGraphAngularGradient J F a κ (sphereNormalize y)) v := by
  rw [fderiv_phase_graph_sphereNormalize_apply hy hF, inner_phaseGraphAngularGradient J hF]
  let u := v - inner ℝ (sphereNormalize y : Space) v • (sphereNormalize y : Space)
  change fderiv ℝ F (a, κ, (sphereNormalize y : Space)) (0, 0, ‖y‖⁻¹ • u) = _
  have hs : (0, 0, ‖y‖⁻¹ • u) = ‖y‖⁻¹ • ((0, 0, u) : ℝ × ℝ × Space) := by
    simp only [Prod.smul_mk, smul_zero]
  rw [hs, map_smul, smul_eq_mul]
  field_simp; rfl

/-- The derivative of the normalized angular gradient, paired with any fixed
ambient test vector. The first term differentiates the graph differential;
the second differentiates the tangential projection of the test vector. -/
theorem fderiv_inner_phaseGraphAngularGradient_normalized_apply
    {F : ℝ × ℝ × Space → ℝ} {a κ J : ℝ} {y : Space} (hy : y ≠ 0)
    (hF : ContDiffAt ℝ 2 F (a, κ, (sphereNormalize y : Space)))
    (v : ℝ × ℝ × Space) (e : Space) :
    let n := (sphereNormalize y : Space)
    let dn := ‖y‖⁻¹ • (v.2.2 - inner ℝ n v.2.2 • n)
    let p := (a, κ, n)
    fderiv ℝ (fun z : ℝ × ℝ × Space =>
      inner ℝ (phaseGraphAngularGradient J F z.1 z.2.1 (sphereNormalize z.2.2)) e)
      (a, κ, y) v =
      J⁻¹ * (fderiv ℝ (fderiv ℝ F) p (v.1, v.2.1, dn) (0, 0, e - inner ℝ n e • n) +
        fderiv ℝ F p (0, 0, -(inner ℝ dn e • n + inner ℝ n e • dn))) := by
  let q : ℝ × ℝ × Space := (a, κ, y)
  let N : (ℝ × ℝ × Space) → Space := fun z => (sphereNormalize z.2.2 : Space)
  let P : (ℝ × ℝ × Space) → ℝ × ℝ × Space := fun z => (z.1, z.2.1, N z)
  let D : (ℝ × ℝ × Space) →L[ℝ] Space :=
    (‖y‖⁻¹ • (ContinuousLinearMap.id ℝ Space -
      (innerSL ℝ (N q)).smulRight (N q))).comp
      ((ContinuousLinearMap.snd ℝ ℝ Space).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space)))
  let K : (ℝ × ℝ × Space) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ Space).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))
  let DP := (ContinuousLinearMap.fst ℝ ℝ (ℝ × Space)).prod (K.prod D)
  have hsnd := hasFDerivAt_snd (𝕜 := ℝ) (p := q)
  have hn : HasFDerivAt N D q := by
    have h := (hasFDerivAt_sphereNormalize hy).comp q (hasFDerivAt_snd.comp q hsnd)
    exact h
  have hp : HasFDerivAt P DP q :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).prodMk ((hasFDerivAt_fst.comp q hsnd).prodMk hn)
  let U : (ℝ × ℝ × Space) → ℝ × ℝ × Space :=
    fun z => (0, 0, e - inner ℝ (N z) e • N z)
  let C := (innerSL ℝ e).comp D
  let DU := (0 : (ℝ × ℝ × Space) →L[ℝ] ℝ).prod
    ((0 : (ℝ × ℝ × Space) →L[ℝ] ℝ).prod (0 - (inner ℝ (N q) e • D + C.smulRight (N q))))
  have hi : HasFDerivAt (fun z => inner ℝ (N z) e) C q :=
    ((innerSL ℝ e).hasFDerivAt.comp q hn).congr_of_eventuallyEq
      (Eventually.of_forall (fun z => real_inner_comm e (N z)))
  have hu : HasFDerivAt U DU q :=
    (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) q).prodMk
      ((hasFDerivAt_const (0 : ℝ) q).prodMk ((hasFDerivAt_const e q).sub (hi.smul hn)))
  have hd : HasFDerivAt (fun z => fderiv ℝ F (P z))
      ((fderiv ℝ (fderiv ℝ F) (P q)).comp DP) q :=
    ((hF.fderiv_right (m := 1) (by decide)).differentiableAt_one).hasFDerivAt.comp q hp
  have hnear : ∀ᶠ z in 𝓝 q, ContDiffAt ℝ 2 F (P z) :=
    hp.continuousAt.eventually (hF.eventually (by simp))
  have hEq :
      (fun z => J⁻¹ * fderiv ℝ F (P z) (U z)) =ᶠ[𝓝 q]
        fun z => inner ℝ (phaseGraphAngularGradient J F z.1 z.2.1 (sphereNormalize z.2.2)) e := by
    filter_upwards [hnear] with z hz
    exact (inner_phaseGraphAngularGradient J (hz.differentiableAt (by simp)) e).symm
  have he := (hd.clm_apply hu).const_smul J⁻¹
  have h := DFunLike.congr_fun (he.congr_of_eventuallyEq hEq.symm).fderiv v
  change fderiv ℝ (fun z => inner ℝ
      (phaseGraphAngularGradient J F z.1 z.2.1 (sphereNormalize z.2.2)) e) q v =
    J⁻¹ * (fderiv ℝ F (P q) (DU v) + fderiv ℝ (fderiv ℝ F) (P q) (DP v) (U q)) at h
  have hDU : DU v = (0, 0, -(inner ℝ (D v) e • N q + inner ℝ (N q) e • D v)) := by
    change (0, 0, (0 : Space) - (inner ℝ (N q) e • D v + inner ℝ e (D v) • N q)) = _
    rw [zero_sub, real_inner_comm e (D v), add_comm (inner ℝ (N q) e • D v)]
  rw [h, hDU, add_comm]
  rfl

/-- The differential of the pulled-back profile is the original differential on
a lifted increment in phase coordinates. -/
theorem fderiv_phaseGraphChartProfile_apply {a F : ℝ × ℝ × Space → ℝ}
    {s κ : ℝ} {y : Space} (ha : DifferentiableAt ℝ a (s, κ, y))
    (hF : DifferentiableAt ℝ F (a (s, κ, y), κ, y)) (u v : ℝ) (z : Space) :
    fderiv ℝ (phaseGraphChartProfile a F) ((s, κ), y) ((u, v), z) =
      fderiv ℝ F (a (s, κ, y), κ, y) (fderiv ℝ a (s, κ, y) (u, v, z), v, z) := by
  let X : (ℝ × ℝ) × Space := ((s, κ), y)
  have hκ := (hasFDerivAt_snd (𝕜 := ℝ)).comp X hasFDerivAt_fst
  have hreassoc := ((hasFDerivAt_fst (𝕜 := ℝ)).comp X hasFDerivAt_fst).prodMk
    (hκ.prodMk hasFDerivAt_snd)
  have harg := (ha.hasFDerivAt.comp X hreassoc).prodMk (hκ.prodMk hasFDerivAt_snd)
  exact DFunLike.congr_fun (hF.hasFDerivAt.comp X harg).fderiv ((u, v), z)

/-- The pulled-back profile differentiates by the graph lift at every
differentiable inverse point with nonzero graph slope. This uses the same lift
as the formula for the inverse phase Hessian. -/
theorem fderiv_phaseGraphChartProfile_inverse_apply {α : ℝ}
    {a G F : ℝ × ℝ × Space → ℝ} {s κ : ℝ} {y : Space}
    (ha : DifferentiableAt ℝ a (s, κ, y))
    (hG : DifferentiableAt ℝ G (a (s, κ, y), κ, y))
    (hF : DifferentiableAt ℝ F (a (s, κ, y), κ, y))
    (hw : phaseGraphSlope α G (a (s, κ, y), κ, y) ≠ 0)
    (hgraph : ∀ᶠ q in 𝓝 (s, κ, y), a q + α * G (a q, q.2) = q.1)
    (u v : ℝ) (z : Space) :
    fderiv ℝ (phaseGraphChartProfile a F) ((s, κ), y) ((u, v), z) =
      fderiv ℝ F (a (s, κ, y), κ, y)
        (phaseGraphLift α G (a (s, κ, y), κ, y) (u, v, z)) := by
  rw [fderiv_phaseGraphChartProfile_apply ha hF, phaseGraphLift_eq ha hG hw hgraph]

/-- The differential in the two scalar coordinates is obtained by holding
the ambient angular label fixed throughout the phase pullback. -/
theorem fderiv_phaseGraphChartProfile_scalar_apply {a F : ℝ × ℝ × Space → ℝ}
    {s κ : ℝ} {y : Space} (ha : DifferentiableAt ℝ a (s, κ, y))
    (hF : DifferentiableAt ℝ F (a (s, κ, y), κ, y)) (u v : ℝ) :
    fderiv ℝ (fun z : ℝ × ℝ => phaseGraphChartProfile a F (z, y)) (s, κ) (u, v) =
      fderiv ℝ a (s, κ, y) (u, v, 0) * fderiv ℝ F (a (s, κ, y), κ, y) (1, 0, 0) +
        v * fderiv ℝ F (a (s, κ, y), κ, y) (0, 1, 0) := by
  have hκ := (hasFDerivAt_snd (𝕜 := ℝ) (p := (s, κ))).prodMk
    (hasFDerivAt_const y (s, κ))
  have harg := ((hasFDerivAt_fst (𝕜 := ℝ) (p := (s, κ))).prodMk hκ)
  have h := DFunLike.congr_fun
    (hF.hasFDerivAt.comp (s, κ) ((ha.hasFDerivAt.comp (s, κ) harg).prodMk hκ)).fderiv
      (u, v)
  change fderiv ℝ (fun z : ℝ × ℝ => phaseGraphChartProfile a F (z, y)) (s, κ) (u, v) =
    fderiv ℝ F (a (s, κ, y), κ, y) (fderiv ℝ a (s, κ, y) (u, v, 0), v, 0) at h
  rw [h, fderiv_graph_split]
  rw [show ((0, 0, 0) : ℝ × ℝ × Space) = 0 from rfl, map_zero, add_zero]

/-- At fixed null coordinates, the angular gradient of a pulled-back profile
is its fixed-phase angular gradient plus its phase derivative times the gradient
of the inverse phase. Both gradients are measured on the same sphere. -/
theorem sphericalGradientAtRadius_phaseGraphChartProfile {a F : ℝ × ℝ × Space → ℝ}
    {s κ J : ℝ} {ang : UnitSphere} (ha : DifferentiableAt ℝ a (s, κ, (ang : Space)))
    (hF : DifferentiableAt ℝ F (a (s, κ, (ang : Space)), κ, (ang : Space))) :
    sphericalGradientAtRadius J (fun y => phaseGraphChartProfile a F ((s, κ), y)) ang =
      phaseGraphAngularGradient J F (a (s, κ, (ang : Space))) κ ang +
        fderiv ℝ F (a (s, κ, (ang : Space)), κ, (ang : Space)) (1, 0, 0) •
          phaseGraphAngularGradient J a s κ ang := by
  apply ext_inner_right ℝ
  intro v
  let u := v - inner ℝ (ang : Space) v • (ang : Space)
  rw [sphericalGradientAtRadius, real_inner_smul_left, inner_sphericalGradientAt,
    inner_add_left, real_inner_smul_left, inner_phaseGraphAngularGradient J hF,
    inner_phaseGraphAngularGradient J ha]
  have hκ := (hasFDerivAt_const (𝕜 := ℝ) κ (ang : Space)).prodMk (hasFDerivAt_id (ang : Space))
  have h := DFunLike.congr_fun
    (hF.hasFDerivAt.comp (ang : Space)
      ((hasFDerivAt_graph_angular_slice a ha).prodMk hκ)).fderiv u
  change fderiv ℝ (fun y => phaseGraphChartProfile a F ((s, κ), y)) (ang : Space) u =
    fderiv ℝ F (a (s, κ, (ang : Space)), κ, (ang : Space))
      (fderiv ℝ a (s, κ, (ang : Space)) (0, 0, u), 0, u) at h
  change J⁻¹ * fderiv ℝ (fun y => phaseGraphChartProfile a F ((s, κ), y)) (ang : Space) u = _
  rw [h, fderiv_graph_split]
  simp only [zero_mul, add_zero]
  ring

/-- The inverse phase has angular gradient `-α/w` times the graph profile's
fixed-phase angular gradient on the reference sphere. -/
theorem phaseGraphAngularGradient_inverse {α J s κ : ℝ}
    {G a : ℝ × ℝ × Space → ℝ} {ang : UnitSphere}
    (ha : DifferentiableAt ℝ a (s, κ, (ang : Space)))
    (hG : DifferentiableAt ℝ G (a (s, κ, (ang : Space)), κ, (ang : Space)))
    (hw : phaseGraphSlope α G (a (s, κ, (ang : Space)), κ, (ang : Space)) ≠ 0)
    (hgraph : ∀ᶠ y in 𝓝 (s, κ, (ang : Space)), a y + α * G (a y, y.2) = y.1) :
    phaseGraphAngularGradient J a s κ ang =
      (-α / phaseGraphSlope α G (a (s, κ, (ang : Space)), κ, (ang : Space))) •
        phaseGraphAngularGradient J G (a (s, κ, (ang : Space))) κ ang := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_phaseGraphAngularGradient J ha, real_inner_smul_left,
    inner_phaseGraphAngularGradient J hG, fderiv_phase_graph_inverse_apply ha hG hw hgraph]
  dsimp only
  field_simp
  ring

/-- Pulling a locally smooth profile through a locally smooth inverse phase
preserves its regularity in the null chart. -/
theorem contDiffAt_phaseGraphChartProfile {n : ℕ∞ω} {a F : ℝ × ℝ × Space → ℝ}
    {s κ : ℝ} {y : Space} (ha : ContDiffAt ℝ n a (s, κ, y))
    (hF : ContDiffAt ℝ n F (a (s, κ, y), κ, y)) :
    ContDiffAt ℝ n (phaseGraphChartProfile a F) ((s, κ), y) := by
  let z : (ℝ × ℝ) × Space := ((s, κ), y)
  have hs : ContDiffAt ℝ n (fun p : (ℝ × ℝ) × Space => p.1.1) z :=
    contDiffAt_fst.comp z contDiffAt_fst
  have hκ : ContDiffAt ℝ n (fun p : (ℝ × ℝ) × Space => p.1.2) z :=
    contDiffAt_snd.comp z contDiffAt_fst
  have htail := hκ.prodMk contDiffAt_snd
  exact hF.comp z ((ha.comp z (hs.prodMk htail)).prodMk htail)

private theorem phase_graph_pair_algebra (α κ b w R Fa Fκ D B : ℝ) (hw : w ≠ 0) :
    -2 * ((1 / w) * ((-α * (R / 2) / w) * Fa + Fκ) +
        (-α * (R / 2) / w) * ((1 / w) * Fa)) -
      4 * κ * (-α * (R / 2) / w) * ((-α * (R / 2) / w) * Fa + Fκ) -
        b * ((-α / w) * (B + Fa * ((-α / w) * D))) =
      (α * (2 * R - α * κ * R ^ 2 - α * b * D) / w ^ 2) * Fa -
        (2 * (1 - α * κ * R) / w) * Fκ + (α * b / w) * B := by
  field_simp
  ring

/-- The scaled Cartesian Lorentz pairing of the inverse phase and an arbitrary
profile in phase coordinates. The profile derivatives on the right are taken
before pullback. Here the chart parameter is exactly `λ = α L`. -/
theorem scaled_phaseGraph_lorentzPair {α L T : ℝ} {x : Space}
    {G a F : ℝ × ℝ × Space → ℝ}
    (hLam : 0 < α * L) (hLam₁ : α * L < 1) (hq : 0 < T + ‖x‖) (hx : x ≠ 0)
    (ha : let z := nullPlaneCoords (α * L) T ‖x‖
      ContDiffAt ℝ 1 a (z.1, z.2, (sphereNormalize x : Space)))
    (hG : let z := nullPlaneCoords (α * L) T ‖x‖
      let y := (z.1, z.2, (sphereNormalize x : Space))
      DifferentiableAt ℝ G (a y, y.2))
    (hw : let z := nullPlaneCoords (α * L) T ‖x‖
      let y := (z.1, z.2, (sphereNormalize x : Space))
      phaseGraphSlope α G (a y, y.2) ≠ 0)
    (hgraph : let z := nullPlaneCoords (α * L) T ‖x‖
      ∀ᶠ y in 𝓝 (z.1, z.2, (sphereNormalize x : Space)), a y + α * G (a y, y.2) = y.1)
    (hF : let z := nullPlaneCoords (α * L) T ‖x‖
      let y := (z.1, z.2, (sphereNormalize x : Space))
      ContDiffAt ℝ 1 F (a y, y.2)) :
    let z := nullPlaneCoords (α * L) T ‖x‖
    let ang := sphereNormalize x
    let a₀ := a (z.1, z.2, (ang : Space))
    let p := (a₀, z.2, (ang : Space))
    let w := phaseGraphSlope α G p
    let R := phaseGraphRadial G p
    let H := phaseGraphMetricNumerator α L G a₀ z.2 ang
    let b := nullAngularCoefficient (α * L) z.2
    let J := nullSphereRadius (α * L)
    (α * L) * (T + ‖x‖) ^ 2 *
        lorentzPair (nullPullback (α * L) (phaseGraphChartProfile a Prod.fst))
          (nullPullback (α * L) (phaseGraphChartProfile a F)) (-T) x =
      (α * H / w ^ 2) * fderiv ℝ F p (1, 0, 0) -
        (2 * (1 - α * z.2 * R) / w) * fderiv ℝ F p (0, 1, 0) +
        (α * b / w) * inner ℝ (phaseGraphAngularGradient J G a₀ z.2 ang)
          (phaseGraphAngularGradient J F a₀ z.2 ang) := by
  let z := nullPlaneCoords (α * L) T ‖x‖
  let ang := sphereNormalize x
  let y : ℝ × ℝ × Space := (z.1, z.2, (ang : Space))
  let p : ℝ × ℝ × Space := (a y, y.2)
  let w := phaseGraphSlope α G p
  let R := phaseGraphRadial G p
  let J := nullSphereRadius (α * L)
  let b := nullAngularCoefficient (α * L) z.2
  let g := phaseGraphAngularGradient J G (a y) z.2 ang
  let f := phaseGraphAngularGradient J F (a y) z.2 ang
  let Fa := fderiv ℝ F p (1, 0, 0)
  let Fκ := fderiv ℝ F p (0, 1, 0)
  let A := phaseGraphChartProfile a Prod.fst
  let K := phaseGraphChartProfile a F
  have ha' : DifferentiableAt ℝ a y := ha.differentiableAt_one
  have hF' : DifferentiableAt ℝ F p := hF.differentiableAt_one
  have hA : ContDiffAt ℝ 1 A (z, (ang : Space)) :=
    contDiffAt_phaseGraphChartProfile ha contDiffAt_fst
  have hK : ContDiffAt ℝ 1 K (z, (ang : Space)) :=
    contDiffAt_phaseGraphChartProfile ha hF
  have hs : fderiv ℝ a y (1, 0, 0) = 1 / w := by
    rw [fderiv_phase_graph_inverse_apply ha' hG hw hgraph,
      show ((0, (0, 0)) : ℝ × ℝ × Space) = 0 from rfl, map_zero, mul_zero, sub_zero]
  have hk : fderiv ℝ a y (0, 1, 0) = -α * (R / 2) / w := by
    rw [fderiv_phase_graph_inverse_apply ha' hG hw hgraph]
    change (0 - α * fderiv ℝ G p (0, 1, 0)) / w = -α * (R / 2) / w
    congr 1
    dsimp [R, phaseGraphRadial]
    ring
  have hA_s : fderiv ℝ (fun u => A (u, (ang : Space))) z (1, 0) = 1 / w := by
    rw [fderiv_phaseGraphChartProfile_scalar_apply ha'
      (differentiableAt_fst (𝕜 := ℝ)) 1 0, hs, fderiv_fst]
    change (1 / w) * 1 + 0 * 0 = _
    ring
  have hA_κ : fderiv ℝ (fun u => A (u, (ang : Space))) z (0, 1) = -α * (R / 2) / w := by
    rw [fderiv_phaseGraphChartProfile_scalar_apply ha'
      (differentiableAt_fst (𝕜 := ℝ)) 0 1, hk, fderiv_fst]
    change (-α * (R / 2) / w) * 1 + 1 * 0 = _
    ring
  have hK_s : fderiv ℝ (fun u => K (u, (ang : Space))) z (1, 0) = (1 / w) * Fa := by
    rw [fderiv_phaseGraphChartProfile_scalar_apply ha' hF' 1 0, hs, zero_mul, add_zero]
  have hK_κ : fderiv ℝ (fun u => K (u, (ang : Space))) z (0, 1) =
      (-α * (R / 2) / w) * Fa + Fκ := by
    rw [fderiv_phaseGraphChartProfile_scalar_apply ha' hF' 0 1, hk, one_mul]
  have hA_ang : sphericalGradientAtRadius J (fun u => A (z, u)) ang =
      (-α / w) • g :=
    phaseGraphAngularGradient_inverse ha' hG hw hgraph
  have hK_ang : sphericalGradientAtRadius J (fun u => K (z, u)) ang =
      f + Fa • ((-α / w) • g) := by
    rw [sphericalGradientAtRadius_phaseGraphChartProfile ha' hF',
      phaseGraphAngularGradient_inverse ha' hG hw hgraph]
  have hp := scaled_nullPullback_lorentzPair hLam hLam₁ hq hx hA hK
  change (α * L) * (T + ‖x‖) ^ 2 * lorentzPair (nullPullback (α * L) A)
      (nullPullback (α * L) K) (-T) x = _
  rw [hp]
  change -2 * (_ * _ + _ * _) - 4 * z.2 * _ * _ -
      b * inner ℝ (sphericalGradientAtRadius J (fun u => A (z, u)) ang)
        (sphericalGradientAtRadius J (fun u => K (z, u)) ang) = _
  rw [hA_s, hA_κ, hK_s, hK_κ, hA_ang, hK_ang, real_inner_smul_left, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  exact phase_graph_pair_algebra α z.2 b w R Fa Fκ (‖g‖ ^ 2) (inner ℝ g f) hw

/-- The actual Cartesian Lorentz square of the inverse phase is
`H/(L q² w²)`. Its sign is exactly the sign of `H`, including at the light cone. -/
theorem phaseGraph_lorentzSquare {α L T : ℝ} {x : Space} {G a : ℝ × ℝ × Space → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hLam₁ : α * L < 1) (hq : 0 < T + ‖x‖) (hx : x ≠ 0)
    (ha : let z := nullPlaneCoords (α * L) T ‖x‖
      ContDiffAt ℝ 1 a (z.1, z.2, (sphereNormalize x : Space)))
    (hG : let z := nullPlaneCoords (α * L) T ‖x‖
      let y := (z.1, z.2, (sphereNormalize x : Space))
      DifferentiableAt ℝ G (a y, y.2))
    (hw : let z := nullPlaneCoords (α * L) T ‖x‖
      let y := (z.1, z.2, (sphereNormalize x : Space))
      phaseGraphSlope α G (a y, y.2) ≠ 0)
    (hgraph : let z := nullPlaneCoords (α * L) T ‖x‖
      ∀ᶠ y in 𝓝 (z.1, z.2, (sphereNormalize x : Space)), a y + α * G (a y, y.2) = y.1) :
    let z := nullPlaneCoords (α * L) T ‖x‖
    let ang := sphereNormalize x
    let a₀ := a (z.1, z.2, (ang : Space))
    let w := phaseGraphSlope α G (a₀, z.2, (ang : Space))
    let H := phaseGraphMetricNumerator α L G a₀ z.2 ang
    let M := phaseLorentzSquare (nullPullback (α * L) (phaseGraphChartProfile a Prod.fst)) (-T) x
    M = H / (L * (T + ‖x‖) ^ 2 * w ^ 2) ∧ (0 < M ↔ 0 < H) := by
  let z := nullPlaneCoords (α * L) T ‖x‖
  let ang := sphereNormalize x
  let p : ℝ × ℝ × Space := (a (z.1, z.2, (ang : Space)), z.2, (ang : Space))
  let w := phaseGraphSlope α G p
  let H := phaseGraphMetricNumerator α L G p.1 z.2 ang
  let M := phaseLorentzSquare (nullPullback (α * L) (phaseGraphChartProfile a Prod.fst)) (-T) x
  have h := scaled_phaseGraph_lorentzPair (F := Prod.fst) (mul_pos hα hL)
    hLam₁ hq hx ha hG hw hgraph contDiffAt_fst
  dsimp only at h
  rw [lorentz_pair_self, fderiv_fst] at h
  have hzero (J a₀ κ : ℝ) (ang : UnitSphere) :
      phaseGraphAngularGradient J (Prod.fst : ℝ × ℝ × Space → ℝ) a₀ κ ang = 0 := by
    apply ext_inner_right ℝ
    intro v
    rw [inner_phaseGraphAngularGradient J differentiableAt_fst, fderiv_fst, inner_zero_left]
    change J⁻¹ * 0 = 0
    exact mul_zero _
  rw [hzero, inner_zero_right, mul_zero, add_zero] at h
  change (α * L) * (T + ‖x‖) ^ 2 * M =
      (α * H / w ^ 2) * 1 - _ * 0 at h
  rw [mul_one, mul_zero, sub_zero] at h
  have hw₂ : 0 < w ^ 2 := sq_pos_of_ne_zero hw
  have hden := mul_pos (mul_pos hL (pow_pos hq 2)) hw₂
  have heq : M = H / (L * (T + ‖x‖) ^ 2 * w ^ 2) := by
    apply (eq_div_iff hden.ne').2
    apply (mul_left_cancel₀ hα.ne')
    calc
      α * (M * (L * (T + ‖x‖) ^ 2 * w ^ 2)) =
          ((α * L) * (T + ‖x‖) ^ 2 * M) * w ^ 2 := by ring
      _ = α * H := by rw [h, div_mul_cancel₀ _ hw₂.ne']
  refine ⟨heq, ?_⟩
  change 0 < M ↔ 0 < H
  rw [heq]
  exact div_pos_iff_of_pos_right hden

/-- A graph point with positive slope has a local `C²` inverse through the
specified phase value. There the Cartesian square and all scaled Cartesian
pairings are given by the graph data at that phase value. -/
theorem exists_phase_graph_inverse_at_with_metric {α L T a₀ : ℝ} {x : Space}
    {G : ℝ × ℝ × Space → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hLam₁ : α * L < 1) (hq : 0 < T + ‖x‖) (hx : x ≠ 0)
    (hG : let z := nullPlaneCoords (α * L) T ‖x‖
      ContDiffAt ℝ 2 G (a₀, z.2, (sphereNormalize x : Space)))
    (hbase : let z := nullPlaneCoords (α * L) T ‖x‖
      a₀ + α * G (a₀, z.2, (sphereNormalize x : Space)) = z.1)
    (hw : let z := nullPlaneCoords (α * L) T ‖x‖
      0 < phaseGraphSlope α G (a₀, z.2, (sphereNormalize x : Space))) :
    let z := nullPlaneCoords (α * L) T ‖x‖
    let ang := sphereNormalize x
    let y := (z.1, z.2, (ang : Space))
    let p := (a₀, z.2, (ang : Space))
    let w := phaseGraphSlope α G p
    let R := phaseGraphRadial G p
    let H := phaseGraphMetricNumerator α L G a₀ z.2 ang
    let b := nullAngularCoefficient (α * L) z.2
    let J := nullSphereRadius (α * L)
    ∃ a : ℝ × ℝ × Space → ℝ,
      let A := nullPullback (α * L) (phaseGraphChartProfile a Prod.fst)
      let M := phaseLorentzSquare A (-T) x
      a y = a₀ ∧ A (-T) x = a₀ ∧ ContDiffAt ℝ 2 a y ∧
        (∀ᶠ u in 𝓝 y, a u + α * G (a u, u.2) = u.1) ∧
        M = H / (L * (T + ‖x‖) ^ 2 * w ^ 2) ∧ (0 < M ↔ 0 < H) ∧
        ∀ F : ℝ × ℝ × Space → ℝ, ContDiffAt ℝ 1 F p →
          (α * L) * (T + ‖x‖) ^ 2 *
              lorentzPair A (nullPullback (α * L) (phaseGraphChartProfile a F)) (-T) x =
            (α * H / w ^ 2) * fderiv ℝ F p (1, 0, 0) -
              (2 * (1 - α * z.2 * R) / w) * fderiv ℝ F p (0, 1, 0) +
              (α * b / w) * inner ℝ (phaseGraphAngularGradient J G a₀ z.2 ang)
                (phaseGraphAngularGradient J F a₀ z.2 ang) := by
  let z := nullPlaneCoords (α * L) T ‖x‖
  let ang := sphereNormalize x
  let y : ℝ × ℝ × Space := (z.1, z.2, (ang : Space))
  let p : ℝ × ℝ × Space := (a₀, y.2)
  obtain ⟨a, ha₀, ha, hgraph, _⟩ :=
    exists_phase_graph_inverse_at (by simp) hG hbase hw.ne'
  have hpoint : (a y, y.2) = p := by rw [ha₀]
  have ha₁ : ContDiffAt ℝ 1 a y := ha.of_le (by simp)
  have hG' : DifferentiableAt ℝ G (a y, y.2) := by
    rw [hpoint]
    exact hG.differentiableAt (by simp)
  have hw' : phaseGraphSlope α G (a y, y.2) ≠ 0 := by
    rw [hpoint]
    exact hw.ne'
  have hMetric := phaseGraph_lorentzSquare hα hL hLam₁ hq hx ha₁ hG' hw' hgraph
  dsimp only at hMetric
  rw [ha₀] at hMetric
  have hA₀ : nullPullback (α * L) (phaseGraphChartProfile a Prod.fst) (-T) x = a₀ := by
    unfold nullPullback
    rw [neg_neg]
    exact ha₀
  refine ⟨a, ha₀, hA₀, ha, hgraph, hMetric.1, hMetric.2, fun F hF => ?_⟩
  have hF' : ContDiffAt ℝ 1 F (a y, y.2) := hpoint.symm ▸ hF
  have hPair := scaled_phaseGraph_lorentzPair (mul_pos hα hL) hLam₁ hq hx ha₁ hG' hw' hgraph hF'
  dsimp only at hPair
  rw [ha₀] at hPair
  exact hPair

end NLW
