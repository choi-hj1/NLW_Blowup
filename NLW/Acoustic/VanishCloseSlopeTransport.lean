module

public import NLW.Acoustic.VanishCloseSlopeRadial
public import NLW.Acoustic.VanishClosePathEstRegular
public import NLW.Acoustic.GraphSignedNullArc
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The core cosine along the actual torus ray

The identity here is for a general graph; its radial specialization is the second equation of
(7.25). Over an orbit of the time phases the limiting symbols are the symbols of a graph `G(s, y)`
in the similarity variable. The derivative of the cosine `VanishClosePathEstCosine` along the
controlled ray field is then exactly the scalar rate of `VanishCloseSlopeRate`, at a normalized
covector.

* `slopeGradient`, `slopeClock`: the first jet of the graph along the orbit.
* `SlopeSymbols`: the limiting symbols are those of `G` near a state.
* `fderiv_pathCosine_core_eq`: the identity.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "RayT" => TorusRayPhase Space

/-- The spatial gradient of a function of time and position. -/
@[expose] def slopeGradient (G : ST → ℝ) (z : ST) : Space :=
  (InnerProductSpace.toDual ℝ Space).symm
    ((fderiv ℝ G z).comp (ContinuousLinearMap.inr ℝ ℝ Space))

/-- The slope `1 + ∂ₛ G`. -/
@[expose] def slopeClock (G : ST → ℝ) (z : ST) : ℝ := 1 + fderiv ℝ G z (1, 0)

theorem inner_slopeGradient (G : ST → ℝ) (z : ST) (x : Space) :
    ⟪slopeGradient G z, x⟫_ℝ = fderiv ℝ G z (0, x) := InnerProductSpace.toDual_symm_apply

/-- The spatial Hessian of a function of time and position, as an operator. -/
@[expose] def slopeHessian (G : ST → ℝ) (z : ST) : Space →L[ℝ] Space :=
  (fderiv ℝ (slopeGradient G) z).comp (ContinuousLinearMap.inr ℝ ℝ Space)

/-- The time derivative of the spatial gradient. -/
@[expose] def slopeMixed (G : ST → ℝ) (z : ST) : Space := fderiv ℝ (slopeGradient G) z (1, 0)

section Jets

variable {G : ST → ℝ} {z : ST} (hG : ContDiffAt ℝ 2 G z)

include hG

theorem differentiableAt_slopeGradient : DifferentiableAt ℝ (slopeGradient G) z := by
  have h : ContDiffAt ℝ 1 (slopeGradient G) z :=
    (InnerProductSpace.toDual ℝ Space).symm.contDiff.contDiffAt.comp _
      ((hG.fderiv_right (m := 1) (by norm_num)).clm_comp contDiffAt_const)
  exact h.differentiableAt (by simp)

theorem inner_fderiv_slopeGradient (u : ST) (x : Space) :
    ⟪fderiv ℝ (slopeGradient G) z u, x⟫_ℝ = fderiv ℝ (fderiv ℝ G) z u (0, x) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ G) z :=
    (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h₁ := (differentiableAt_slopeGradient hG).hasFDerivAt.inner ℝ (hasFDerivAt_const x z)
  have h₂ : HasFDerivAt (fun z ↦ ⟪slopeGradient G z, x⟫_ℝ)
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), x)).comp (fderiv ℝ (fderiv ℝ G) z)) z := by
    have h := (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), x)).hasFDerivAt.comp z hd.hasFDerivAt
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ inner_slopeGradient G z x)
  have h := congrArg (fun T : ST →L[ℝ] ℝ ↦ T u) (h₁.unique h₂)
  simpa using h

theorem slopeHessian_symm (u v : Space) :
    ⟪slopeHessian G z u, v⟫_ℝ = ⟪u, slopeHessian G z v⟫_ℝ := by
  rw [real_inner_comm _ u]
  change ⟪fderiv ℝ (slopeGradient G) z (0, u), v⟫_ℝ = ⟪fderiv ℝ (slopeGradient G) z (0, v), u⟫_ℝ
  rw [inner_fderiv_slopeGradient hG, inner_fderiv_slopeGradient hG]
  exact (hG.isSymmSndFDerivAt (by simp)).eq _ _

theorem hasFDerivAt_slopeClock : DifferentiableAt ℝ (slopeClock G) z ∧
    ∀ x : Space, fderiv ℝ (slopeClock G) z (0, x) = ⟪slopeMixed G z, x⟫_ℝ := by
  have hd : DifferentiableAt ℝ (fderiv ℝ G) z :=
    (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h : HasFDerivAt (slopeClock G)
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Space))).comp (fderiv ℝ (fderiv ℝ G) z)) z :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : Space))).hasFDerivAt.comp z
      hd.hasFDerivAt).const_add 1
  refine ⟨h.differentiableAt, fun x ↦ ?_⟩
  rw [h.fderiv]
  change fderiv ℝ (fderiv ℝ G) z (0, x) (1, 0) = _
  rw [slopeMixed, inner_fderiv_slopeGradient hG]
  exact (hG.isSymmSndFDerivAt (by simp)).eq _ _

end Jets

theorem kleinPair_self_pos {y : Space} (hy : ‖y‖ < 1) {p : Space} (hp : p ≠ 0) :
    0 < kleinPair y p p := by
  have hs := one_sub_norm_sq_pos hy
  have hn : 0 < ‖p‖ ^ 2 := pow_pos (norm_pos_iff.mpr hp) 2
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm y p) 2
  rw [sq_abs, mul_pow] at h
  refine mul_pos hs ?_
  rw [real_inner_self_eq_norm_sq, ← pow_two]
  linarith only [h, mul_pos hs hn]

/-- The hyperbolic radius has a unit differential. -/
theorem kleinPair_pathCoreGradient {y : Space} (hy₀ : y ≠ 0) (hy : ‖y‖ < 1) :
    kleinPair y (pathCoreGradient y) (pathCoreGradient y) = 1 := by
  have hs := (one_sub_norm_sq_pos hy).ne'
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy₀
  simp only [kleinPair, pathCoreGradient, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_self_eq_norm_sq]
  field_simp

variable {R : ℝ}

/-- Near the state `(p, y)`, over the orbit of the time phases through `p`, the limiting symbols are
the symbols of the graph `G` (7.10). -/
@[expose] def SlopeSymbols (L : GraphJoinPlateauLimitSymbols R) (p : TorusPhase) (G : ST → ℝ)
    (y : Space) : Prop :=
  ∀ᶠ z : ST in 𝓝 (0, y), 0 < slopeClock G z ∧
    0 < 1 - kleinPair z.2 (slopeGradient G z) (slopeGradient G z) ∧
    (∀ ζ, ⟪L.B (L.p₀, graphSignedTorusOrbit L.Ω p z.1, z.2), ζ⟫_ℝ =
      slopeClock G z * kleinPair z.2 (slopeGradient G z) ζ /
        (1 - kleinPair z.2 (slopeGradient G z) (slopeGradient G z))) ∧
    ∀ ζ η, ⟪L.b (L.p₀, graphSignedTorusOrbit L.Ω p z.1, z.2) ζ, η⟫_ℝ =
      slopeClock G z ^ 2 * (kleinPair z.2 (slopeGradient G z) ζ *
          kleinPair z.2 (slopeGradient G z) η +
        (1 - kleinPair z.2 (slopeGradient G z) (slopeGradient G z)) * kleinPair z.2 ζ η) /
          (1 - kleinPair z.2 (slopeGradient G z) (slopeGradient G z)) ^ 2

/-- The magnitude symbol from the inverse metric in hyperbolic form. -/
private theorem sqrt_metric_eq {w W q : ℝ} (hw : 0 < w) (hW : 0 < W) :
    Real.sqrt (w ^ 2 * q / W ^ 2) = w * Real.sqrt q / W := by
  rw [Real.sqrt_div' _ (sq_nonneg W), Real.sqrt_sq hW.le, Real.sqrt_mul (sq_nonneg w),
    Real.sqrt_sq hw.le]

/-- **The core cosine along the ray field**, exactly, for a general graph `G`; the second equation
of (7.25) is its radial specialization. Here `a`, `S`, `ω` are the spatial gradient, the spatial
Hessian and the time derivative of the gradient of the graph, and `e`, `T` those of the hyperbolic
radius. The covector `ζ₀` has the stated normalization and is a positive multiple of the covector
`ζ` of the state. -/
theorem fderiv_pathCosine_core_eq (L : GraphJoinPlateauLimitSymbols R) {p : TorusPhase}
    (hp : p ∈ torusPhaseSet) {y : Space} (hyR : y ∈ closedBall (0 : Space) R) (hy₀ : y ≠ 0)
    (hy₁ : ‖y‖ < 1) {ζ : Space} (hζ : ζ ≠ 0) {G : ST → ℝ} (hG : ContDiffAt ℝ 2 G (0, y))
    (hsymb : SlopeSymbols L p G y) (δ v : ℝ) :
    let w := slopeClock G (0, y)
    let a := slopeGradient G (0, y)
    let e := pathCoreGradient y
    let H := kleinHess (slopeHessian G (0, y)) y a
    let N := kleinHess (fderiv ℝ pathCoreGradient y) y e
    let W := 1 - kleinPair y a a
    let V := kleinPair y a e
    let σ := Real.sqrt (V ^ 2 + W)
    ∃ ζ₀ : Space, kleinPair y a ζ₀ ^ 2 + (1 - kleinPair y a a) * kleinPair y ζ₀ ζ₀ =
        (1 - kleinPair y a a) ^ 2 ∧
      let M := kleinPair y a ζ₀ / W
      let P := kleinPair y e ζ₀ / W
      let n := (V * M + W * P) / σ
      L.pathCosine pathCoreCoordinate (p, y, ζ) = n ∧
      fderiv ℝ (L.pathCosine pathCoreCoordinate) (p, y, ζ)
          (torusRayVelocity L.k L.mom L.Ω δ (p, y, ζ) v) =
        w * coreRate V M P n σ W v (H ζ₀ ζ₀) (H a ζ₀) (H a a) (H e ζ₀) (H e a)
            (N ζ₀ ζ₀) (N a ζ₀) (N a a) +
          coreTimeRate V M P n σ W v (kleinPair y (slopeMixed G (0, y)) ζ₀)
            (kleinPair y (slopeMixed G (0, y)) a) (kleinPair y (slopeMixed G (0, y)) e) ∧
      ∃ c > (0 : ℝ), ζ₀ = c • ζ := by
  intro w a e H N W V σ
  let Ω := L.Ω
  let q : RayT := (p, y, ζ)
  -- the symbols at the state
  obtain ⟨hw, hW, hB₀, hb₀⟩ := hsymb.self_of_nhds
  change 0 < w at hw
  change 0 < W at hW
  have horb : graphSignedTorusOrbit L.Ω p 0 = p := graph_signed_torus_orbit_zero _ _
  simp only [horb] at hB₀ hb₀
  -- normalization of the covector
  let Q := kleinPair y a ζ ^ 2 + W * kleinPair y ζ ζ
  have hQ : 0 < Q := add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hW (kleinPair_self_pos hy₁ hζ))
  let D := Real.sqrt Q
  have hD : 0 < D := Real.sqrt_pos.mpr hQ
  have hD₂ : D ^ 2 = Q := Real.sq_sqrt hQ.le
  let κ := D / W
  have hκ : 0 < κ := div_pos hD hW
  let ζ₀ := κ⁻¹ • ζ
  have hζκ : ζ = κ • ζ₀ := by
    change ζ = κ • κ⁻¹ • ζ
    rw [smul_smul, mul_inv_cancel₀ hκ.ne', one_smul]
  have hsm (p : Space) : kleinPair y p ζ₀ = κ⁻¹ * kleinPair y p ζ := by
    rw [kleinPair_comm, kleinPair_smul_left, kleinPair_comm]
  have hnorm : kleinPair y a ζ₀ ^ 2 + W * kleinPair y ζ₀ ζ₀ = W ^ 2 := by
    rw [hsm a, kleinPair_smul_left, hsm ζ]
    have e₁ : (κ⁻¹ * kleinPair y a ζ) ^ 2 + W * (κ⁻¹ * (κ⁻¹ * kleinPair y ζ ζ)) =
        κ⁻¹ ^ 2 * D ^ 2 := by
      rw [hD₂]
      ring
    rw [e₁]
    change (D / W)⁻¹ ^ 2 * D ^ 2 = W ^ 2
    have := hD.ne'
    have := hW.ne'
    field_simp
  refine ⟨ζ₀, hnorm, ?_⟩
  intro M P n
  -- regularity of the symbols
  have hpos : 0 < ⟪L.b (L.p₀, p, y) ζ, ζ⟫_ℝ := L.inner_metric_pos hp hyR hζ
  have hsym (u v : Space) : ⟪L.b (L.p₀, p, y) u, v⟫_ℝ = ⟪u, L.b (L.p₀, p, y) v⟫_ℝ := by
    rw [real_inner_comm _ u, hb₀, hb₀, kleinPair_comm y u v]
    ring
  have hbd : ContDiffAt ℝ 1 (fun z : TorusPhase × Space ↦ L.b (L.p₀, z)) (p, y) :=
    ((L.smooth_metric.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  have hBd : ContDiffAt ℝ 1 (fun z : TorusPhase × Space ↦ L.B (L.p₀, z)) (p, y) :=
    ((L.smooth_drift.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)).contDiffAt
  have hkd : DifferentiableAt ℝ L.k q :=
    (contDiffAt_graph_hamiltonianK (q := q) hbd hpos).differentiableAt (by simp)
  have hmd : DifferentiableAt ℝ L.mom q :=
    (contDiffAt_graph_hamiltonianM (q := q) hBd).differentiableAt (by simp)
  have hkg : torusRayFiberGrad L.k q = (L.k q)⁻¹ • L.b (L.p₀, p, y) ζ :=
    torus_ray_fiberGrad_graph_hamiltonianK (q := q) (hbd.differentiableAt (by simp)) hsym hpos
  have hmg : torusRayFiberGrad L.mom q = L.B (L.p₀, p, y) :=
    torus_ray_fiberGrad_graph_hamiltonianM (q := q) (hBd.differentiableAt (by simp))
  have hkq : L.k q = w * D / W := by
    change Real.sqrt ⟪L.b (L.p₀, p, y) ζ, ζ⟫_ℝ = _
    rw [hb₀, ← pow_two]
    exact sqrt_metric_eq hw hW
  let S := slopeHessian G (0, y)
  let ω := slopeMixed G (0, y)
  let T := fderiv ℝ pathCoreGradient y
  let y' := torusRayFiberGrad L.k q - v • torusRayFiberGrad L.mom q
  let ζ' := -torusRayBaseGrad L.k q + v • torusRayBaseGrad L.mom q + (δ * v) • ζ
  let FA := w * (M - v) / W
  let FB := w / (2 * W)
  let FW := -(w * (1 + M ^ 2 - 2 * v * M) / (2 * W))
  let u := kleinDual y (FA • a + (2 * FB) • ζ₀)
  -- the base velocity
  have hy' : y' = u := by
    refine ext_inner_right ℝ fun η ↦ ?_
    change ⟪torusRayFiberGrad L.k q - v • torusRayFiberGrad L.mom q, η⟫_ℝ = _
    rw [hkg, hmg, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hb₀, hB₀, hkq,
      inner_kleinDual, kleinPair_add_left, kleinPair_smul_left, kleinPair_smul_left,
      show kleinPair y ζ₀ η = κ⁻¹ * kleinPair y ζ η from kleinPair_smul_left _ _ _ _]
    have hMD : M = kleinPair y a ζ / D := by
      change kleinPair y a ζ₀ / W = _
      rw [hsm]
      change (D / W)⁻¹ * _ / W = _
      have := hD.ne'
      have := hW.ne'
      field_simp
    change (w * D / W)⁻¹ * (w ^ 2 * (kleinPair y a ζ * kleinPair y a η +
        W * kleinPair y ζ η) / W ^ 2) - v * (w * kleinPair y a η / W) =
      w * (M - v) / W * kleinPair y a η + 2 * (w / (2 * W)) * ((D / W)⁻¹ * kleinPair y ζ η)
    rw [hMD]
    have := hD.ne'
    have := hW.ne'
    have := hw.ne'
    field_simp
    ring
  -- the fiber velocity
  have hline (x : Space) : HasDerivAt (fun s : ℝ ↦ ((0 : ℝ), y + s • x)) ((0 : ℝ), x) 0 := by
    have h := HasDerivAt.const_add y (HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) x)
    rw [one_smul] at h
    exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk h
  have hline₀ (x : Space) : ((0 : ℝ), y + (0 : ℝ) • x) = ((0 : ℝ), y) := by
    rw [zero_smul, add_zero]
  have hζ' (x : Space) : ⟪κ⁻¹ • ζ', x⟫_ℝ =
      -(FA * (kleinPair y (S x) ζ₀ + kleinVar y x a ζ₀) + FB * kleinVar y x ζ₀ ζ₀ +
        FW * -(2 * kleinPair y (S x) a + kleinVar y x a a) + (1 - v * M) * ⟪ω, x⟫_ℝ) +
          δ * v * ⟪ζ₀, x⟫_ℝ := by
    have da : HasDerivAt (fun s : ℝ ↦ slopeGradient G (0, y + s • x)) (S x) 0 := by
      have h := (differentiableAt_slopeGradient hG).hasFDerivAt
      rw [← hline₀ x] at h
      have h' := h.comp_hasDerivAt (0 : ℝ) (hline x)
      rwa [hline₀ x] at h'
    have dw : HasDerivAt (fun s : ℝ ↦ slopeClock G (0, y + s • x)) ⟪ω, x⟫_ℝ 0 := by
      have h := (hasFDerivAt_slopeClock hG).1.hasFDerivAt
      rw [← hline₀ x] at h
      have h' := h.comp_hasDerivAt (0 : ℝ) (hline x)
      rwa [hline₀ x, (hasFDerivAt_slopeClock hG).2] at h'
    have hF := hasDerivAt_kleinHamiltonian (y := y) (x := x) (ζ := ζ₀) (v := v)
      (a₀ := a) (w₀ := w) hκ
      (by rw [hline₀]) (by rw [hline₀]) hW hnorm da dw
    have hcurve : HasDerivAt (fun s : ℝ ↦ ((p, y + s • x, ζ) : RayT)) (0, x, 0) 0 :=
      (hasDerivAt_const (0 : ℝ) p).prodMk ((hasDerivAt_snd_line y x).prodMk (hasDerivAt_const _ ζ))
    have hc₀ : ((p, y + (0 : ℝ) • x, ζ) : RayT) = q := by rw [zero_smul, add_zero]
    have hk' : HasDerivAt (fun s : ℝ ↦ L.k (p, y + s • x, ζ)) (fderiv ℝ L.k q (0, x, 0)) 0 := by
      have h := hkd.hasFDerivAt
      rw [← hc₀] at h
      have h' := h.comp_hasDerivAt (0 : ℝ) hcurve
      rwa [hc₀] at h'
    have hm' : HasDerivAt (fun s : ℝ ↦ L.mom (p, y + s • x, ζ)) (fderiv ℝ L.mom q (0, x, 0)) 0 := by
      have h := hmd.hasFDerivAt
      rw [← hc₀] at h
      have h' := h.comp_hasDerivAt (0 : ℝ) hcurve
      rwa [hc₀] at h'
    have heq : (fun s : ℝ ↦ L.k (p, y + s • x, ζ) - v * L.mom (p, y + s • x, ζ)) =ᶠ[𝓝 0]
        fun s ↦ kleinLength (slopeClock G (0, y + s • x)) (y + s • x)
            (slopeGradient G (0, y + s • x)) (κ • ζ₀) -
          v * kleinSpeed (slopeClock G (0, y + s • x)) (y + s • x)
            (slopeGradient G (0, y + s • x)) (κ • ζ₀) := by
      have hc := (hline x).continuousAt
      rw [ContinuousAt, hline₀] at hc
      filter_upwards [hc.eventually hsymb] with s hs
      obtain ⟨hw, hW, hB, hb⟩ := hs
      simp only [horb] at hB hb
      rw [← hζκ]
      congr 1
      · change Real.sqrt ⟪L.b (L.p₀, p, y + s • x) ζ, ζ⟫_ℝ = _
        rw [hb, ← pow_two]
        exact sqrt_metric_eq hw hW
      · change v * ⟪L.B (L.p₀, p, y + s • x), ζ⟫_ℝ = _
        rw [hB]
        rfl
    have huniq := (HasDerivAt.sub hk' (HasDerivAt.const_mul v hm')).unique
      (hF.congr_of_eventuallyEq heq)
    have e₁ : ⟪ζ', x⟫_ℝ = -(fderiv ℝ L.k q (0, x, 0) - v * fderiv ℝ L.mom q (0, x, 0)) +
        δ * v * ⟪ζ, x⟫_ℝ := by
      change ⟪-torusRayBaseGrad L.k q + v • torusRayBaseGrad L.mom q + (δ * v) • ζ, x⟫_ℝ = _
      rw [inner_add_left, inner_add_left, inner_neg_left, real_inner_smul_left,
        real_inner_smul_left, torus_ray_inner_baseGrad, torus_ray_inner_baseGrad]
      ring
    have e₂ : ⟪ζ₀, x⟫_ℝ = κ⁻¹ * ⟪ζ, x⟫_ℝ := real_inner_smul_left _ _ _
    rw [real_inner_smul_left, e₁, huniq, e₂]
    have := hκ.ne'
    change κ⁻¹ * (-(κ * (FA * (kleinPair y (S x) ζ₀ + kleinVar y x a ζ₀) +
      FB * kleinVar y x ζ₀ ζ₀ + FW * -(2 * kleinPair y (S x) a + kleinVar y x a a) +
        (1 - v * M) * ⟪ω, x⟫_ℝ)) + δ * v * ⟪ζ, x⟫_ℝ) = _
    field_simp
  -- the curve
  have hvel : torusRayVelocity L.k L.mom L.Ω δ q v =
      (-v • torusAngularVelocity L.Ω p, u, ζ') := by
    rw [torusRayVelocity_apply, ← hy']
  have dτ : HasDerivAt (fun s : ℝ ↦ -v * s) (-v) 0 := by
    have h := HasDerivAt.const_mul (-v) (hasDerivAt_id (0 : ℝ))
    rwa [mul_one] at h
  have dY : HasDerivAt (fun s : ℝ ↦ y + s • u) u 0 := hasDerivAt_snd_line y u
  have dZ : HasDerivAt (fun s : ℝ ↦ ζ + s • ζ') ζ' 0 := hasDerivAt_snd_line ζ ζ'
  have dorb : HasDerivAt (fun s : ℝ ↦ graphSignedTorusOrbit L.Ω p (-v * s))
      (-v • torusAngularVelocity L.Ω p) 0 := by
    have h := hasDerivAt_graph_signed_torus_orbit L.Ω p (-v * 0)
    have h' := HasDerivAt.scomp (0 : ℝ) h dτ
    rwa [mul_zero, horb] at h'
  let Γ : ℝ → RayT := fun s ↦ (graphSignedTorusOrbit L.Ω p (-v * s), y + s • u, ζ + s • ζ')
  have hΓ₀ : Γ 0 = q := by
    change (graphSignedTorusOrbit L.Ω p (-v * 0), y + (0 : ℝ) • u, ζ + (0 : ℝ) • ζ') = _
    rw [mul_zero, horb, zero_smul, add_zero, zero_smul, add_zero]
  have dΓ : HasDerivAt Γ (torusRayVelocity L.k L.mom L.Ω δ q v) 0 := by
    rw [hvel]
    exact dorb.prodMk (dY.prodMk dZ)
  let z : ℝ → ST := fun s ↦ (-v * s, y + s • u)
  have dz : HasDerivAt z (-v, u) 0 := dτ.prodMk dY
  have hz₀ : z 0 = (0, y) := by
    change (-v * 0, y + (0 : ℝ) • u) = _
    rw [mul_zero, zero_smul, add_zero]
  -- the cosine near the state
  have hncos : ∀ᶠ s in 𝓝 (0 : ℝ), L.pathCosine pathCoreCoordinate (Γ s) =
      kleinCosine (y + s • u) (slopeGradient G (z s)) (pathCoreGradient (y + s • u))
        (κ⁻¹ • (ζ + s • ζ')) := by
    have hc := dz.continuousAt
    rw [ContinuousAt, hz₀] at hc
    have hYc := dY.continuousAt
    rw [ContinuousAt, zero_smul, add_zero] at hYc
    filter_upwards [hc.eventually hsymb, hYc.eventually (isOpen_ne.mem_nhds hy₀),
      hYc.norm.eventually (Iio_mem_nhds hy₁)] with s hs h₀ h₁
    obtain ⟨hw, hW, -, hb⟩ := hs
    rw [kleinCosine_smul (inv_pos.mpr hκ)]
    have h₀' : y + s • u ≠ 0 := h₀
    have h₁' : ‖y + s • u‖ < 1 := h₁
    have hg : GraphJoinPlateauLimitSymbols.pathGradient pathCoreCoordinate ((Γ s).1, (Γ s).2.1) =
        pathCoreGradient (y + s • u) := by
      refine ext_inner_right ℝ fun η ↦ ?_
      rw [GraphJoinPlateauLimitSymbols.inner_pathGradient]
      change fderiv ℝ pathCoreCoordinate (graphSignedTorusOrbit L.Ω p (-v * s), y + s • u)
        (0, η) = _
      rw [(hasFDerivAt_pathCoreCoordinate (z := (graphSignedTorusOrbit L.Ω p (-v * s), y + s • u))
        h₀' h₁').2, pathCoreGradient, real_inner_smul_left]
      ring
    rw [GraphJoinPlateauLimitSymbols.pathCosine, GraphJoinPlateauLimitSymbols.pathGradientSq, hg]
    change ⟪L.b (L.p₀, graphSignedTorusOrbit L.Ω p (-v * s), y + s • u) (ζ + s • ζ'),
        pathCoreGradient (y + s • u)⟫_ℝ /
      (Real.sqrt ⟪L.b (L.p₀, graphSignedTorusOrbit L.Ω p (-v * s), y + s • u) (ζ + s • ζ'),
        ζ + s • ζ'⟫_ℝ * Real.sqrt ⟪L.b (L.p₀, graphSignedTorusOrbit L.Ω p (-v * s), y + s • u)
          (pathCoreGradient (y + s • u)), pathCoreGradient (y + s • u)⟫_ℝ) = _
    rw [hb, hb, hb, kleinPair_pathCoreGradient h₀' h₁', mul_one, ← pow_two, ← pow_two,
      sqrt_metric_eq hw hW, sqrt_metric_eq hw hW, kleinCosine]
    rw [kleinPair_comm (y + s • u) (ζ + s • ζ') (pathCoreGradient (y + s • u))]
    change slopeClock G (z s) ^ 2 * _ / (1 - kleinPair (y + s • u) (slopeGradient G (z s))
      (slopeGradient G (z s))) ^ 2 / _ = _
    have h₂ := hw.ne'
    have h₃ : 1 - kleinPair (y + s • u) (slopeGradient G (z s)) (slopeGradient G (z s)) ≠ 0 :=
      hW.ne'
    rw [mul_comm (Real.sqrt (kleinPair (y + s • u) (slopeGradient G (z s))
      (pathCoreGradient (y + s • u)) ^ 2 + _))]
    rw [show ∀ (w W r₁ r₂ : ℝ), w * r₁ / W * (w * r₂ / W) = w ^ 2 / W ^ 2 * (r₁ * r₂) from
      fun w W r₁ r₂ ↦ by ring, mul_div_right_comm, mul_div_mul_left _ _
        (div_ne_zero (pow_ne_zero 2 h₂) (pow_ne_zero 2 h₃))]
  -- derivatives along the curve
  have da : HasDerivAt (fun s ↦ slopeGradient G (z s)) (S u - v • ω) 0 := by
    have h := (differentiableAt_slopeGradient hG).hasFDerivAt
    rw [← hz₀] at h
    have h' := h.comp_hasDerivAt (0 : ℝ) dz
    rw [hz₀] at h'
    refine h'.congr_deriv ?_
    change fderiv ℝ (slopeGradient G) (0, y) (-v, u) =
      fderiv ℝ (slopeGradient G) (0, y) (0, u) - v • fderiv ℝ (slopeGradient G) (0, y) (1, 0)
    rw [← map_smul, ← map_sub]
    congr 1
    ext <;> simp
  have hed : DifferentiableAt ℝ pathCoreGradient y := (hasFDerivAt_pathCoreGradient hy₀ hy₁).1
  have de : HasDerivAt (fun s : ℝ ↦ pathCoreGradient (y + s • u)) (T u) 0 := by
    have h := hed.hasFDerivAt
    have hy₂ : y + (0 : ℝ) • u = y := by rw [zero_smul, add_zero]
    rw [← hy₂] at h
    have h' := h.comp_hasDerivAt (0 : ℝ) dY
    rwa [hy₂] at h'
  have hTsym (u₁ u₂ : Space) : ⟪T u₁, u₂⟫_ℝ = ⟪u₁, T u₂⟫_ℝ := pathCoreGradient_symm hy₀ hy₁ u₁ u₂
  have dZ₀ : HasDerivAt (fun s : ℝ ↦ κ⁻¹ • (ζ + s • ζ')) (κ⁻¹ • ζ') 0 := by
    have h := HasDerivAt.const_smul κ⁻¹ dZ
    exact h
  have hYz : y + (0 : ℝ) • u = y := by rw [zero_smul, add_zero]
  have haz : slopeGradient G (z 0) = a := by rw [hz₀]
  have hez : pathCoreGradient (y + (0 : ℝ) • u) = e := by rw [hYz]
  have hZz : κ⁻¹ • (ζ + (0 : ℝ) • ζ') = ζ₀ := by rw [zero_smul, add_zero]
  have key := hasDerivAt_kleinCosine (S := S) (T := T) (y := y) (ω := ω) (ζ' := κ⁻¹ • ζ')
    (Y := fun s ↦ y + s • u) (a := fun s ↦ slopeGradient G (z s))
    (e := fun s ↦ pathCoreGradient (y + s • u)) (Z := fun s ↦ κ⁻¹ • (ζ + s • ζ'))
    (w := w) (v := v) (d := δ * v) (slopeHessian_symm hG) hTsym hYz
  simp only [haz, hez, hZz] at key
  obtain ⟨k₁, k₂⟩ := key hW hnorm dY da de dZ₀ hζ'
  have hcos₀ := hncos.self_of_nhds
  rw [hΓ₀, haz, hez, hZz, hYz] at hcos₀
  refine ⟨hcos₀.trans k₁, ?_, κ⁻¹, inv_pos.mpr hκ, rfl⟩
  -- the derivative of the cosine
  have hgne : GraphJoinPlateauLimitSymbols.pathGradient pathCoreCoordinate (p, y) ≠ 0 := by
    intro h
    have h₂ : fderiv ℝ pathCoreCoordinate (p, y) (0, y) = 0 := by
      rw [← GraphJoinPlateauLimitSymbols.inner_pathGradient, h, inner_zero_left]
    rw [(hasFDerivAt_pathCoreCoordinate (z := (p, y)) hy₀ hy₁).2] at h₂
    have hn := norm_pos_iff.mpr hy₀
    have hs := one_sub_norm_sq_pos hy₁
    have h₃ : 0 < (1 - ‖y‖ ^ 2)⁻¹ * (‖y‖⁻¹ * ⟪y, y⟫_ℝ) := by
      rw [real_inner_self_eq_norm_sq]
      positivity
    exact h₃.ne' h₂
  have hnd : DifferentiableAt ℝ (L.pathCosine pathCoreCoordinate) q :=
    (L.contDiffAt_pathCosine (q := q) hp hyR hζ (contDiffAt_pathCoreCoordinate hy₀ hy₁)
      hgne).differentiableAt (by simp)
  have hfd := hnd.hasFDerivAt
  rw [← hΓ₀] at hfd
  have h₁ := hfd.comp_hasDerivAt (0 : ℝ) dΓ
  rw [hΓ₀] at h₁
  exact h₁.unique (k₂.congr_of_eventuallyEq hncos)

end NLW
