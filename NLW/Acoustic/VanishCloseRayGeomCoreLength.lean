module

public import NLW.Acoustic.VanishCloseSlopeTransport

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The expansion rate of a hyperbolic graph

(7.29). For a graph `G(s, y)` in the similarity variable whose symbols are the limiting symbols, the
rate `𝔢` of the magnitude is `-w_a / w - 2 (∇w, ∇G) / W + (w / W²) (D(U, U) - D(∇G, ∇G))`, where `D`
is the covariant Hessian for the hyperbolic metric and `U = ζ₀ + M ∇G` is the dual vector of the
normalized covector `ζ₀`. It is derived from the exact evolution of the hyperbolic pairings along a
ray with control one and without damping, because then the logarithm of the magnitude has the
derivative `𝔢`.

* `hasDerivAt_coreLength`: the scalar computation.
* `torusRayError_core_eq`: the identity.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "RayT" => TorusRayPhase Space

/-- The derivative of the magnitude `w √(A² + W B) / W` from the evolution of the pairings
`A = (a, ζ)`, `B = (ζ, ζ)`, `W = 1 - (a, a)` and of the slope `w`, for a covector normalized by
`A² + W B = W²`. The numbers `x₁`, `x₂`, `x₃` are the entries of the Hessian on `ζ`, `a`, and `t₁`,
`t₂` those of the time derivative of `a`. -/
theorem hasDerivAt_coreLength {A B W w : ℝ → ℝ} {s₀ M w₀ wa v d x₁ x₂ x₃ t₁ t₂ : ℝ}
    (hW : 0 < W s₀) (hw₀ : w s₀ = w₀) (hw : 0 < w₀) (hA : A s₀ = W s₀ * M)
    (hB : B s₀ = W s₀ * (1 - M ^ 2))
    (dA : HasDerivAt A (-v * t₁ + 2 * (w₀ / (2 * W s₀)) * x₁ +
      2 * -(w₀ * (1 + M ^ 2 - 2 * v * M) / (2 * W s₀)) * x₃ - (1 - v * M) * t₂ + d * A s₀) s₀)
    (dB : HasDerivAt B (-2 * (w₀ * (M - v) / W s₀) * x₁ +
      4 * -(w₀ * (1 + M ^ 2 - 2 * v * M) / (2 * W s₀)) * x₂ - 2 * (1 - v * M) * t₁ +
        2 * d * B s₀) s₀)
    (dW : HasDerivAt W (2 * v * t₂ - 2 * (w₀ * (M - v) / W s₀) * x₃ -
      4 * (w₀ / (2 * W s₀)) * x₂) s₀)
    (dw : HasDerivAt w (-v * wa + w₀ * (M - v) / W s₀ * t₂ + 2 * (w₀ / (2 * W s₀)) * t₁) s₀) :
    HasDerivAt (fun s ↦ w s * Real.sqrt (A s ^ 2 + W s * B s) / W s)
      ((d + v * (-(wa / w₀) - 2 * t₂ / W s₀ +
        w₀ / W s₀ ^ 2 * (x₁ + 2 * M * x₂ + (M ^ 2 - 1) * x₃))) * w₀) s₀ := by
  have hWne := hW.ne'
  have hq : A s₀ ^ 2 + W s₀ * B s₀ = W s₀ ^ 2 := by
    rw [hA, hB]
    ring
  have hr : Real.sqrt (A s₀ ^ 2 + W s₀ * B s₀) = W s₀ := by rw [hq, Real.sqrt_sq hW.le]
  have dD := HasDerivAt.sqrt (HasDerivAt.add (HasDerivAt.pow dA 2) (HasDerivAt.mul dW dB)) (by
    change A s₀ ^ 2 + W s₀ * B s₀ ≠ 0
    rw [hq]
    exact (pow_pos hW 2).ne')
  refine (HasDerivAt.div (HasDerivAt.mul dw dD) dW hWne).congr_deriv ?_
  simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, hr]
  rw [hw₀, hA, hB]
  have := hw.ne'
  field_simp
  ring

/-- The magnitude symbol from the inverse metric in hyperbolic form. -/
private theorem sqrt_metric_eq {w W q : ℝ} (hw : 0 < w) (hW : 0 < W) :
    Real.sqrt (w ^ 2 * q / W ^ 2) = w * Real.sqrt q / W := by
  rw [Real.sqrt_div' _ (sq_nonneg W), Real.sqrt_mul (sq_nonneg w), Real.sqrt_sq hw.le,
    Real.sqrt_sq hW.le]

variable {R : ℝ}

/-- **The expansion rate in the core**, (7.29), exactly, for a general graph `G` whose symbols are
the limiting symbols near the point `y` over the torus point `p`. The covector `ζ₀` is the positive
multiple of `ζ` with the stated normalization. -/
theorem torusRayError_core_eq (L : GraphJoinPlateauLimitSymbols R) {p : TorusPhase}
    (hp : p ∈ torusPhaseSet) {y : Space} (hyR : y ∈ closedBall (0 : Space) R)
    (hy₁ : ‖y‖ < 1) {ζ : Space} (hζ : ζ ≠ 0) {G : ST → ℝ} (hG : ContDiffAt ℝ 2 G (0, y))
    (hsymb : SlopeSymbols L p G y) :
    let w := slopeClock G (0, y)
    let a := slopeGradient G (0, y)
    let H := kleinHess (slopeHessian G (0, y)) y a
    let W := 1 - kleinPair y a a
    ∃ ζ₀ : Space, kleinPair y a ζ₀ ^ 2 + (1 - kleinPair y a a) * kleinPair y ζ₀ ζ₀ =
        (1 - kleinPair y a a) ^ 2 ∧
      let M := kleinPair y a ζ₀ / W
      torusRayError L.k L.mom L.Ω (p, y, ζ) =
        -(fderiv ℝ (slopeClock G) (0, y) (1, 0) / w) -
          2 * kleinPair y (slopeMixed G (0, y)) a / W +
            w / W ^ 2 * (H ζ₀ ζ₀ + 2 * M * H a ζ₀ + (M ^ 2 - 1) * H a a) := by
  intro w a H W
  obtain ⟨v, hv₁⟩ : ∃ v : ℝ, v = 1 := ⟨1, rfl⟩
  obtain ⟨δ, hδ₀⟩ : ∃ δ : ℝ, δ = 0 := ⟨0, rfl⟩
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
  intro M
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
  have dwz : HasDerivAt (fun s ↦ slopeClock G (z s))
      (-v * fderiv ℝ (slopeClock G) (0, y) (1, 0) + ⟪ω, u⟫_ℝ) 0 := by
    have h := (hasFDerivAt_slopeClock hG).1.hasFDerivAt
    rw [← hz₀] at h
    have h' := h.comp_hasDerivAt (0 : ℝ) dz
    rw [hz₀] at h'
    refine h'.congr_deriv ?_
    rw [← (hasFDerivAt_slopeClock hG).2, ← smul_eq_mul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  have hωu : ⟪ω, u⟫_ℝ = FA * kleinPair y ω a + 2 * FB * kleinPair y ω ζ₀ := by
    change ⟪ω, kleinDual y (FA • a + (2 * FB) • ζ₀)⟫_ℝ = _
    rw [inner_kleinDual_right, kleinPair_comm, kleinPair_add_left, kleinPair_smul_left,
      kleinPair_smul_left, kleinPair_comm y a, kleinPair_comm y ζ₀]
  have dZ₀ : HasDerivAt (fun s : ℝ ↦ κ⁻¹ • (ζ + s • ζ')) (κ⁻¹ • ζ') 0 :=
    HasDerivAt.const_smul κ⁻¹ dZ
  have hYz : y + (0 : ℝ) • u = y := by rw [zero_smul, add_zero]
  have haz : slopeGradient G (z 0) = a := by rw [hz₀]
  have hZz : κ⁻¹ • (ζ + (0 : ℝ) • ζ') = ζ₀ := by rw [zero_smul, add_zero]
  -- the evolution of the pairings
  have hSs := slopeHessian_symm hG
  obtain ⟨eA, eB, -, eW, -⟩ := klein_ray_evolution (T := S) (e := a) (FA := FA) (FB := FB)
    (FW := FW) (Fw := 1 - v * M) (v := v) (d := δ * v) (ζ' := κ⁻¹ • ζ') hSs hζ'
  have hHs := kleinHess_comm hSs y a
  have hA : kleinPair y a ζ₀ = W * M := by
    change _ = W * (kleinPair y a ζ₀ / W)
    have := hW.ne'
    field_simp
  have hB : kleinPair y ζ₀ ζ₀ = W * (1 - M ^ 2) := by
    have h : (W * M) ^ 2 + W * kleinPair y ζ₀ ζ₀ = W ^ 2 := by rw [← hA]; exact hnorm
    refine mul_left_cancel₀ hW.ne' ?_
    linear_combination h
  have dA := hasDerivAt_kleinPair dY da dZ₀
  have dB := hasDerivAt_kleinPair dY dZ₀ dZ₀
  have dW := HasDerivAt.const_sub 1 (hasDerivAt_kleinPair dY da da)
  simp only [hYz, haz, hZz] at dA dB dW
  have key := hasDerivAt_coreLength (A := fun s ↦ kleinPair (y + s • u) (slopeGradient G (z s))
      (κ⁻¹ • (ζ + s • ζ')))
    (B := fun s ↦ kleinPair (y + s • u) (κ⁻¹ • (ζ + s • ζ')) (κ⁻¹ • (ζ + s • ζ')))
    (W := fun s ↦ 1 - kleinPair (y + s • u) (slopeGradient G (z s)) (slopeGradient G (z s)))
    (w := fun s ↦ slopeClock G (z s)) (s₀ := 0) (M := M) (w₀ := w) (v := v) (d := δ * v)
    (x₁ := H ζ₀ ζ₀) (x₂ := H a ζ₀) (x₃ := H a a) (t₁ := kleinPair y ω ζ₀)
    (t₂ := kleinPair y ω a) (wa := fderiv ℝ (slopeClock G) (0, y) (1, 0))
  simp only [hYz, hZz, hz₀] at key
  have key := key hW rfl hw hA hB (dA.congr_deriv eA) (dB.congr_deriv (by
      rw [kleinPair_comm _ (κ⁻¹ • ζ'), ← two_mul]
      rw [hHs ζ₀ a] at eB
      exact eB))
    (dW.congr_deriv (by
      rw [kleinPair_comm _ a (S u - v • ω), ← two_mul]
      rw [hHs ζ₀ a] at eW
      exact eW))
    (dwz.congr_deriv (by rw [hωu]; ring))
  -- the magnitude along the curve
  have hkcurve : ∀ᶠ s in 𝓝 (0 : ℝ), L.k (Γ s) = κ * (slopeClock G (z s) *
      Real.sqrt (kleinPair (y + s • u) (slopeGradient G (z s)) (κ⁻¹ • (ζ + s • ζ')) ^ 2 +
        (1 - kleinPair (y + s • u) (slopeGradient G (z s)) (slopeGradient G (z s))) *
          kleinPair (y + s • u) (κ⁻¹ • (ζ + s • ζ')) (κ⁻¹ • (ζ + s • ζ'))) /
        (1 - kleinPair (y + s • u) (slopeGradient G (z s)) (slopeGradient G (z s)))) := by
    have hc := dz.continuousAt
    rw [ContinuousAt, hz₀] at hc
    filter_upwards [hc.eventually hsymb] with s hs
    obtain ⟨hw, hW, -, hb⟩ := hs
    change Real.sqrt ⟪L.b (L.p₀, graphSignedTorusOrbit L.Ω p (-v * s), y + s • u) (ζ + s • ζ'),
      ζ + s • ζ'⟫_ℝ = _
    rw [hb, ← pow_two, sqrt_metric_eq hw hW]
    change _ * Real.sqrt (kleinPair (y + s • u) _ _ ^ 2 + (1 - kleinPair (y + s • u) _ _) *
      kleinPair (y + s • u) _ _) / (1 - kleinPair (y + s • u) _ _) = _
    have h (p : Space) : kleinPair (y + s • u) p (κ⁻¹ • (ζ + s • ζ')) =
        κ⁻¹ * kleinPair (y + s • u) p (ζ + s • ζ') := by
      rw [kleinPair_comm, kleinPair_smul_left, kleinPair_comm]
    rw [h, h, kleinPair_smul_left]
    rw [show (κ⁻¹ * kleinPair (y + s • u) (slopeGradient G (z s)) (ζ + s • ζ')) ^ 2 +
        (1 - kleinPair (y + s • u) (slopeGradient G (z s)) (slopeGradient G (z s))) *
          (κ⁻¹ * (κ⁻¹ * kleinPair (y + s • u) (ζ + s • ζ') (ζ + s • ζ'))) =
        κ⁻¹ ^ 2 * (kleinPair (y + s • u) (slopeGradient G (z s)) (ζ + s • ζ') ^ 2 +
          (1 - kleinPair (y + s • u) (slopeGradient G (z s)) (slopeGradient G (z s))) *
            kleinPair (y + s • u) (ζ + s • ζ') (ζ + s • ζ')) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.mpr hκ).le]
    have := hκ.ne'
    field_simp
  have hkpos : 0 < L.k q := Real.sqrt_pos.mpr hpos
  have h₁ : HasDerivAt (fun s ↦ L.k (Γ s)) ((δ + torusRayError L.k L.mom L.Ω (Γ 0)) * v *
      L.k (Γ 0)) 0 := (hasDerivAt_torus_ray_magnitude_log L.Ω (q := Γ) (s := 0) (δ := δ) (v := v)
    (graph_hamiltonianK_pos_homogeneous _) (by rw [hΓ₀]; exact hkd) (by rw [hΓ₀]; exact hmd)
    (by rw [hΓ₀]; exact hkpos) (by rw [hΓ₀]; exact dΓ)).1
  have h₂ := h₁.unique ((HasDerivAt.const_mul κ key).congr_of_eventuallyEq hkcurve)
  rw [hΓ₀, hkq] at h₂
  have hκw : w * D / W = κ * w := by
    change w * D / W = D / W * w
    ring
  rw [hκw, hv₁, hδ₀] at h₂
  refine mul_right_cancel₀ (mul_pos hκ hw).ne' ?_
  rw [hv₁] at *
  linear_combination h₂

end NLW
