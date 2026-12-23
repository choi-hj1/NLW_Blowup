module

public import NLW.Acoustic.SeedTaperMoving
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The coefficients of the layer on the moving graph

Section 4.1, (4.9). This file proves the scalar cancellation of the terms which are linear in the
radius, and defines the remainders of the tilt, of the velocity and of the rotations. Assuming
`Small`, these remainders belong to the algebra of the layer. The identities for the tilt and the
slope on the graphs are in `SeedTaperMoveGraph`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Plane" => Fin 3 × Fin 3

/-- The cancellation in (4.9), in scalar form. -/
theorem seedTaper_tilt_algebra {e A v w₀ w₁ d₀ dA r Z a₁ a₂ a₃ a₅ To Tw h o₀ c₀ H p Su S₁ g : ℝ}
    (hv : 1 + e * v ≠ 0) (h1 : v = w₀ + e * w₁)
    (h2 : v = w₀ + e * A * (-1 + Z + e * a₂) + (e * A) ^ 2 * Tw)
    (h3 : dA = d₀ + -(e * r) * (Z + e * a₃) + (-(e * r)) ^ 2 * To + e * h)
    (h4 : w₀ - d₀ = e * a₁)
    (h5 : h = -(-a₁ - (o₀ + c₀) * Z + w₀ ^ 2 - 1 / 4 * Su - (g + e * a₅)))
    (h6 : A = -r + (o₀ + -(e * r) * p) + c₀ + e * H) :
    1 + e ^ 2 * A - 1 / (1 + e * v) - e * dA + e ^ 2 / 4 * (Su + e * S₁) =
      -e ^ 2 * (g + e * (a₅ - (r * a₃ - r ^ 2 * To + A * a₂ + A ^ 2 * Tw + Z * (H - r * p) -
        (2 * w₀ * w₁ + e * w₁ ^ 2) + v ^ 3 * (1 + e * v)⁻¹ + 1 / 4 * S₁))) := by
  have h7 : 1 / (1 + e * v) = 1 - e * v + e ^ 2 * v ^ 2 - e ^ 3 * (v ^ 3 * (1 + e * v)⁻¹) := by
    field_simp
    ring
  rw [h7]
  linear_combination e * h2 - e ^ 2 * (v + w₀ + e * w₁) * h1 - e * h3 + e * h4 - e ^ 2 * h5 +
    e ^ 2 * Z * h6

namespace SeedTaperTraces

variable {ι K : Type*} {S : SeedTaperAtlas ι K} {T : SeedTaperTraces S} {M hi ε₀ : ℝ} {hM : 0 < M}
  {hhi : 0 < hi} {hε₀ : ε₀ < 1}

local notation "𝔸" => SeedTaperAtlas.layer S M hi ε₀ hM hhi hε₀
local notation "𝕂" => {k // S.eps (S.base k) ≤ ε₀}

variable (T ε₀) in
/-- The difference quotient of the scaled rotations of the graphs. -/
@[expose] def rotRest (a : Plane) (k : 𝕂) (q : Lift) : ℝ :=
  -q.1.1 * S.evalAt (seedTaperAvg 0 (seedTaperDir ((1, 0), 0) (S.rot a T.outgoing)))
    (outArg S) k q + S.traceAt ε₀ (S.rot a T.correction) k q

variable (T ε₀) in
/-- The difference quotient of the squares of the scaled rotations. -/
@[expose] def rotRotRest (a : Plane) (k : 𝕂) (q : Lift) : ℝ :=
  -q.1.1 * S.evalAt (seedTaperAvg 0 (seedTaperDir ((1, 0), 0) (S.rot a (S.rot a T.outgoing))))
    (outArg S) k q + S.traceAt ε₀ (S.rot a (S.rot a T.correction)) k q

variable (T ε₀) in
/-- The velocity of the inward profile on the graphs. -/
@[expose] def moveVelocity : 𝕂 → Lift → ℝ := S.evalAt T.wave (T.inArg ε₀)

variable (T ε₀) in
/-- The remainder of the tilt in (4.9). -/
@[expose] def moveTilt (k : 𝕂) (q : Lift) : ℝ :=
  S.traceAt ε₀ T.mean k q - (q.1.1 * S.traceAt ε₀ T.outgoingSlope k q -
    q.1.1 ^ 2 * S.evalAt (seedTaperAvg 0 (seedTaperDir ((1, 0), 0) (seedTaperAvg 0
      (seedTaperDir ((1, 0), 0) (seedTaperDir (seedTaperTimeDir S.time) T.outgoing)))))
        (outArg S) k q + T.rise ε₀ k q * S.traceAt ε₀ T.slope k q +
    T.rise ε₀ k q ^ 2 * S.evalAt (seedTaperAvg 0 (seedTaperDir ((1, 0), 0) (seedTaperAvg 0
      (seedTaperDir ((1, 0), 0) T.wave)))) (T.inArg ε₀) k q +
    S.traceAt ε₀ T.charge k q * (S.traceAt ε₀ T.correction k q - q.1.1 *
      S.evalAt (seedTaperAvg 0 (seedTaperDir ((1, 0), 0) T.outgoing)) (outArg S) k q) -
    (2 * S.traceAt ε₀ T.wave k q * (T.rise ε₀ k q *
        S.evalAt (seedTaperAvg 0 (seedTaperDir ((1, 0), 0) T.wave)) (T.inArg ε₀) k q) +
      S.eps (S.base k.1) * (T.rise ε₀ k q *
        S.evalAt (seedTaperAvg 0 (seedTaperDir ((1, 0), 0) T.wave)) (T.inArg ε₀) k q) ^ 2) +
    moveVelocity T ε₀ k q ^ 3 * (1 + S.eps (S.base k.1) * moveVelocity T ε₀ k q)⁻¹ +
    1 / 4 * (1 / 2 * ∑ a, (2 * S.traceAt ε₀ (S.rot a T.outgoing) k q * rotRest T ε₀ a k q +
      S.eps (S.base k.1) * rotRest T ε₀ a k q ^ 2)))

variable (h : T.Small M hi ε₀ hM hhi hε₀)
include h

theorem Small.rotRest_good (a : Plane) : (𝔸).Good (rotRest T ε₀ a) :=
  ((𝔸).good_radius.neg.mul (h.out_good ((T.outgoing_good.rot a).dirR.avg 0))).add
    ((T.correction_good.rot a).traceAt T.lo_eq)

theorem Small.rotRotRest_good (a : Plane) : (𝔸).Good (rotRotRest T ε₀ a) :=
  ((𝔸).good_radius.neg.mul (h.out_good (((T.outgoing_good.rot a).rot a).dirR.avg 0))).add
    (((T.correction_good.rot a).rot a).traceAt T.lo_eq)

theorem Small.moveVelocity_good : (𝔸).Good (moveVelocity T ε₀) := h.in_good T.wave_good

omit h in
private theorem sq_good {F : 𝕂 → Lift → ℝ} (hF : (𝔸).Good F) :
    (𝔸).Good fun k q ↦ F k q ^ 2 := (hF.mul hF).congr fun _ _ _ ↦ sq _

theorem Small.moveTilt_good : (𝔸).Good (moveTilt T ε₀) := by
  have hc := SeedTaperAtlas.Good.const (𝔸)
  have he := SeedTaperAtlas.Good.eps (𝔸)
  have ht {F : K → Lift → ℝ} (hF : S.Good F) : (𝔸).Good (S.traceAt ε₀ F) := hF.traceAt T.lo_eq
  have hr := (𝔸).good_radius
  have hA := h.rise_good
  have hv := h.moveVelocity_good
  have hw := h.in_good (T.wave_good.dirR.avg 0)
  have hinv : (𝔸).Good fun k q ↦ (1 + S.eps (S.base k.1) * moveVelocity T ε₀ k q)⁻¹ :=
    ((hc 1).add (he.mul hv)).inv (by norm_num : (0 : ℝ) < 1 / 2) h.velocity_le
  have hv3 : (𝔸).Good fun k q ↦ moveVelocity T ε₀ k q ^ 3 :=
    ((hv.mul hv).mul hv).congr fun k q _ ↦ by ring
  have h1 := (hr.mul (ht T.outgoingSlope_good)).sub
    ((sq_good hr).mul (h.out_good (((T.outgoing_good.dirT.dirR.avg 0).dirR).avg 0)))
  have h2 := (h1.add (hA.mul (ht T.slope_good))).add ((sq_good hA).mul
    (h.in_good (((T.wave_good.dirR.avg 0).dirR).avg 0)))
  have h3 := h2.add ((ht T.charge_good).mul ((ht T.correction_good).sub
    (hr.mul (h.out_good (T.outgoing_good.dirR.avg 0)))))
  have h4 := h3.sub ((((hc 2).mul (ht T.wave_good)).mul (hA.mul hw)).add
    (he.mul (sq_good (hA.mul hw))))
  have h5 (a : Plane) := (((hc 2).mul (ht (T.outgoing_good.rot a))).mul (h.rotRest_good a)).add
    (he.mul (sq_good (h.rotRest_good a)))
  exact (ht T.mean_good).sub ((h4.add (hv3.mul hinv)).add ((hc (1 / 4)).mul ((hc (1 / 2)).mul
    (SeedTaperAtlas.Good.sum _ fun a _ ↦ h5 a))))

end SeedTaperTraces

end NLW
