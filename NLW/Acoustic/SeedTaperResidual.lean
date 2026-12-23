module

public import NLW.Acoustic.SeedTaperChain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The layer equation from the potential equation

Section 4.2, (4.10). This file defines the model equation in a chart with translated angles, the
graph data and the residual of the layer equation, and proves the derivatives of multiples of `R̂₀`
((4.11)) and the algebraic identity between the two residuals. The statement for the sum of an
inward and a layer potential on a moving graph is in `SeedTaperModel`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Plane" => Fin 3 × Fin 3

variable {ι K : Type*}

/-- The null direction. -/
@[expose] def seedTaperNull : Lift := ((1, 0), 0)

namespace SeedTaperAtlas

/-- The residual of the model equation (3.16) for a potential in a chart with translated angles:
`∂_Ω R/ε + (κ - 1/R) R_κ + Y²G/(2ε²) + 2L`, `R = 2 G_κ`, `Y = ε ∇_ω`. -/
@[expose] def model (A : SeedTaperAtlas ι K) (L : ι → ℝ) (G : K → Lift → ℝ) (k : K) (p : Lift) :
    ℝ :=
  let R := fun p ↦ 2 * fderiv ℝ (G k) p seedTaperNull
  fderiv ℝ R p (seedTaperTimeDir A.time) / A.eps (A.base k) +
    (p.1.1 - 1 / R p) * fderiv ℝ R p seedTaperNull +
    1 / (2 * A.eps (A.base k) ^ 2) * (1 / 2 * ∑ a, A.rot a (A.rot a G) k p) + 2 * L (A.base k)

end SeedTaperAtlas

/-- The graphs `κ = B` and the inward potential, with the coefficients of (4.10). The estimates
(4.9) are the statements that the coefficients of `C` are bounded. -/
structure SeedTaperGraph {A : SeedTaperAtlas ι K} (C : SeedTaperCoeff A) where
  /-- The function `(B - 1)/ε²`. -/
  rise : K → Lift → ℝ
  /-- The inward potential near the graphs. -/
  inward : K → Lift → ℝ
  rise_good : A.Good rise
  inward_smooth : ∀ k, ∀ q ∈ A.dom k, ContDiffAt ℝ ∞ (inward k)
    (seedTaperGraphMap (fun q ↦ 1 + A.eps (A.base k) ^ 2 * rise k q) q)
  speed_eq : ∀ k, ∀ q ∈ A.dom k,
    seedTaperDir seedTaperNull rise k q = -(1 + A.eps (A.base k) * C.speed k q)
  transport_eq : ∀ a k, ∀ q ∈ A.dom k, C.transport a k q = A.rot a rise k q
  curvature_eq : ∀ k, ∀ q ∈ A.dom k, 1 / 2 * ∑ a, A.rot a (C.transport a) k q =
    -4 * (C.charge k q + A.eps (A.base k) * C.curvature k q)
  velocity_eq : ∀ k, ∀ q ∈ A.dom k, 2 * fderiv ℝ (inward k)
    (seedTaperGraphMap (fun q ↦ 1 + A.eps (A.base k) ^ 2 * rise k q) q) seedTaperNull =
      1 + A.eps (A.base k) * C.velocity k q
  slope_eq : ∀ k, ∀ q ∈ A.dom k, 2 * fderiv ℝ (fun p ↦ fderiv ℝ (inward k) p seedTaperNull)
    (seedTaperGraphMap (fun q ↦ 1 + A.eps (A.base k) ^ 2 * rise k q) q) seedTaperNull =
      -1 + C.charge k q + A.eps (A.base k) * C.slope k q
  tilt_eq : ∀ k, ∀ q ∈ A.dom k, 1 + A.eps (A.base k) ^ 2 * rise k q -
    1 / (1 + A.eps (A.base k) * C.velocity k q) -
      A.eps (A.base k) * seedTaperDir (seedTaperTimeDir A.time) rise k q +
        A.eps (A.base k) ^ 2 / 4 * (1 / 2 * ∑ a, C.transport a k q ^ 2) =
          -A.eps (A.base k) ^ 2 * (C.gap k q + A.eps (A.base k) * C.tilt k q)

namespace SeedTaperCoeff

variable {A : SeedTaperAtlas ι K} (C : SeedTaperCoeff A)

/-- The velocity of the layer potential `R̂₀ H`, divided by `R̂₀`. -/
@[expose] def vel (H : K → Lift → ℝ) (k : K) (q : Lift) : ℝ :=
  2 * (1 + A.eps (A.base k) * C.speed k q)⁻¹ *
    (C.rate k q * H k q + seedTaperDir seedTaperNull H k q)

/-- The product of the two velocities, for the relative layer velocity `f`. -/
@[expose] def dens (f : K → Lift → ℝ) (k : K) (q : Lift) : ℝ :=
  (1 + A.eps (A.base k) * C.velocity k q) *
    (1 + A.eps (A.base k) * C.velocity k q - A.eps (A.base k) ^ 2 * (C.root k q * f k q))

/-- The residual of the layer equation for the potential `R̂₀ H` and its velocity `R̂₀ f`,
multiplied by the velocities and divided by `R̂₀`. -/
@[expose] def raw (f H : K → Lift → ℝ) (k : K) (q : Lift) : ℝ :=
  (C.dens f k q * (C.gap k q + A.eps (A.base k) * C.tilt k q) + C.root k q * f k q) *
      (C.rate k q * f k q + seedTaperDir seedTaperNull f k q) +
    (1 + A.eps (A.base k) * C.speed k q) * C.dens f k q *
      ((A.eps (A.base k))⁻¹ * seedTaperDir (seedTaperTimeDir A.time) f k q -
        1 / 2 * C.pair f k q) -
    1 / 2 * ((1 + A.eps (A.base k) * C.speed k q) * C.dens f k q) * C.lap H k q +
    (1 + A.eps (A.base k) * C.speed k q) *
      (C.dens f k q * (C.charge k q + A.eps (A.base k) * C.curvature k q) +
        (-1 + C.charge k q + A.eps (A.base k) * C.slope k q)) * f k q

variable {C} {F H f : K → Lift → ℝ}

/-- A scaled rotation of a multiple of the leading velocity. -/
theorem rot_root_mul (hF : A.Good F) (a : Plane) (k : K) :
    EqOn (A.rot a (fun k q ↦ C.root k q * F k q) k) (fun q ↦ C.root k q * C.twist a F k q)
      (A.dom k) := by
  intro q hq
  have h1 : A.rot a C.root k q = A.eps (A.base k) * (C.root k q * C.drift a k q) := by
    rw [SeedTaperAtlas.rot_eq_of_slow (F := C.root) C.gap_prop.slow_root C.root_good.reg a hq]
    refine congrArg (A.eps (A.base k) * ·) ?_
    have h2 (d : Lift) : seedTaperDir d C.root k q =
        C.root k q * seedTaperDir d (seedTaperLog C.gap) k q := by
      rw [C.gap_prop.dir_log d hq]
      exact C.gap_prop.dir_root d hq
    simp only [SeedTaperAtlas.slowRot, drift, h2]
    ring
  rw [SeedTaperAtlas.rot_mul C.root_good.reg hF.reg a hq, h1]
  simp only [twist]
  ring

theorem dir_root_mul (hF : A.Good F) (d : Lift) {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    seedTaperDir d (fun k q ↦ C.root k q * F k q) k q = C.root k q *
      (seedTaperDir d (seedTaperLog C.gap) k q * F k q + seedTaperDir d F k q) := by
  have h2 : seedTaperDir d C.root k q = C.root k q * seedTaperDir d (seedTaperLog C.gap) k q := by
    rw [C.gap_prop.dir_log d hq]
    exact C.gap_prop.dir_root d hq
  rw [seedTaperDir_mul C.root_good.reg hF.reg d hq, h2]
  ring

theorem dir_null_root_mul (hF : A.Good F) {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    seedTaperDir seedTaperNull (fun k q ↦ C.root k q * F k q) k q = C.root k q *
      (C.rate k q * F k q + seedTaperDir seedTaperNull F k q) := by
  rw [dir_root_mul hF _ hq, C.gap_prop.dir_log _ hq]
  have h1 : seedTaperDir seedTaperNull C.gap k q = 0 := C.gap_prop.dir_radial hq
  rw [h1]
  change _ * (((1 : ℝ) - _ * 0) * _ * _ + _) = _
  unfold rate
  ring

theorem dir_time_root_mul (hF : A.Good F) {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    seedTaperDir (seedTaperTimeDir A.time) (fun k q ↦ C.root k q * F k q) k q = C.root k q *
      seedTaperDir (seedTaperTimeDir A.time) F k q := by
  rw [dir_root_mul hF _ hq]
  have h1 : seedTaperDir (seedTaperTimeDir A.time) (seedTaperLog C.gap) k q = 0 :=
    C.gap_prop.slow_log.dir_fast C.log_good.reg _ hq
  rw [h1, zero_mul, zero_add]

/-- The algebraic identity between the two residuals. -/
theorem residual_algebra {e b db V V' d g U ρ f T P Λ Z S₂ X M : ℝ} (he : e ≠ 0) (hd : d ≠ 0)
    (hV : V ≠ 0) (hu : V - e ^ 2 * (U * f) ≠ 0)
    (htilt : 1 + e ^ 2 * b - 1 / V - e * db + e ^ 2 / 4 * S₂ = -e ^ 2 * g) :
    (X + (-e ^ 2 * (U * T) - e ^ 2 * db * (U * ρ / d))) / e +
        (1 + e ^ 2 * b - 1 / (V - e ^ 2 * (U * f))) * (V' + U * ρ / d) +
        1 / (2 * e ^ 2) * (M + e ^ 4 * (U * Λ + U * P + 1 / 2 * (U * f) * (-4 * Z) +
          S₂ * (U * ρ / (2 * d)))) =
      X / e + (1 + e ^ 2 * b - 1 / V) * V' + 1 / (2 * e ^ 2) * M -
        e ^ 2 * U * ((V * (V - e ^ 2 * (U * f)) * g + U * f) * ρ +
          d * (V * (V - e ^ 2 * (U * f))) * (e⁻¹ * T - 1 / 2 * P) -
          1 / 2 * (d * (V * (V - e ^ 2 * (U * f)))) * Λ +
          d * (V * (V - e ^ 2 * (U * f)) * Z + V') * f) / (d * (V * (V - e ^ 2 * (U * f)))) := by
  have h1 : db = (1 + e ^ 2 * b - 1 / V + e ^ 2 / 4 * S₂ + e ^ 2 * g) / e := by
    rw [eq_div_iff he]
    linarith only [htilt]
  rw [h1]
  generalize hD : V - e ^ 2 * (U * f) = D at hu ⊢
  have hUf : U * f = (V - D) / e ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 he)]
    linarith only [hD]
  have h2 : (1 + e ^ 2 * b - 1 / D) * (V' + U * ρ / d) - (1 + e ^ 2 * b - 1 / V) * V' =
      (1 + e ^ 2 * b - 1 / D) * (U * ρ / d) + (1 / V - 1 / D) * V' := by ring
  have h3 : 1 / V - 1 / D = -(e ^ 2 * (U * f)) / (V * D) := by
    rw [← hD]
    rw [hD]
    field_simp
    linarith only [hD]
  have h4 : e ^ 2 * U * ((V * D * g + U * f) * ρ + d * (V * D) * (e⁻¹ * T - 1 / 2 * P) -
      1 / 2 * (d * (V * D)) * Λ + d * (V * D * Z + V') * f) / (d * (V * D)) =
        e ^ 2 * U * g * ρ / d + e ^ 2 * (U * f) / (V * D) * (U * ρ / d) + e * (U * T) -
          e ^ 2 / 2 * (U * P) - e ^ 2 / 2 * (U * Λ) + e ^ 2 * (U * f) * Z +
            e ^ 2 * (U * f) / (V * D) * V' := by
    field_simp
    ring
  rw [h4]
  have h5 : (X + (-e ^ 2 * (U * T) - e ^ 2 * ((1 + e ^ 2 * b - 1 / V + e ^ 2 / 4 * S₂ +
      e ^ 2 * g) / e) * (U * ρ / d))) / e = X / e - e * (U * T) -
        (1 + e ^ 2 * b - 1 / V + e ^ 2 / 4 * S₂ + e ^ 2 * g) * (U * ρ / d) := by
    field_simp
    ring
  have h6 : 1 / (2 * e ^ 2) * (M + e ^ 4 * (U * Λ + U * P + 1 / 2 * (U * f) * (-4 * Z) +
      S₂ * (U * ρ / (2 * d)))) = 1 / (2 * e ^ 2) * M + e ^ 2 / 2 * (U * Λ + U * P -
        2 * (U * f) * Z) + e ^ 2 / 4 * S₂ * (U * ρ / d) := by
    field_simp
    ring
  rw [h5, h6]
  linear_combination h2 + (U * ρ / d + V') * h3

end SeedTaperCoeff

end NLW
