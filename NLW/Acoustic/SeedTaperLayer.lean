module

public import NLW.Acoustic.SeedTaperGood
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The layer equation on the moving graphs

Section 4.2, (4.10) and (4.9). The coefficients of the layer equation are the gap `Γ`, the charge
`q_z` of mean zero, and remainders of relative size `ε`. The velocity is written as `u = R̂₀ (1 + ε
w)` with the logarithmic profile `R̂₀` ((4.11)), and the potential as `R̂₀` times a tail. The
residual of (4.10), multiplied by the two velocities in its denominators and divided by `R̂₀`, is
written as the expression `res` in `w` without reciprocals. This file defines `res` and proves
properties of its terms.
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

/-- The relative velocity `u/R̂₀ = 1 + ε w`. -/
@[expose] def SeedTaperAtlas.one (A : SeedTaperAtlas ι K) (w : K → Lift → ℝ) (k : K) (q : Lift) :
    ℝ := 1 + A.eps (A.base k) * w k q

theorem SeedTaperAtlas.Good.one {A : SeedTaperAtlas ι K} {w : K → Lift → ℝ} (hw : A.Good w) :
    A.Good (A.one w) :=
  (SeedTaperAtlas.Good.const A 1).add ((SeedTaperAtlas.Good.eps A).mul hw)

/-- The coefficients of the layer equation (Section 4.2). All functions are evaluated on the graph
`κ = B`. In terms of the graph speed `d_B = -B_r/ε²`, the inward velocity `R`, its radial derivative
`R_κ`, the tilt `𝒩_B(R)` of (3.18) and the scaled rotations `Y`: `d_B = 1 + ε speed`, `R = 1 + ε
velocity`, `R_κ = -1 + charge + ε slope`, `-𝒩_B(R)/ε² = gap + ε tilt`, `-Y²B/(4ε²) = charge + ε
curvature`, `Y B/ε² = transport`. The remainders are bounded coefficients in the sense of Section
4.2: they may grow like a power of `1 + |r|`. These relations explain the fields; the structure
itself does not assume them. -/
structure SeedTaperCoeff (A : SeedTaperAtlas ι K) where
  gap : K → Lift → ℝ
  charge : K → Lift → ℝ
  speed : K → Lift → ℝ
  velocity : K → Lift → ℝ
  slope : K → Lift → ℝ
  tilt : K → Lift → ℝ
  curvature : K → Lift → ℝ
  transport : Plane → K → Lift → ℝ
  gap_prop : SeedTaperGap A.toSeedTaperWindow gap
  gap_global : A.Global gap
  charge_good : A.Good charge
  speed_good : A.Good speed
  velocity_good : A.Good velocity
  slope_good : A.Good slope
  tilt_good : A.Good tilt
  curvature_good : A.Good curvature
  transport_good : ∀ a, A.Good (transport a)
  charge_mean : ∀ k, ∀ q ∈ A.dom k, seedTaperMean charge k q = 0

namespace SeedTaperCoeff

variable {A : SeedTaperAtlas ι K} (C : SeedTaperCoeff A)

/-- The leading velocity `R̂₀`. -/
@[expose] def root : K → Lift → ℝ := seedTaperRoot C.gap

/-- The reciprocal of `Γ + R̂₀`. -/
@[expose] def rate : K → Lift → ℝ := seedTaperRate C.gap

/-- The rotation derivatives of `log R̂₀`, divided by `ε`. -/
@[expose] def drift (a : Plane) : K → Lift → ℝ := A.slowRot a (seedTaperLog C.gap)

/-- A scaled rotation of a multiple of `R̂₀`, divided by `R̂₀`. -/
@[expose] def twist (a : Plane) (F : K → Lift → ℝ) (k : K) (q : Lift) : ℝ :=
  A.rot a F k q + A.eps (A.base k) * (C.drift a k q * F k q)

/-- The scaled spherical Laplacian of a multiple of `R̂₀`, divided by `R̂₀`. -/
@[expose] def lap (F : K → Lift → ℝ) (k : K) (q : Lift) : ℝ :=
  1 / 2 * ∑ a, C.twist a (C.twist a F) k q

/-- The pairing of the graph gradient with the gradient of a multiple of `R̂₀`, divided by `R̂₀`. -/
@[expose] def pair (F : K → Lift → ℝ) (k : K) (q : Lift) : ℝ :=
  1 / 2 * ∑ a, C.transport a k q * C.twist a F k q

/-- The product of the inward velocity and the velocity of the layer. -/
@[expose] def den (w : K → Lift → ℝ) (k : K) (q : Lift) : ℝ :=
  (1 + A.eps (A.base k) * C.velocity k q) * ((1 + A.eps (A.base k) * C.velocity k q) -
    A.eps (A.base k) ^ 2 * (C.root k q * A.one w k q))

/-- The potential of the layer divided by `R̂₀`. -/
@[expose] def pot (w : K → Lift → ℝ) : K → Lift → ℝ :=
  seedTaperTail A.toSeedTaperWindow C.gap fun k q ↦
    1 / 2 * (1 + A.eps (A.base k) * C.speed k q) * A.one w k q

/-- The residual of the layer equation for `u = R̂₀ (1 + ε w)`, multiplied by the product of the two
velocities and divided by `R̂₀`. -/
@[expose] def res (w : K → Lift → ℝ) (k : K) (q : Lift) : ℝ :=
  (C.den w k q * (C.gap k q + A.eps (A.base k) * C.tilt k q) + C.root k q * A.one w k q) *
      (C.rate k q * A.one w k q + A.eps (A.base k) * seedTaperDir ((1, 0), 0) w k q) +
    (1 + A.eps (A.base k) * C.speed k q) * C.den w k q *
      (seedTaperDir (seedTaperTimeDir A.time) w k q - 1 / 2 * C.pair (A.one w) k q) -
    1 / 2 * ((1 + A.eps (A.base k) * C.speed k q) * C.den w k q) * C.lap (C.pot w) k q +
    (1 + A.eps (A.base k) * C.speed k q) *
      (C.den w k q * (C.charge k q + A.eps (A.base k) * C.curvature k q) +
        (-1 + C.charge k q + A.eps (A.base k) * C.slope k q)) * A.one w k q

section Good

theorem root_good : A.Good C.root := ⟨C.gap_prop.root_class, C.gap_global.root⟩

theorem rate_good : A.Good C.rate := ⟨C.gap_prop.rate_class, C.gap_global.rate⟩

theorem log_good : A.Good (seedTaperLog C.gap) := ⟨C.gap_prop.log_class, C.gap_global.log⟩

theorem gap_good : A.Good C.gap := ⟨C.gap_prop.cls, C.gap_global⟩

theorem drift_good (a : Plane) : A.Good (C.drift a) := C.log_good.slowRot C.gap_prop.slow_log a

theorem drift_slow (a : Plane) : SeedTaperSlow A.toSeedTaperWindow (C.drift a) :=
  SeedTaperAtlas.slowRot_slow C.gap_prop.slow_log a

variable {C} {F G w : K → Lift → ℝ}

theorem twist_good (hF : A.Good F) (a : Plane) : A.Good (C.twist a F) :=
  (hF.rot a).add ((SeedTaperAtlas.Good.eps A).mul ((C.drift_good a).mul hF))

theorem lap_good (hF : A.Good F) : A.Good (C.lap F) :=
  (SeedTaperAtlas.Good.const A (1 / 2)).mul
    (SeedTaperAtlas.Good.sum _ fun a _ ↦ twist_good (twist_good hF a) a)

theorem pair_good (hF : A.Good F) : A.Good (C.pair F) :=
  (SeedTaperAtlas.Good.const A (1 / 2)).mul
    (SeedTaperAtlas.Good.sum _ fun a _ ↦ (C.transport_good a).mul (twist_good hF a))

theorem speed_one_good (C : SeedTaperCoeff A) :
    A.Good fun k q ↦ 1 + A.eps (A.base k) * C.speed k q :=
  (SeedTaperAtlas.Good.const A 1).add ((SeedTaperAtlas.Good.eps A).mul C.speed_good)

theorem tail_good (C : SeedTaperCoeff A) (hF : A.Good F) :
    A.Good (seedTaperTail A.toSeedTaperWindow C.gap F) := hF.tail C.gap_prop C.gap_global

theorem pot_good (hw : A.Good w) : A.Good (C.pot w) :=
  C.tail_good (((SeedTaperAtlas.Good.const A (1 / 2)).mul C.speed_one_good).mul hw.one)

end Good

section Linear

variable {C} {F G : K → Lift → ℝ}

theorem twist_congr (he : ∀ k, EqOn (G k) (F k) (A.dom k)) (a : Plane) (k : K) :
    EqOn (C.twist a G k) (C.twist a F k) (A.dom k) := fun q hq ↦ by
  simp only [twist, SeedTaperAtlas.rot_congr he a k hq, he k hq]

theorem lap_congr (he : ∀ k, EqOn (G k) (F k) (A.dom k)) (k : K) :
    EqOn (C.lap G k) (C.lap F k) (A.dom k) := fun _ hq ↦
  congrArg (1 / 2 * ·) (Finset.sum_congr rfl fun a _ ↦
    twist_congr (fun k ↦ twist_congr he a k) a k hq)

/-- The twisted rotations are linear, with coefficients depending on the
parameters. -/
theorem twist_add_mul (hF : A.Good F) (hG : A.Good G) (m : ℕ) (a : Plane) (k : K) :
    EqOn (C.twist a (fun k q ↦ F k q + A.eps (A.base k) ^ m * G k q) k)
      (fun q ↦ C.twist a F k q + A.eps (A.base k) ^ m * C.twist a G k q) (A.dom k) := by
  intro q hq
  have h1 := SeedTaperAtlas.rot_add (A := A) hF.reg
    ((SeedTaperAtlas.Good.eps_pow A m).mul hG).reg a hq
  have h2 := SeedTaperAtlas.rot_const_mul (A := A) hG.reg (fun k ↦ A.eps (A.base k) ^ m) a hq
  simp only [twist, h1, h2]
  ring

theorem lap_add_mul (hF : A.Good F) (hG : A.Good G) (m : ℕ) (k : K) :
    EqOn (C.lap (fun k q ↦ F k q + A.eps (A.base k) ^ m * G k q) k)
      (fun q ↦ C.lap F k q + A.eps (A.base k) ^ m * C.lap G k q) (A.dom k) := by
  intro q hq
  have h1 (a : Plane) : C.twist a (C.twist a
      (fun k q ↦ F k q + A.eps (A.base k) ^ m * G k q)) k q =
        C.twist a (C.twist a F) k q + A.eps (A.base k) ^ m * C.twist a (C.twist a G) k q :=
    (twist_congr (fun k ↦ twist_add_mul hF hG m a k) a k hq).trans
      (twist_add_mul (twist_good hF a) (twist_good hG a) m a k hq)
  simp only [lap, h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem pair_add_mul (hF : A.Good F) (hG : A.Good G) (m : ℕ) (k : K) :
    EqOn (C.pair (fun k q ↦ F k q + A.eps (A.base k) ^ m * G k q) k)
      (fun q ↦ C.pair F k q + A.eps (A.base k) ^ m * C.pair G k q) (A.dom k) := by
  intro q hq
  have h1 (a : Plane) : C.transport a k q * C.twist a
      (fun k q ↦ F k q + A.eps (A.base k) ^ m * G k q) k q =
        C.transport a k q * C.twist a F k q +
          A.eps (A.base k) ^ m * (C.transport a k q * C.twist a G k q) := by
    rw [twist_add_mul hF hG m a k hq]
    ring
  simp only [pair, h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem tail_congr (he : ∀ k, EqOn (G k) (F k) (A.dom k)) (k : K) :
    EqOn (seedTaperTail A.toSeedTaperWindow C.gap G k)
      (seedTaperTail A.toSeedTaperWindow C.gap F k) (A.dom k) := by
  intro q hq
  refine congrArg (_ * ·) (intervalIntegral.integral_congr fun s hs ↦ ?_)
  have hm : (((s, q.1.2), q.2) : Lift) ∈ A.dom k :=
    ⟨⟨ordConnected_Ioo.uIcc_subset (A.start_mem k) hq.1.1 hs, hq.1.2⟩, mem_univ _⟩
  exact congrArg (_ * ·) (he k hm)

theorem tail_add_mul (hF : A.Good F) (hG : A.Good G) (m : ℕ) (k : K) :
    EqOn (seedTaperTail A.toSeedTaperWindow C.gap
        (fun k q ↦ F k q + A.eps (A.base k) ^ m * G k q) k)
      (fun q ↦ seedTaperTail A.toSeedTaperWindow C.gap F k q +
        A.eps (A.base k) ^ m * seedTaperTail A.toSeedTaperWindow C.gap G k q) (A.dom k) := by
  intro q hq
  have h1 := (C.root_good.mul hF).reg.intervalIntegrable_line hq (A.start_mem k) hq.1.1
  have h2 := (C.root_good.mul hG).reg.intervalIntegrable_line hq (A.start_mem k) hq.1.1
  have h3 := intervalIntegral.integral_add h1 (h2.const_mul (A.eps (A.base k) ^ m))
  rw [intervalIntegral.integral_const_mul] at h3
  have h4 : (fun s ↦ seedTaperRoot C.gap k ((s, q.1.2), q.2) *
      (F k ((s, q.1.2), q.2) + A.eps (A.base k) ^ m * G k ((s, q.1.2), q.2))) =
        fun s ↦ C.root k ((s, q.1.2), q.2) * F k ((s, q.1.2), q.2) +
          A.eps (A.base k) ^ m * (C.root k ((s, q.1.2), q.2) * G k ((s, q.1.2), q.2)) := by
    funext s
    unfold root
    ring
  simp only [seedTaperTail]
  rw [h4, h3]
  unfold root
  ring

end Linear

end SeedTaperCoeff

end NLW
