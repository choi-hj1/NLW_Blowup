module

public import NLW.Acoustic.SeedTaperLayer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One correction of the layer

Section 4.2. Adding `ε^n s` to the relative velocity changes the residual of the layer equation by
`ε^n ∂_Ω s`, by `ε^(n+1)` times a linear expression in `s`, and by `ε^(n+2)` times a function of the
algebra, for `w` and `s` in the algebra. This is the Taylor formula used in the recursion. The
function `R̂₀` is that of (4.11).
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Plane" => Fin 3 × Fin 3

private theorem alg_radial (e x v U G t m w s wr sr : ℝ) :
    ((1 + e * v) * ((1 + e * v) - e ^ 2 * (U * (1 + e * (w + x * s)))) * (G + e * t) +
        U * (1 + e * (w + x * s))) * (m * (1 + e * (w + x * s)) + e * (wr + x * sr)) =
      ((1 + e * v) * ((1 + e * v) - e ^ 2 * (U * (1 + e * w))) * (G + e * t) +
        U * (1 + e * w)) * (m * (1 + e * w) + e * wr) +
      x * e * ((G + U) * (m * s + sr) + U * m * s) +
      x * e ^ 2 * (((2 * v + e * (v ^ 2 - (1 + e * v) * U * (1 + e * (w + x * s)))) * (G + e * t) +
          t + U * (w + x * s)) * (m * s + sr) + U * s * (m * w + wr) -
        e * ((1 + e * v) * U * s * (G + e * t) * (m * (1 + e * w) + e * wr))) := by
  ring

private theorem alg_time (e x v U d w s y ys : ℝ) :
    (1 + e * d) * ((1 + e * v) * ((1 + e * v) - e ^ 2 * (U * (1 + e * (w + x * s))))) *
        (y + x * ys) =
      (1 + e * d) * ((1 + e * v) * ((1 + e * v) - e ^ 2 * (U * (1 + e * w)))) * y +
      x * ys + x * e * ((d + 2 * v) * ys) +
      x * e ^ 2 * (((v ^ 2 - (1 + e * v) * U * (1 + e * (w + x * s))) +
          d * (2 * v + e * (v ^ 2 - (1 + e * v) * U * (1 + e * (w + x * s))))) * ys -
        e * ((1 + e * d) * (1 + e * v) * U * s * y)) := by
  ring

private theorem alg_slow (e x v U d w s y ys : ℝ) :
    (1 + e * d) * ((1 + e * v) * ((1 + e * v) - e ^ 2 * (U * (1 + e * (w + x * s))))) *
        (y + x * e * ys) =
      (1 + e * d) * ((1 + e * v) * ((1 + e * v) - e ^ 2 * (U * (1 + e * w)))) * y +
      x * e * ys +
      x * e ^ 2 * ((d + (1 + e * d) * (2 * v + e * (v ^ 2 - (1 + e * v) * U *
          (1 + e * (w + x * s))))) * ys -
        e * ((1 + e * d) * (1 + e * v) * U * s * y)) := by
  ring

private theorem alg_zeroth (e x v U d Z c₁ c₂ w s : ℝ) :
    (1 + e * d) * ((1 + e * v) * ((1 + e * v) - e ^ 2 * (U * (1 + e * (w + x * s)))) *
        (Z + e * c₁) + (-1 + Z + e * c₂)) * (1 + e * (w + x * s)) =
      (1 + e * d) * ((1 + e * v) * ((1 + e * v) - e ^ 2 * (U * (1 + e * w))) *
        (Z + e * c₁) + (-1 + Z + e * c₂)) * (1 + e * w) +
      x * e * ((-1 + 2 * Z) * s) +
      x * e ^ 2 * (s * (c₁ + c₂ + (2 * v + e * (v ^ 2 - (1 + e * v) * U *
          (1 + e * (w + x * s)))) * (Z + e * c₁) +
          d * ((1 + e * v) * ((1 + e * v) - e ^ 2 * (U * (1 + e * (w + x * s)))) *
            (Z + e * c₁) + (-1 + Z + e * c₂))) -
        e * ((1 + e * d) * (1 + e * v) * U * s * (Z + e * c₁) * (1 + e * w))) := by
  ring

namespace SeedTaperCoeff

variable {ι K : Type*} {A : SeedTaperAtlas ι K} (C : SeedTaperCoeff A)

/-- The potential of the correction `s`, divided by `R̂₀`. -/
@[expose] def halfPot (s : K → Lift → ℝ) : K → Lift → ℝ :=
  seedTaperTail A.toSeedTaperWindow C.gap fun k q ↦
    1 / 2 * (1 + A.eps (A.base k) * C.speed k q) * s k q

/-- The linear expression in the correction at the next order. -/
@[expose] def first (s : K → Lift → ℝ) (k : K) (q : Lift) : ℝ :=
  (C.gap k q + C.root k q) * (C.rate k q * s k q + seedTaperDir ((1, 0), 0) s k q) +
      C.root k q * C.rate k q * s k q +
    (C.speed k q + 2 * C.velocity k q) * seedTaperDir (seedTaperTimeDir A.time) s k q -
    1 / 2 * C.pair s k q - 1 / 2 * C.lap (C.halfPot s) k q + (-1 + 2 * C.charge k q) * s k q

variable {C} {w s : K → Lift → ℝ}

theorem halfPot_good (hs : A.Good s) : A.Good (C.halfPot s) :=
  C.tail_good (((SeedTaperAtlas.Good.const A (1 / 2)).mul C.speed_one_good).mul hs)

theorem first_good (hs : A.Good s) : A.Good (C.first s) := by
  have hc := SeedTaperAtlas.Good.const A
  have hG := C.gap_good.add C.root_good
  exact ((((((hG.mul ((C.rate_good.mul hs).add hs.dirR)).add
    ((C.root_good.mul C.rate_good).mul hs)).add
    ((C.speed_good.add ((hc 2).mul C.velocity_good)).mul hs.dirT)).sub
    ((hc (1 / 2)).mul (pair_good hs))).sub ((hc (1 / 2)).mul (lap_good (halfPot_good hs)))).add
    (((hc (-1)).add ((hc 2).mul C.charge_good)).mul hs))

/-- The coefficients of the corrected velocity. -/
private theorem parts (hw : A.Good w) (hs : A.Good s) (n : ℕ) {k : K} {q : Lift}
    (hq : q ∈ A.dom k) :
    let w' := fun k q ↦ w k q + A.eps (A.base k) ^ n * s k q
    seedTaperDir ((1, 0), 0) w' k q = seedTaperDir ((1, 0), 0) w k q +
        A.eps (A.base k) ^ n * seedTaperDir ((1, 0), 0) s k q ∧
      seedTaperDir (seedTaperTimeDir A.time) w' k q =
        seedTaperDir (seedTaperTimeDir A.time) w k q +
          A.eps (A.base k) ^ n * seedTaperDir (seedTaperTimeDir A.time) s k q ∧
      C.pair (A.one w') k q = C.pair (A.one w) k q +
        A.eps (A.base k) ^ n * A.eps (A.base k) * C.pair s k q ∧
      C.lap (C.pot w') k q = C.lap (C.pot w) k q +
        A.eps (A.base k) ^ n * A.eps (A.base k) * C.lap (C.halfPot s) k q := by
  intro w'
  have hdir (d : Lift) : seedTaperDir d w' k q = seedTaperDir d w k q +
      A.eps (A.base k) ^ n * seedTaperDir d s k q := by
    have h1 := seedTaperDir_add hw.reg ((SeedTaperAtlas.Good.eps_pow A n).mul hs).reg d hq
    rw [seedTaperDir_const_mul hs.reg (fun k ↦ A.eps (A.base k) ^ n) d hq] at h1
    exact h1
  have hone (k : K) : EqOn (A.one w' k) (fun q ↦ A.one w k q +
      A.eps (A.base k) ^ (n + 1) * s k q) (A.dom k) := fun q _ ↦ by
    simp only [SeedTaperAtlas.one, w', pow_succ]
    ring
  refine ⟨hdir _, hdir _, ?_, ?_⟩
  · have h1 : C.pair (A.one w') k q =
        C.pair (fun k q ↦ A.one w k q + A.eps (A.base k) ^ (n + 1) * s k q) k q :=
      congrArg (1 / 2 * ·) (Finset.sum_congr rfl fun a _ ↦
        congrArg (_ * ·) (twist_congr hone a k hq))
    rw [h1, pair_add_mul hw.one hs (n + 1) k hq, pow_succ]
  · have hP := ((SeedTaperAtlas.Good.const A (1 / 2)).mul C.speed_one_good)
    have h1 (k : K) : EqOn (C.pot w' k) (fun q ↦ C.pot w k q +
        A.eps (A.base k) ^ (n + 1) * C.halfPot s k q) (A.dom k) := by
      intro q hq
      refine Eq.trans ?_ (tail_add_mul (C := C) (hP.mul hw.one) (hP.mul hs) (n + 1) k hq)
      refine tail_congr (C := C) (fun k q hq ↦ ?_) k hq
      rw [hone k hq]
      ring
    rw [lap_congr h1 k hq, lap_add_mul (pot_good hw) (halfPot_good hs) (n + 1) k hq, pow_succ]

/-- The remainder of one correction. -/
private def rest (C : SeedTaperCoeff A) (n : ℕ) (w s : K → Lift → ℝ) (k : K) (q : Lift) : ℝ :=
  let e := A.eps (A.base k)
  let V := 1 + e * C.velocity k q
  let U := C.root k q
  let o := 1 + e * (w k q + e ^ n * s k q)
  let m₁ := C.velocity k q ^ 2 - V * U * o
  let m := 2 * C.velocity k q + e * m₁
  let G := C.gap k q + e * C.tilt k q
  let S := 1 + e * C.speed k q
  let r := C.rate k q * s k q + seedTaperDir ((1, 0), 0) s k q
  let Q := C.charge k q + e * C.curvature k q
  ((m * G + C.tilt k q + U * (w k q + e ^ n * s k q)) * r +
      U * s k q * (C.rate k q * w k q + seedTaperDir ((1, 0), 0) w k q) -
      e * (V * U * s k q * G *
        (C.rate k q * (1 + e * w k q) + e * seedTaperDir ((1, 0), 0) w k q))) +
    ((m₁ + C.speed k q * m) * seedTaperDir (seedTaperTimeDir A.time) s k q -
      e * (S * V * U * s k q * seedTaperDir (seedTaperTimeDir A.time) w k q)) -
    1 / 2 * ((C.speed k q + S * m) * C.pair s k q -
      e * (S * V * U * s k q * C.pair (A.one w) k q)) -
    1 / 2 * ((C.speed k q + S * m) * C.lap (C.halfPot s) k q -
      e * (S * V * U * s k q * C.lap (C.pot w) k q)) +
    (s k q * (C.curvature k q + C.slope k q + m * Q +
        C.speed k q * (V * (V - e ^ 2 * (U * o)) * Q + (-1 + C.charge k q + e * C.slope k q))) -
      e * (S * V * U * s k q * Q * (1 + e * w k q)))

private theorem rest_good (hw : A.Good w) (hs : A.Good s) (n : ℕ) : A.Good (rest C n w s) := by
  have hc := SeedTaperAtlas.Good.const A
  have he := SeedTaperAtlas.Good.eps A
  have hv := C.velocity_good
  have hV := (hc 1).add (he.mul hv)
  have hU := C.root_good
  have hw' := hw.add ((SeedTaperAtlas.Good.eps_pow A n).mul hs)
  have ho := (hc 1).add (he.mul hw')
  have hv2 : A.Good fun k q ↦ C.velocity k q ^ 2 :=
    (hv.mul hv).congr fun _ _ _ ↦ sq _
  have hm₁ := hv2.sub ((hV.mul hU).mul ho)
  have hm := ((hc 2).mul hv).add (he.mul hm₁)
  have hG := C.gap_good.add (he.mul C.tilt_good)
  have hS := C.speed_one_good
  have hr := (C.rate_good.mul hs).add hs.dirR
  have hQ := C.charge_good.add (he.mul C.curvature_good)
  have ho₀ := (hc 1).add (he.mul hw)
  have hSV := ((hS.mul hV).mul hU).mul hs
  have hT := (C.speed_good.add (hS.mul hm))
  exact ((((((((hm.mul hG).add C.tilt_good).add (hU.mul hw')).mul hr).add
      ((hU.mul hs).mul ((C.rate_good.mul hw).add hw.dirR))).sub
      (he.mul ((((hV.mul hU).mul hs).mul hG).mul
        ((C.rate_good.mul ho₀).add (he.mul hw.dirR))))).add
    (((hm₁.add (C.speed_good.mul hm)).mul hs.dirT).sub (he.mul (hSV.mul hw.dirT)))).sub
    ((hc (1 / 2)).mul ((hT.mul (pair_good hs)).sub (he.mul (hSV.mul (pair_good hw.one)))))).sub
    ((hc (1 / 2)).mul ((hT.mul (lap_good (halfPot_good hs))).sub
      (he.mul (hSV.mul (lap_good (pot_good hw))))))
    |>.add ((hs.mul (((C.curvature_good.add C.slope_good).add (hm.mul hQ)).add
      (C.speed_good.mul (((hV.mul (hV.sub ((SeedTaperAtlas.Good.eps_pow A 2).mul
        (hU.mul ho)))).mul hQ).add (((hc (-1)).add C.charge_good).add (he.mul C.slope_good)))))).sub
      (he.mul ((hSV.mul hQ).mul ho₀)))

/-- One correction of the relative velocity by `ε^n s`. -/
theorem exists_res_step (hw : A.Good w) (hs : A.Good s) (n : ℕ) :
    ∃ E, A.Good E ∧ ∀ k, ∀ q ∈ A.dom k,
      C.res (fun k q ↦ w k q + A.eps (A.base k) ^ n * s k q) k q = C.res w k q +
        A.eps (A.base k) ^ n * seedTaperDir (seedTaperTimeDir A.time) s k q +
        A.eps (A.base k) ^ n * A.eps (A.base k) * C.first s k q +
        A.eps (A.base k) ^ n * A.eps (A.base k) ^ 2 * E k q := by
  refine ⟨rest C n w s, rest_good hw hs n, fun k q hq ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := parts (C := C) hw hs n hq
  have a1 := alg_radial (A.eps (A.base k)) (A.eps (A.base k) ^ n) (C.velocity k q) (C.root k q)
    (C.gap k q) (C.tilt k q) (C.rate k q) (w k q) (s k q) (seedTaperDir ((1, 0), 0) w k q)
    (seedTaperDir ((1, 0), 0) s k q)
  have a2 := alg_time (A.eps (A.base k)) (A.eps (A.base k) ^ n) (C.velocity k q) (C.root k q)
    (C.speed k q) (w k q) (s k q) (seedTaperDir (seedTaperTimeDir A.time) w k q)
    (seedTaperDir (seedTaperTimeDir A.time) s k q)
  have a3 := alg_slow (A.eps (A.base k)) (A.eps (A.base k) ^ n) (C.velocity k q) (C.root k q)
    (C.speed k q) (w k q) (s k q) (C.pair (A.one w) k q) (C.pair s k q)
  have a4 := alg_slow (A.eps (A.base k)) (A.eps (A.base k) ^ n) (C.velocity k q) (C.root k q)
    (C.speed k q) (w k q) (s k q) (C.lap (C.pot w) k q) (C.lap (C.halfPot s) k q)
  have a5 := alg_zeroth (A.eps (A.base k)) (A.eps (A.base k) ^ n) (C.velocity k q) (C.root k q)
    (C.speed k q) (C.charge k q) (C.curvature k q) (C.slope k q) (w k q) (s k q)
  unfold res
  rw [h1, h2, h3, h4]
  simp only [den, SeedTaperAtlas.one, first, rest] at a1 a2 a3 a4 a5 ⊢
  linear_combination a1 + a2 - 1 / 2 * a3 - 1 / 2 * a4 + a5

end SeedTaperCoeff

end NLW
