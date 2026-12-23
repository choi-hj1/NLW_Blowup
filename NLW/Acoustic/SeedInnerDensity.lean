module

public import NLW.Acoustic.SeedInnerShift
public import NLW.Acoustic.OuterChartDataLayerMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The time coefficient on the corrected graphs

Section 4.1, (4.9) and Proposition 4.3: the time coefficient of the transition approximation on the
moving graphs is `Γ + R̂₀ + ε a₁` with a function `a₁` of the algebra. If the graphs are read at the
radius `r + ε² d`, it changes by `-ε ∂_Ω d` up to `ε²` (`exists_seedInner_density_shift` in
`SeedInnerCorrection`); this file proves the chain rules for it. The correction of the graphs of
order `ε⁴` for `r < 0` in that file uses this to remove the part of `a₁` with nonzero angular
frequency. -/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Plane" => Fin 3 × Fin 3

variable {ι K : Type*} {A : SeedTaperAtlas ι K}

namespace SeedTaperAtlas.SeedInnerSmall

variable {d F : K → Lift → ℝ} (h : A.SeedInnerSmall d)
include h

/-- The time derivative of a function at the changed radius. -/
theorem time_shift (hF : SeedTaperReg A.toSeedTaperWindow F) {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    seedTaperDir (seedTaperTimeDir A.time) (A.seedInnerShift d F) k q =
      A.eps (A.base k) ^ 2 * seedTaperDir (seedTaperTimeDir A.time) d k q *
        A.seedInnerShift d (seedTaperDir ((1, 0), 0) F) k q +
          A.seedInnerShift d (seedTaperDir (seedTaperTimeDir A.time) F) k q := by
  have h₁ := h.dir_shift hF (seedTaperTimeDir A.time) hq
  have h₂ : (seedTaperTimeDir A.time).1.1 = 0 := rfl
  rw [h₂, zero_add] at h₁
  exact h₁

omit h in
private theorem rot_eq_dir (a : Plane) (G : K → Lift → ℝ) (k : K) (q : Lift) :
    A.rot a G k q = seedTaperDir (A.rotDir a k q) G k q := rfl

omit h in
private theorem tangent_rotDir (a : Plane) (k : K) (q : Lift) :
    seedTaperTangent (A.rotDir a k q) = A.rotDir a k q := rfl

omit h in
private theorem dir_graph (a : Plane) (G : K → Lift → ℝ) (k : K) (B : Lift → ℝ) (q : Lift) :
    A.rot a G k (seedTaperGraphMap B q) =
      seedTaperDir (A.rotDir a k q) G k (seedTaperGraphMap B q) := by
  rw [rot_eq_dir, rotDir_graph]

/-- The scaled rotations of a function at the changed radius. -/
theorem rot_shift (hF : SeedTaperReg A.toSeedTaperWindow F) (a : Plane) {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    A.rot a (A.seedInnerShift d F) k q = A.eps (A.base k) ^ 2 * A.rot a d k q *
      A.seedInnerShift d (seedTaperDir ((1, 0), 0) F) k q + A.seedInnerShift d (A.rot a F) k q := by
  have h₁ := h.dir_shift hF (A.rotDir a k q) hq
  have h₂ : (A.rotDir a k q).1.1 = 0 := rfl
  have h₃ : A.seedInnerShift d (A.rot a F) k q =
      A.seedInnerShift d (seedTaperDir (A.rotDir a k q) F) k q := by
    rw [seedInnerShift, seedInnerShift, dir_graph]
  rw [h₂, zero_add, tangent_rotDir] at h₁
  rw [rot_eq_dir, rot_eq_dir, h₃]
  exact h₁

/-- The radial derivative of a function at the changed radius. -/
theorem radial_shift (hF : SeedTaperReg A.toSeedTaperWindow F) {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    seedTaperDir ((1, 0), 0) (A.seedInnerShift d F) k q =
      (1 + A.eps (A.base k) ^ 2 * seedTaperDir ((1, 0), 0) d k q) *
        A.seedInnerShift d (seedTaperDir ((1, 0), 0) F) k q := by
  have h₁ := h.dir_shift hF ((1, 0), 0) hq
  have h₂ : A.seedInnerShift d (seedTaperDir (seedTaperTangent ((1, 0), 0)) F) k q = 0 := by
    change fderiv ℝ (F k) _ (seedTaperTangent ((1, 0), 0)) = 0
    rw [show seedTaperTangent (((1, 0), 0) : Lift) = 0 from rfl, map_zero]
  rw [h₂, add_zero] at h₁
  exact h₁

end SeedTaperAtlas.SeedInnerSmall

namespace SeedTaperGraph

open SeedTaperAtlas

variable {C : SeedTaperCoeff A} (g : SeedTaperGraph C) {w : K → Lift → ℝ}

/-- The time coefficient `(1 / R - κ + ε ∂_Ω b - ε² |Y b|² / 4) / ε²` of the transition for the
graphs `κ = 1 + ε² b` and the velocity `R`, with the scaled rotations `Y` of the sphere. -/
@[expose] def seedInnerDensity (A : SeedTaperAtlas ι K) (R b : K → Lift → ℝ) (k : K) (q : Lift) : ℝ :=
  (A.eps (A.base k) ^ 2)⁻¹ * ((R k q)⁻¹ - (1 + A.eps (A.base k) ^ 2 * b k q) +
    A.eps (A.base k) * seedTaperDir (seedTaperTimeDir A.time) b k q -
      A.eps (A.base k) ^ 2 / 4 * (1 / 2 * ∑ a, A.rot a b k q ^ 2))

/-- Proposition 4.3: on the moving graphs the time coefficient of the transition approximation is `Γ
+ R̂₀ + ε a₁`, for `ε ≤ t`, where `a₁` is `tilt + R̂₀ (w - 2 velocity)` up to `ε`. The number `t` is
a bound below which the velocity is at least `1 / 4`; the inward velocity is assumed to be at least
`1 / 2`. -/
theorem exists_seedInner_density (hV : ∀ k, ∀ q ∈ A.dom k, 1 / 2 ≤ 1 + A.eps (A.base k) * C.velocity k q)
    (hw : A.Good w) {t : ℝ} (ht : ∀ k, A.eps (A.base k) ≤ t → ∀ q ∈ A.dom k, 1 / 4 ≤ g.outerChartVel w k q) :
    ∃ a₁, A.Good a₁ ∧ (∃ E, A.Good E ∧ ∀ k, A.eps (A.base k) ≤ t → ∀ q ∈ A.dom k,
        a₁ k q = C.tilt k q + C.root k q * (w k q - 2 * C.velocity k q) + A.eps (A.base k) * E k q) ∧
      ∀ k, A.eps (A.base k) ≤ t → ∀ q ∈ A.dom k, seedInnerDensity A (g.outerChartVel w) g.rise k q =
        C.gap k q + C.root k q + A.eps (A.base k) * a₁ k q := by
  obtain ⟨U, hU, hUe⟩ := g.exists_outerChartVel_inv hw ht
  have hε : A.Good fun k _ ↦ A.eps (A.base k) := Good.eps A
  have hVg : A.Good fun k q ↦ 1 + A.eps (A.base k) * C.velocity k q :=
    (Good.const A 1).add (hε.mul C.velocity_good)
  have hVi := hVg.inv (by norm_num : (0 : ℝ) < 1 / 2) hV
  let Vi : K → Lift → ℝ := fun k q ↦ (1 + A.eps (A.base k) * C.velocity k q)⁻¹
  let c : K → Lift → ℝ := fun k q ↦ (w k q - 2 * C.velocity k q) + A.eps (A.base k) *
    ((1 + A.eps (A.base k) * C.velocity k q) * (C.root k q * A.one w k q) - C.velocity k q * C.velocity k q)
  have hc₀ : A.Good fun k q ↦ (1 + A.eps (A.base k) * C.velocity k q) * (C.root k q * A.one w k q) -
      C.velocity k q * C.velocity k q :=
    (hVg.mul (C.root_good.mul hw.one)).sub (C.velocity_good.mul C.velocity_good)
  have hlead : A.Good fun k q ↦ w k q - 2 * C.velocity k q := hw.sub ((Good.const A 2).mul C.velocity_good)
  have hc : A.Good c := hlead.add (hε.mul hc₀)
  let a₁ : K → Lift → ℝ := fun k q ↦ C.tilt k q + C.root k q * (c k q * (Vi k q * U k q))
  refine ⟨a₁, C.tilt_good.add (C.root_good.mul (hc.mul (hVi.mul hU))), ?_, fun k hk q hq ↦ ?_⟩
  · -- The reciprocals are one up to `ε`.
    let r₁ : K → Lift → ℝ := fun k q ↦ C.velocity k q - A.eps (A.base k) * (C.root k q * A.one w k q)
    have hr₁ : A.Good r₁ := C.velocity_good.sub (hε.mul (C.root_good.mul hw.one))
    let E₀ : K → Lift → ℝ := fun k q ↦ -(C.velocity k q * Vi k q) * U k q - r₁ k q * U k q
    have hE₀ : A.Good E₀ := ((C.velocity_good.mul hVi).neg.mul hU).sub (hr₁.mul hU)
    refine ⟨fun k q ↦ C.root k q * (((1 + A.eps (A.base k) * C.velocity k q) * (C.root k q * A.one w k q) -
      C.velocity k q * C.velocity k q) * (Vi k q * U k q) + (w k q - 2 * C.velocity k q) * E₀ k q),
        C.root_good.mul ((hc₀.mul (hVi.mul hU)).add (hlead.mul hE₀)), fun k hk q hq ↦ ?_⟩
    have hR := (by norm_num : (0 : ℝ) < 1 / 4).trans_le (ht k hk q hq)
    have hV₀ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hV k q hq)
    have h₁ : Vi k q * U k q = 1 + A.eps (A.base k) * E₀ k q := by
      have hR' : (1 + A.eps (A.base k) * r₁ k q) ≠ 0 := by
        have : g.outerChartVel w k q = 1 + A.eps (A.base k) * r₁ k q := by
          change 1 + _ * _ - _ ^ 2 * _ = 1 + _ * (_ - _ * _)
          ring
        rw [← this]
        exact hR.ne'
      have h₂ : U k q = (1 + A.eps (A.base k) * r₁ k q)⁻¹ := by
        rw [hUe k hk q]
        congr 1
        change 1 + _ * _ - _ ^ 2 * _ = 1 + _ * (_ - _ * _)
        ring
      have hV' := hV₀.ne'
      change (1 + A.eps (A.base k) * C.velocity k q)⁻¹ * U k q = 1 + A.eps (A.base k) *
        (-(C.velocity k q * (1 + A.eps (A.base k) * C.velocity k q)⁻¹) * U k q - r₁ k q * U k q)
      rw [h₂]
      field_simp
      ring
    have key (T R X Y P e E : ℝ) (hP : P = 1 + e * E) :
        T + R * ((X + e * Y) * P) = T + R * X + e * (R * (Y * P + X * E)) := by
      linear_combination R * X * hP
    exact key _ _ _ _ _ _ _ h₁
  · have hR := (by norm_num : (0 : ℝ) < 1 / 4).trans_le (ht k hk q hq)
    have hV₀ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hV k q hq)
    have hεk := (A.eps_pos (A.base k)).ne'
    have ht₁ := g.tilt_eq k q hq
    have hrot : ∑ a, A.rot a g.rise k q ^ 2 = ∑ a, C.transport a k q ^ 2 :=
      Finset.sum_congr rfl fun a _ ↦ by rw [g.transport_eq a k q hq]
    have h₂ : (g.outerChartVel w k q)⁻¹ - 1 / (1 + A.eps (A.base k) * C.velocity k q) =
        A.eps (A.base k) ^ 2 * (C.root k q * (1 + A.eps (A.base k) * (c k q * (Vi k q * U k q)))) := by
      rw [hUe k hk q]
      have hR' := hR.ne'
      have hV' := hV₀.ne'
      have e₁ : g.outerChartVel w k q = 1 + A.eps (A.base k) * C.velocity k q -
        A.eps (A.base k) ^ 2 * (C.root k q * (1 + A.eps (A.base k) * w k q)) := rfl
      have e₂ : c k q = (w k q - 2 * C.velocity k q) + A.eps (A.base k) *
        ((1 + A.eps (A.base k) * C.velocity k q) * (C.root k q * (1 + A.eps (A.base k) * w k q)) -
          C.velocity k q * C.velocity k q) := rfl
      change _ = A.eps (A.base k) ^ 2 * (C.root k q * (1 + A.eps (A.base k) * (c k q *
        ((1 + A.eps (A.base k) * C.velocity k q)⁻¹ * (g.outerChartVel w k q)⁻¹))))
      field_simp
      rw [e₁, e₂]
      ring
    have h₃ : (g.outerChartVel w k q)⁻¹ - (1 + A.eps (A.base k) ^ 2 * g.rise k q) +
        A.eps (A.base k) * seedTaperDir (seedTaperTimeDir A.time) g.rise k q -
          A.eps (A.base k) ^ 2 / 4 * (1 / 2 * ∑ a, A.rot a g.rise k q ^ 2) =
        A.eps (A.base k) ^ 2 * (C.gap k q + C.root k q + A.eps (A.base k) * a₁ k q) := by
      rw [hrot]
      change _ = A.eps (A.base k) ^ 2 * (C.gap k q + C.root k q + A.eps (A.base k) *
        (C.tilt k q + C.root k q * (c k q * (Vi k q * U k q))))
      linear_combination h₂ - ht₁
    rw [seedInnerDensity, h₃, inv_mul_cancel_left₀ (pow_ne_zero 2 hεk)]

end SeedTaperGraph

end NLW
