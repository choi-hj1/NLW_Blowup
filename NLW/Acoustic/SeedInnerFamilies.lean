module

public import NLW.Acoustic.SeedInnerLead
public import NLW.Acoustic.SeedInnerRoot
public import NLW.Acoustic.SeedInnerDensity
public import NLW.Acoustic.SeedInnerScalars
import all NLW.Acoustic.SeedTaperSignGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform bounds of the coefficients of the transition

Proposition 4.3, and Section 6.3, (6.9) for the transition. On the moving graphs read at the radius
`r + ε² d`, the normalized speed, the scaled rotations of the graphs and the reaction coefficient
have bounds for small `ε` over the whole logarithmic interval. The bounds depend on the bounds of
the traces at `κ = 1` and on the right end of the interval only. -/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Plane" => Fin 3 × Fin 3

universe u v

namespace SeedTaperTraces

open SeedTaperAtlas

section Pieces

variable {ι : Type u} {K : Type v} {S : SeedTaperAtlas ι K} {T : SeedTaperTraces S} {M hi ε₀ : ℝ} {hM : 0 < M}
  {hhi : 0 < hi} {hε₀ : ε₀ < 1}

local notation "𝔸" => S.layer M hi ε₀ hM hhi hε₀
local notation "𝕂" => {k // S.eps (S.base k) ≤ ε₀}

/-- The slope of the transition approximation on the graphs. -/
@[expose] def Small.seedInnerSlope (hs : T.Small M hi ε₀ hM hhi hε₀) (w : 𝕂 → Lift → ℝ) (k : 𝕂) (q : Lift) : ℝ :=
  -1 + hs.coeff.charge k q + (𝔸).eps ((𝔸).base k) * hs.coeff.slope k q + hs.coeff.root k q *
    (hs.coeff.rate k q * (𝔸).one w k q + seedTaperDir seedTaperNull ((𝔸).one w) k q) *
      (1 + (𝔸).eps ((𝔸).base k) * hs.coeff.speed k q)⁻¹

/-- The normalized speed of the graphs read at the radius `r + ε² d`. -/
@[expose] def Small.seedInnerSpeed (hs : T.Small M hi ε₀ hM hhi hε₀) (d : 𝕂 → Lift → ℝ) (k : 𝕂) (q : Lift) : ℝ :=
  (𝔸).seedInnerShift d hs.coeff.speed k q + (𝔸).eps ((𝔸).base k) * (seedTaperDir ((1, 0), 0) d k q *
    (1 + (𝔸).eps ((𝔸).base k) * (𝔸).seedInnerShift d hs.coeff.speed k q))

variable (hs : T.Small M hi ε₀ hM hhi hε₀) {d w : {k // S.eps (S.base k) ≤ ε₀} → Lift → ℝ} {B : ℕ → ℝ} {c : ℝ}

/-- A change of the radius adds one to the bounds. -/
private theorem shift_controlled {𝓡 : Set ℝ} (hd : (𝔸).SeedInnerSmall d) {F : 𝕂 → Lift → ℝ} {C : ℕ → ℝ}
    (h : (𝔸).SeedInnerControlled 𝓡 C F) : (𝔸).SeedInnerControlled 𝓡 (fun n ↦ C n + 1) ((𝔸).seedInnerShift d F) :=
  h.of_eqMod (hd.shift_good h.1) ((hd.shift_eqMod h.1).mono one_le_two)

include hs

theorem Small.seedInnerSpeed_good (hd : (𝔸).SeedInnerSmall d) : (𝔸).Good (hs.seedInnerSpeed d) := by
  have h₁ := hd.shift_good hs.coeff.speed_good
  exact h₁.add ((Good.eps _).mul (hd.good.dirR.mul ((Good.const _ 1).add ((Good.eps _).mul h₁))))

/-- The radial derivative of the graphs read at the radius `r + ε² d`. -/
theorem Small.seedInner_rise_radial (hd : (𝔸).SeedInnerSmall d) {k : 𝕂} {q : Lift} (hq : q ∈ (𝔸).dom k) :
    seedTaperDir ((1, 0), 0) ((𝔸).seedInnerShift d (T.rise ε₀)) k q =
      -(1 + (𝔸).eps ((𝔸).base k) * hs.seedInnerSpeed d k q) := by
  have h₁ : (𝔸).seedInnerShift d (seedTaperDir ((1, 0), 0) (T.rise ε₀)) k q =
      -(1 + (𝔸).eps ((𝔸).base k) * (𝔸).seedInnerShift d hs.coeff.speed k q) := hs.graph.speed_eq k _ (hd.graph_mem hq)
  rw [hd.radial_shift hs.rise_good.reg hq, h₁]
  change _ = -(1 + _ * ((𝔸).seedInnerShift d hs.coeff.speed k q + _ * (_ * (1 + _ * (𝔸).seedInnerShift d hs.coeff.speed k q))))
  ring

/-- The normalized speed, over the whole logarithmic interval. -/
theorem Small.seedInnerSpeed_controlled (hd : (𝔸).SeedInnerSmall d) (hT : T.SeedInnerBounds B c) :
    (𝔸).SeedInnerControlled univ (fun n ↦ B (n + 1) + 1 + 1 + 1) (hs.seedInnerSpeed d) := by
  have ho := T.outgoing_good
  have h₁ : (𝔸).SeedInnerControlled univ (fun n ↦ B (n + 1) + 1) hs.coeff.speed :=
    hs.seedInner_evalOut ho.dirR (hT.outgoing.dirR.controlled T.lo_eq ho.dirR)
  have h₂ := hd.shift_good h₁.1
  exact (shift_controlled hd h₁).add
    (hd.good.dirR.mul ((Good.const _ 1).add ((Good.eps _).mul h₂))).seedInnerControlled_eps_mul

/-- The scaled rotations of the graphs, over the whole logarithmic interval. -/
theorem Small.seedInner_rot_controlled (hd : (𝔸).SeedInnerSmall d) (hT : T.SeedInnerBounds B c) (a : Plane) :
    (𝔸).SeedInnerControlled univ (fun n ↦ B (n + 1) + 1 + 1) ((𝔸).rot a ((𝔸).seedInnerShift d (T.rise ε₀))) := by
  have ho := T.outgoing_good
  have hr : (𝔸).Good (T.rise ε₀) := hs.rise_good
  have h₁ : (𝔸).SeedInnerControlled univ (fun n ↦ B (n + 1) + 1) ((𝔸).rot a (T.rise ε₀)) :=
    (seedInner_trace_rot T.lo_eq ho (hT.outgoing.controlled T.lo_eq ho) a).of_eqMod (hr.rot a) (transport_mod hs a)
  obtain ⟨E, hE, he⟩ := hd.shift_eqMod h₁.1
  refine h₁.of_eqMod ((hd.shift_good hr).rot a) (EqMod.of_good_mul ((Good.eps (𝔸)).mul
    (((hd.good.rot a).mul (hd.shift_good hr.dirR)).add hE)) fun k q hq ↦ ?_)
  rw [hd.rot_shift hr.reg a hq, he k q hq]
  ring

end Pieces

/-- The reaction coefficient, over the whole logarithmic interval. For `ε ≤ t` it equals a family of
the algebra. The bounds `C` of this family depend on the bounds `B` and `c > 0` of the traces and on
the right end `hi` only. The velocity of the transition approximation is assumed to be at least
`1 / 4` for `ε ≤ t`. -/
theorem exists_seedInner_reaction (B : ℕ → ℝ) {c : ℝ} (hc : 0 < c) (hi : ℝ) : ∃ C : ℕ → ℝ,
    ∀ {ι : Type u} {K : Type v} {S : SeedTaperAtlas ι K} {T : SeedTaperTraces S} {M ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi}
      {hε₀ : ε₀ < 1}, T.SeedInnerBounds B c → ∀ hs : T.Small M hi ε₀ hM hhi hε₀,
      ∀ (w d : {k // S.eps (S.base k) ≤ ε₀} → Lift → ℝ) (t : ℝ),
      let A := S.layer M hi ε₀ hM hhi hε₀
      A.Good w → A.SeedInnerSmall d → 0 < t →
      (∀ k, A.eps (A.base k) ≤ t → ∀ q ∈ A.dom k, 1 / 4 ≤ hs.graph.outerChartVel w k q) →
      ∃ F, A.SeedInnerControlled univ C F ∧ ∀ k, A.eps (A.base k) ≤ t → EqOn (A.seedInnerReaction (A.seedInnerShift d (T.rise ε₀))
        (hs.seedInnerSpeed d) (A.seedInnerShift d (hs.graph.outerChartVel w)) (A.seedInnerShift d (hs.seedInnerSlope w)) k)
          (F k) (A.dom k) := by
  obtain ⟨C₀, hC₀, hroot⟩ := exists_seedInner_root_bound.{u, v} B hc hi
  apply Exists.intro
  intro ι K S T M ε₀ hM hhi hε₀ hT hs w d t A hw hd ht₀ ht
  obtain ⟨e₀, he₀, hroot⟩ := hroot hT hs
  let C := hs.coeff
  have hε := Good.eps A
  -- The slow coefficients.
  have h₁ : A.SeedInnerControlled univ (fun _ ↦ C₀ + 1) C.root :=
    ⟨C.root_good, .of_slow C.root_good C.gap_prop.slow_root he₀ fun k hk q hq ↦ (hroot k hk q hq).2.1.2.1⟩
  have hrg : A.Good C.rate := ((C.gap_good.add C.root_good).inv C.gap_prop.exists_lower.choose_spec.1 fun k q hq ↦
    (C.gap_prop.exists_lower.choose_spec.2 k q hq).trans (le_add_of_nonneg_right (C.gap_prop.root_pos hq).le))
  have h₂ : A.SeedInnerControlled univ (fun _ ↦ C₀ + 1) C.rate :=
    ⟨hrg, .of_slow hrg C.gap_prop.slow_rate he₀ fun k hk q hq ↦ (hroot k hk q hq).2.1.2.2⟩
  -- The relative velocity.
  have h₃ : A.SeedInnerControlled univ (fun _ ↦ |(1 : ℝ)| + 1) (A.one w) :=
    (SeedInnerControlled.const 1).add hw.seedInnerControlled_eps_mul
  have h₄ : A.SeedInnerControlled univ (fun _ ↦ 1) (seedTaperDir seedTaperNull (A.one w)) :=
    (hw.dirR.seedInnerControlled_eps_mul (𝓡 := univ)).congr fun k q hq ↦ by
      have e₁ := seedTaperDir_add (W := A.toSeedTaperWindow) (Good.const A 1).reg (hε.mul hw).reg seedTaperNull hq
      have e₂ := seedTaperDir_const_mul (W := A.toSeedTaperWindow) hw.reg (fun k ↦ A.eps (A.base k)) seedTaperNull hq
      have e₃ := seedTaperDir_const (fun _ : {k // S.eps (S.base k) ≤ ε₀} ↦ (1 : ℝ)) seedTaperNull k q
      refine e₁.trans ?_
      rw [e₂, e₃, zero_add]
      rfl
  -- The reciprocals.
  have hsg : A.Good fun k q ↦ (1 + A.eps (A.base k) * C.speed k q)⁻¹ := C.speed_one_good.inv (by norm_num) hs.speed_le
  have h₅ : A.SeedInnerControlled univ (fun _ ↦ |(1 : ℝ)| + 1) fun k q ↦ (1 + A.eps (A.base k) * C.speed k q)⁻¹ := by
    refine (SeedInnerControlled.const 1).of_eqMod hsg (EqMod.of_good_mul (C.speed_good.mul hsg).neg fun k q hq ↦ ?_)
    have e₁ : 1 + A.eps (A.base k) * C.speed k q ≠ 0 := ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hs.speed_le k q hq)).ne'
    have e₂ := mul_inv_cancel₀ e₁
    linear_combination e₂
  obtain ⟨U, hU, hUe⟩ := hs.graph.exists_outerChartVel_inv hw ht
  have h₆ : A.SeedInnerControlled univ (fun _ ↦ |(1 : ℝ)| + 1) U := by
    let v : {k // S.eps (S.base k) ≤ ε₀} → Lift → ℝ := fun k q ↦ C.velocity k q - A.eps (A.base k) * (C.root k q * A.one w k q)
    have hv : A.Good v := C.velocity_good.sub (hε.mul (C.root_good.mul hw.one))
    refine ⟨hU, ((SeedInnerControlled.const 1).add (hv.mul hU).neg.seedInnerControlled_eps_mul).2.congr_small ht₀ ?_⟩
    intro k hk q hq
    have e₁ : hs.graph.outerChartVel w k q ≠ 0 := ((by norm_num : (0 : ℝ) < 1 / 4).trans_le (ht k hk q hq)).ne'
    have e₂ : hs.graph.outerChartVel w k q = 1 + A.eps (A.base k) * v k q := by
      change 1 + _ * _ - _ ^ 2 * _ = 1 + _ * (_ - _ * _)
      ring
    have e₃ : hs.graph.outerChartVel w k q * U k q = 1 := by rw [hUe k hk q, mul_inv_cancel₀ e₁]
    rw [e₂] at e₃
    linear_combination e₃
  -- The slope.
  have h₇ := (((SeedInnerControlled.const (A := A) (𝓡 := univ) (-1)).add
    (hT.charge.controlled (𝓡 := univ) T.lo_eq T.charge_good)).add C.slope_good.seedInnerControlled_eps_mul).add
      ((h₁.mul ((h₂.mul h₃).add h₄)).mul h₅)
  have h₈ := shift_controlled hd h₇
  have h₉ := shift_controlled hd h₆
  have hS := hs.seedInnerSpeed_controlled hd hT
  have hsum := SeedInnerControlled.sum (Finset.univ : Finset (Fin 3)) fun j _ ↦
    (hs.seedInner_rot_controlled hd hT (j, j + 1)).rot (j, j + 1)
  refine ⟨_, ((SeedInnerControlled.const 1).add hS.1.seedInnerControlled_eps_mul).mul
    ((h₈.mul (h₉.mul h₉)).sub (hsum.const_mul (1 / 4))), fun k hk q hq ↦ ?_⟩
  have e₁ : (A.seedInnerShift d (hs.graph.outerChartVel w) k q)⁻¹ = A.seedInnerShift d U k q := (hUe k hk _).symm
  rw [seedInnerReaction, e₁, sq]
  rfl

end SeedTaperTraces

end NLW
