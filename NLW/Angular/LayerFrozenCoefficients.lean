module

public import NLW.Angular.LayerMovingDefect
public import NLW.Angular.LayerEquation
public import NLW.Angular.LayerCompactAlgebra
public import NLW.Angular.LayerUniform

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Velocity Taylor coefficients on the departure graph

All velocity expansions use the inward velocity at the displaced graph.
The coefficients retain their dependence on epsilon through the actual
inward fields and graph derivatives.
-/

public section

open Set
open scoped BigOperators ContDiff

namespace NLW

/-- The reciprocal velocity product in the exact graph subtraction. -/
@[expose] noncomputable def layerVelocityReciprocal (ε V u : ℝ) : ℝ :=
  1 / (V * (V - ε ^ 2 * u))

/-- The geometric expansion about the leading velocity has an exact remainder,
with the last denominator evaluated at the displaced velocity argument. -/
theorem layer_velocity_reciprocal_geom (ε : ℝ) {V u₀ u : ℝ}
    (hV : V ≠ 0) (h₀ : V - ε ^ 2 * u₀ ≠ 0) (hu : V - ε ^ 2 * u ≠ 0) (n : ℕ) :
    layerVelocityReciprocal ε V u =
      (∑ k ∈ Finset.range n, (ε ^ 2) ^ k * (u - u₀) ^ k /
        (V * (V - ε ^ 2 * u₀) ^ (k + 1))) +
      (ε ^ 2) ^ n * (u - u₀) ^ n /
        (V * (V - ε ^ 2 * u₀) ^ n * (V - ε ^ 2 * u)) := by
  induction n with
  | zero => simp [layerVelocityReciprocal]
  | succ n ih =>
    rw [ih, Finset.sum_range_succ, add_assoc]
    congr 1
    rw [pow_succ (ε ^ 2) n, pow_succ (u - u₀) n, pow_succ (V - ε ^ 2 * u₀) n]
    field_simp [hV, h₀, hu]
    ring

/-- Normalized radial coefficient of the exact graph equation. Here `tilt`
is the negative inward tilt divided by epsilon squared. -/
@[expose] noncomputable def layerNormalizedRadial (ε V tilt Γ u : ℝ) : ℝ :=
  (tilt + u * layerVelocityReciprocal ε V u - Γ - u) / ε

/-- Normalized reaction coefficient of the exact graph equation. -/
@[expose] noncomputable def layerNormalizedZeroth
    (ε V curvature radial speed Z u : ℝ) : ℝ :=
  (speed * (curvature + radial * layerVelocityReciprocal ε V u) + 1 - 2 * Z) / ε

/-- After subtracting the leading reciprocal, the frozen constant term has
a factor of epsilon supplied by the actual inward velocity defect. -/
theorem layer_velocity_reciprocal_sub_one_div (ε : ℝ) {V u : ℝ}
    (hε : ε ≠ 0) (hV : V ≠ 0) (hu : V - ε ^ 2 * u ≠ 0) :
    (layerVelocityReciprocal ε V u - 1) / ε =
      ((1 - V) / ε * (1 + V) + ε * V * u) * layerVelocityReciprocal ε V u := by
  unfold layerVelocityReciprocal
  field_simp [hε, hV, hu]
  ring

/-- The radial coefficient at the frozen velocity, after its leading
cancellation. -/
theorem layer_normalized_radial_center (ε : ℝ) {V tilt Γ u₀ : ℝ}
    (hε : ε ≠ 0) (hV : V ≠ 0) (h₀ : V - ε ^ 2 * u₀ ≠ 0) :
    layerNormalizedRadial ε V tilt Γ u₀ =
      (tilt - Γ) / ε + u₀ * (((1 - V) / ε * (1 + V) + ε * V * u₀) *
        layerVelocityReciprocal ε V u₀) := by
  rw [← layer_velocity_reciprocal_sub_one_div ε hε hV h₀]
  unfold layerNormalizedRadial
  ring

/-- At the frozen velocity, the normalized reaction has separate curvature,
inward radial, reciprocal velocity and graph speed corrections. -/
theorem layer_normalized_zeroth_center (ε : ℝ) {V curvature radial speed Z u₀ : ℝ}
    (hε : ε ≠ 0) (hV : V ≠ 0) (h₀ : V - ε ^ 2 * u₀ ≠ 0) :
    layerNormalizedZeroth ε V curvature radial speed Z u₀ =
      speed * ((curvature - Z) / ε + (radial - (-1 + Z)) / ε +
        radial * (((1 - V) / ε * (1 + V) + ε * V * u₀) *
          layerVelocityReciprocal ε V u₀)) + (speed - 1) / ε * (-1 + 2 * Z) := by
  rw [← layer_velocity_reciprocal_sub_one_div ε hε hV h₀]
  unfold layerNormalizedZeroth
  ring

/-- The first normalized radial Taylor coefficient has the same leading
reciprocal cancellation as the frozen constant term. -/
@[expose] noncomputable def layerRadialTaylorOne (ε V u₀ : ℝ) : ℝ :=
  ((1 - V) / ε + ε * u₀) * (1 + (V - ε ^ 2 * u₀)) /
    (V - ε ^ 2 * u₀) ^ 2

/-- The radial Taylor coefficient of degree `k + 2`. -/
@[expose] noncomputable def layerRadialTaylorHigher (ε V u₀ : ℝ) (k : ℕ) : ℝ :=
  ε ^ (2 * k + 1) / (V - ε ^ 2 * u₀) ^ (k + 3)

/-- The reaction Taylor coefficient of degree `k + 1`. -/
@[expose] noncomputable def layerZerothTaylorSucc (ε V radial speed u₀ : ℝ) (k : ℕ) : ℝ :=
  (speed * radial / V) * (ε ^ (2 * k + 1) / (V - ε ^ 2 * u₀) ^ (k + 2))

private theorem layer_velocity_product_geom {ε D δ : ℝ} (hD : D ≠ 0)
    (hu : D - ε ^ 2 * δ ≠ 0) (n : ℕ) :
    1 / (D * (D - ε ^ 2 * δ)) =
      (∑ k ∈ Finset.range n, (ε ^ 2) ^ k * δ ^ k / D ^ (k + 2)) +
      (ε ^ 2) ^ n * δ ^ n / (D ^ (n + 1) * (D - ε ^ 2 * δ)) := by
  have hh := layer_velocity_reciprocal_geom ε (V := D) (u₀ := 0) (u := δ) hD
    (by simpa) hu n
  simp only [layerVelocityReciprocal, mul_zero, sub_zero, ← pow_succ'] at hh
  exact hh

private theorem layer_radial_difference (ε : ℝ) {V tilt Γ u₀ u : ℝ}
    (hε : ε ≠ 0) (hV : V ≠ 0) (h₀ : V - ε ^ 2 * u₀ ≠ 0) (hu : V - ε ^ 2 * u ≠ 0) :
    layerNormalizedRadial ε V tilt Γ u - layerNormalizedRadial ε V tilt Γ u₀ =
      (u - u₀) / ε * (1 / ((V - ε ^ 2 * u₀) * (V - ε ^ 2 * u)) - 1) := by
  unfold layerNormalizedRadial layerVelocityReciprocal
  have hu' : V - u * ε ^ 2 ≠ 0 := by rwa [mul_comm u]
  field_simp [hε, hV, h₀, hu, hu']
  ring

private theorem layer_zeroth_difference (ε : ℝ) {V curvature radial speed Z u₀ u : ℝ}
    (hε : ε ≠ 0) (hV : V ≠ 0) (h₀ : V - ε ^ 2 * u₀ ≠ 0) (hu : V - ε ^ 2 * u ≠ 0) :
    layerNormalizedZeroth ε V curvature radial speed Z u -
      layerNormalizedZeroth ε V curvature radial speed Z u₀ =
      (speed * radial / V) * (ε * (u - u₀)) *
        (1 / ((V - ε ^ 2 * u₀) * (V - ε ^ 2 * u))) := by
  unfold layerNormalizedZeroth layerVelocityReciprocal
  field_simp [hε, hV, h₀, hu]
  ring

/-- The normalized radial expansion through degree `n + 1` retains the
exact displaced denominator in its remainder of degree `n + 2`. -/
theorem layer_normalized_radial_taylor (ε : ℝ) {V tilt Γ u₀ u : ℝ}
    (hε : ε ≠ 0) (hV : V ≠ 0) (h₀ : V - ε ^ 2 * u₀ ≠ 0) (hu : V - ε ^ 2 * u ≠ 0)
    (n : ℕ) :
    layerNormalizedRadial ε V tilt Γ u =
      layerNormalizedRadial ε V tilt Γ u₀ + layerRadialTaylorOne ε V u₀ * (u - u₀) +
        (∑ k ∈ Finset.range n, layerRadialTaylorHigher ε V u₀ k * (u - u₀) ^ (k + 2)) +
        ε ^ (2 * n + 1) * (u - u₀) ^ (n + 2) /
          ((V - ε ^ 2 * u₀) ^ (n + 2) * (V - ε ^ 2 * u)) := by
  let D := V - ε ^ 2 * u₀
  have hD : D - ε ^ 2 * (u - u₀) = V - ε ^ 2 * u := by dsimp [D]; ring
  have hgeom := layer_velocity_product_geom h₀ (hD.symm ▸ hu) (n + 1)
  rw [hD, Finset.sum_range_succ', pow_zero, pow_zero, one_mul, Nat.zero_add] at hgeom
  have hdiff := layer_radial_difference ε (tilt := tilt) (Γ := Γ) hε hV h₀ hu
  change _ = (u - u₀) / ε * (1 / (D * (V - ε ^ 2 * u)) - 1) at hdiff
  have hmove (a b c : ℝ) : a + b + c - 1 = (a + (b - 1)) + c := by ring
  rw [hgeom, hmove, mul_add, mul_add, Finset.mul_sum] at hdiff
  have hlin : (u - u₀) / ε * (1 / D ^ 2 - 1) = layerRadialTaylorOne ε V u₀ * (u - u₀) := by
    have ha : (1 - V) / ε + ε * u₀ = (1 - D) / ε := by
      dsimp [D]
      field_simp [hε]
      ring
    have hb : 1 / D ^ 2 - 1 = (1 - D) * (1 + D) / D ^ 2 := by
      rw [show (1 - D) * (1 + D) = 1 - D ^ 2 by ring, sub_div,
        div_self (pow_ne_zero 2 h₀)]
    change (u - u₀) / ε * (1 / D ^ 2 - 1) =
      (((1 - V) / ε + ε * u₀) * (1 + D) / D ^ 2) * (u - u₀)
    rw [ha, hb]
    ring
  have hs (k : ℕ) :
      (u - u₀) / ε * ((ε ^ 2) ^ (k + 1) * (u - u₀) ^ (k + 1) / D ^ (k + 1 + 2)) =
        layerRadialTaylorHigher ε V u₀ k * (u - u₀) ^ (k + 2) := by
    unfold layerRadialTaylorHigher
    rw [← pow_mul, show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ,
      show k + 1 + 2 = k + 3 by omega, pow_succ (u - u₀) (k + 1)]
    change _ = ε ^ (2 * k + 1) / D ^ (k + 3) * _
    field_simp [hε]
  have ht :
      (u - u₀) / ε * ((ε ^ 2) ^ (n + 1) * (u - u₀) ^ (n + 1) /
          (D ^ (n + 1 + 1) * (V - ε ^ 2 * u))) =
        ε ^ (2 * n + 1) * (u - u₀) ^ (n + 2) /
          (D ^ (n + 2) * (V - ε ^ 2 * u)) := by
    rw [← pow_mul, show 2 * (n + 1) = (2 * n + 1) + 1 by omega, pow_succ,
      pow_succ (u - u₀) (n + 1)]
    field_simp [hε]
  dsimp only [D] at hlin hs ht
  simp_rw [hlin, hs, ht] at hdiff
  linarith only [hdiff]

/-- The reaction expansion through degree `n` uses the same geometric
remainder and has the extra inward radial multiplier. -/
theorem layer_normalized_zeroth_taylor (ε : ℝ) {V curvature radial speed Z u₀ u : ℝ}
    (hε : ε ≠ 0) (hV : V ≠ 0) (h₀ : V - ε ^ 2 * u₀ ≠ 0) (hu : V - ε ^ 2 * u ≠ 0)
    (n : ℕ) :
    layerNormalizedZeroth ε V curvature radial speed Z u =
      layerNormalizedZeroth ε V curvature radial speed Z u₀ +
        (∑ k ∈ Finset.range n, layerZerothTaylorSucc ε V radial speed u₀ k * (u - u₀) ^ (k + 1)) +
        (speed * radial / V) * (ε ^ (2 * n + 1) * (u - u₀) ^ (n + 1) /
          ((V - ε ^ 2 * u₀) ^ (n + 1) * (V - ε ^ 2 * u))) := by
  let D := V - ε ^ 2 * u₀
  have hD : D - ε ^ 2 * (u - u₀) = V - ε ^ 2 * u := by dsimp [D]; ring
  have hgeom := layer_velocity_product_geom h₀ (hD.symm ▸ hu) n
  rw [hD] at hgeom
  have hdiff := layer_zeroth_difference ε (curvature := curvature) (radial := radial)
    (speed := speed) (Z := Z) hε hV h₀ hu
  change _ = _ * _ * (1 / (D * (V - ε ^ 2 * u))) at hdiff
  rw [hgeom, mul_add, Finset.mul_sum] at hdiff
  have hmul (k : ℕ) (d : ℝ) :
      speed * radial / V * (ε * (u - u₀)) * ((ε ^ 2) ^ k * (u - u₀) ^ k / d) =
        (speed * radial / V) * (ε ^ (2 * k + 1) * (u - u₀) ^ (k + 1) / d) := by
    rw [← pow_mul, pow_succ ε, pow_succ (u - u₀)]
    ring
  simp_rw [hmul] at hdiff
  have hterm (k : ℕ) :
      layerZerothTaylorSucc ε V radial speed u₀ k * (u - u₀) ^ (k + 1) =
        speed * radial / V *
          (ε ^ (2 * k + 1) * (u - u₀) ^ (k + 1) / D ^ (k + 2)) := by
    unfold layerZerothTaylorSucc
    dsimp only [D]
    ring
  dsimp only [D] at hterm
  simp_rw [hterm]
  exact (eq_add_of_sub_eq hdiff).trans (by ac_rfl)

/-- Frozen Taylor coefficients of the normalized radial coefficient,
indexed by the actual Taylor degree. -/
@[expose] noncomputable def layerRadialTaylor (ε V tilt Γ u₀ : ℝ) : ℕ → ℝ
  | 0 => layerNormalizedRadial ε V tilt Γ u₀
  | 1 => layerRadialTaylorOne ε V u₀
  | k + 2 => layerRadialTaylorHigher ε V u₀ k

/-- Frozen Taylor coefficients of the normalized reaction coefficient,
indexed by the actual Taylor degree. -/
@[expose] noncomputable def layerZerothTaylor (ε V curvature radial speed Z u₀ : ℝ) : ℕ → ℝ
  | 0 => layerNormalizedZeroth ε V curvature radial speed Z u₀
  | k + 1 => layerZerothTaylorSucc ε V radial speed u₀ k

/-- The truncated velocity differs from its leading term by epsilon times
the shifted finite sum, giving the endpoint of the velocity segment. -/
theorem layer_velocity_truncation_eq (ε : ℝ) (u : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), ε ^ k * u k) =
      u 0 + ε * (∑ k ∈ Finset.range n, ε ^ k * u (k + 1)) := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, one_mul, pow_succ', mul_assoc]
  exact add_comm _ _

section Remainder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem layer_jet_mul {s : Set E} (hs : IsOpen s) {p : E} (hp : p ∈ s)
    {f g : E → ℝ} (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s)
    {n : ℕ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hfj : LayerMovingJetLE n p f A) (hgj : LayerMovingJetLE n p g B) :
    LayerMovingJetLE n p (fun x ↦ f x * g x) (2 ^ n * (A * B)) := by
  intro j hj
  have hh := norm_iteratedFDerivWithin_mul_le hf hg hs.uniqueDiffOn hp
    (n := j) (by simp)
  simp only [iteratedFDerivWithin_of_isOpen _ hs hp] at hh
  refine hh.trans ?_
  calc
    _ ≤ ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * (A * B) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hfj k ((Nat.le_of_lt_succ (Finset.mem_range.mp hk)).trans hj))
          (hgj (j - k) ((Nat.sub_le _ _).trans hj)) (norm_nonneg _) hA) (Nat.cast_nonneg _)
    _ = 2 ^ j * (A * B) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (mul_nonneg hA hB)

private theorem layer_jet_pow {s : Set E} (hs : IsOpen s) {p : E} (hp : p ∈ s)
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f s) {n : ℕ} {A : ℝ} (hA : 0 ≤ A)
    (hfj : LayerMovingJetLE n p f A) (k : ℕ) :
    LayerMovingJetLE n p (fun x ↦ f x ^ k) ((2 ^ n * A) ^ k) := by
  induction k with
  | zero =>
    simp only [pow_zero]
    intro j _
    cases j with
    | zero => simp [norm_iteratedFDeriv_zero]
    | succ j => simp [iteratedFDeriv_succ_const]
  | succ k ih =>
    simp only [pow_succ]
    convert layer_jet_mul hs hp (hf.pow k) hf (by positivity) hA ih hfj using 1
    ring

private theorem layer_inverse_jet_bound (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {s : Set E}, IsOpen s → ∀ {p : E}, p ∈ s →
      ∀ {f : E → ℝ}, ContDiffOn ℝ ∞ f s → MapsTo f s (Ioi 0) →
        f p ∈ Icc (1 / 2) 2 → ∀ {A : ℝ}, 1 ≤ A → LayerMovingJetLE n p f A →
          LayerMovingJetLE n p (fun x ↦ (f x)⁻¹) (C * A ^ n) := by
  have hi : ContDiffOn ℝ ∞ (Inv.inv : ℝ → ℝ) (Ioi 0) :=
    (contDiffOn_inv ℝ).mono (fun _ hy ↦ ne_of_gt hy)
  have hsub : Icc (1 / 2 : ℝ) 2 ⊆ Ioi 0 := fun _ hy ↦
    (by norm_num : (0 : ℝ) < 1 / 2).trans_le hy.1
  have hb (j : ℕ) : ∃ D : ℝ, ∀ y ∈ Icc (1 / 2 : ℝ) 2,
      ‖iteratedFDerivWithin ℝ j (Inv.inv : ℝ → ℝ) (Ioi 0) y‖ ≤ D := by
    exact isCompact_Icc.exists_bound_of_continuousOn
      ((hi.continuousOn_iteratedFDerivWithin (by simp) isOpen_Ioi.uniqueDiffOn).mono hsub)
  choose D hD using hb
  let M := ∑ j ∈ Finset.range (n + 1), max 0 (D j)
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ le_max_left _ _
  refine ⟨(n.factorial : ℝ) * M, by positivity, ?_⟩
  intro s hs p hp f hf hpos hbox A hA hj j hjn
  have hv (i : ℕ) (hij : i ≤ j) :
      ‖iteratedFDerivWithin ℝ i (Inv.inv : ℝ → ℝ) (Ioi 0) (f p)‖ ≤ M :=
    (hD i (f p) hbox).trans ((le_max_right _ _).trans
      (Finset.single_le_sum (fun k _ ↦ le_max_left 0 (D k))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (hij.trans hjn)))))
  have hAf (i : ℕ) (hi₀ : 1 ≤ i) (hij : i ≤ j) :
      ‖iteratedFDerivWithin ℝ i f s p‖ ≤ A ^ i := by
    rw [iteratedFDerivWithin_of_isOpen _ hs hp]
    exact (hj i (hij.trans hjn)).trans (by simpa only [pow_one] using pow_le_pow_right₀ hA hi₀)
  have hcomp := norm_iteratedFDerivWithin_comp_le hi hf (by simp : (j : ℕ∞ω) ≤ ∞)
    isOpen_Ioi.uniqueDiffOn hs.uniqueDiffOn hpos hp hv hAf
  rw [iteratedFDerivWithin_of_isOpen _ hs hp] at hcomp
  refine hcomp.trans (mul_le_mul ?_ (pow_le_pow_right₀ hA hjn) (by positivity) (by positivity))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le (m := j) (n := n) hjn) hM

/-- The geometric remainder has mixed-jet control at every point of a smooth
positive-denominator region. The hypotheses bound the velocity increment
and the two velocity denominators themselves. -/
theorem exists_layer_velocity_remainder_jet_le (m k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {s : Set E}, IsOpen s → ∀ {p : E}, p ∈ s →
      ∀ {w D D' : E → ℝ}, ContDiffOn ℝ ∞ w s → ContDiffOn ℝ ∞ D s →
        ContDiffOn ℝ ∞ D' s → MapsTo D s (Ioi 0) → MapsTo D' s (Ioi 0) →
        D p ∈ Icc (1 / 2) 2 → D' p ∈ Icc (1 / 2) 2 →
        ∀ {A : ℝ}, 1 ≤ A → LayerMovingJetLE m p w A →
          LayerMovingJetLE m p D A → LayerMovingJetLE m p D' A →
          LayerMovingJetLE m p (fun x ↦ w x ^ k / (D x ^ k * D' x))
            (C * A ^ (k + m * k + m)) := by
  obtain ⟨C, hC, hinv⟩ := layer_inverse_jet_bound (E := E) m
  refine ⟨2 ^ m * (2 ^ m * (2 ^ m) ^ k * (2 ^ m * C) ^ k * C), by positivity, ?_⟩
  intro s hs p hp w D D' hw hD hD' hpos hpos' hd hd' A hA hwj hDj hDj'
  have hA₀ := zero_le_one.trans hA
  have hi := hinv hs hp hD hpos hd hA hDj
  have hi' := hinv hs hp hD' hpos' hd' hA hDj'
  have hdi := hD.inv (fun x hx ↦ (hpos hx).ne')
  have hdi' := hD'.inv (fun x hx ↦ (hpos' hx).ne')
  have hprod := layer_jet_mul hs hp (hw.pow k) (hdi.pow k) (by positivity) (by positivity)
    (layer_jet_pow hs hp hw hA₀ hwj k) (layer_jet_pow hs hp hdi (by positivity) hi k)
  have ht := layer_jet_mul hs hp ((hw.pow k).mul (hdi.pow k)) hdi'
    (by positivity) (by positivity) hprod hi'
  convert ht using 1
  · ext x
    change w x ^ k / (D x ^ k * D' x) = w x ^ k * (D x)⁻¹ ^ k * (D' x)⁻¹
    rw [div_eq_mul_inv, mul_inv_rev, inv_pow]
    ac_rfl
  · simp only [pow_add, pow_mul, mul_pow]
    ring

/-- A profile increment of the form `ε * t * w`, with `t` between zero
and one, retains the full epsilon power in the differentiated geometric
remainder. The estimate applies at any point of the positive-denominator
segment, in all the variables of `E`. -/
theorem exists_layer_velocity_segment_remainder_jet_le (m k b : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {s : Set E}, IsOpen s → ∀ {p : E}, p ∈ s →
      ∀ {w V u₀ : E → ℝ}, ContDiffOn ℝ ∞ w s → ContDiffOn ℝ ∞ V s →
        ContDiffOn ℝ ∞ u₀ s →
        ∀ {ε t : ℝ}, 0 ≤ ε → t ∈ Icc (0 : ℝ) 1 →
          let D := fun x ↦ V x - ε ^ 2 * u₀ x
          let D' := fun x ↦ V x - ε ^ 2 * (u₀ x + ε * t * w x)
          MapsTo D s (Ioi 0) → MapsTo D' s (Ioi 0) →
          D p ∈ Icc (1 / 2) 2 → D' p ∈ Icc (1 / 2) 2 →
          ∀ {A : ℝ}, 1 ≤ A → LayerMovingJetLE m p w A →
            LayerMovingJetLE m p D A → LayerMovingJetLE m p D' A →
            LayerMovingJetLE m p
              (fun x ↦ ε ^ b * ((u₀ x + ε * t * w x) - u₀ x) ^ k /
                (D x ^ k * D' x)) (C * A ^ (k + m * k + m) * ε ^ (b + k)) := by
  obtain ⟨C, hC, he⟩ := exists_layer_velocity_remainder_jet_le (E := E) m k
  refine ⟨C, hC, ?_⟩
  intro s hs p hp w V u₀ hw hV hU ε t hε ht D D' hpos hpos' hd hd' A hA hwj hDj hDj'
  have hD : ContDiffOn ℝ ∞ D s := hV.sub (contDiffOn_const.mul hU)
  have hD' : ContDiffOn ℝ ∞ D' s :=
    hV.sub (contDiffOn_const.mul (hU.add (contDiffOn_const.mul hw)))
  have hj := he hs hp hw hD hD' hpos hpos' hd hd' hA hwj hDj hDj'
  have hf : ContDiffOn ℝ ∞ (fun x ↦ w x ^ k / (D x ^ k * D' x)) s :=
    (hw.pow k).div ((hD.pow k).mul hD') (fun x hx ↦
      mul_ne_zero (pow_ne_zero _ (hpos hx).ne') (hpos' hx).ne')
  have hfun : (fun x ↦ ε ^ b * ((u₀ x + ε * t * w x) - u₀ x) ^ k /
      (D x ^ k * D' x)) = (ε ^ (b + k) * t ^ k) •
        (fun x ↦ w x ^ k / (D x ^ k * D' x)) := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, mul_pow, pow_add]
    ring
  have ht₀ := ht.1
  have hA₀ := zero_le_one.trans hA
  intro j hjm
  rw [hfun, iteratedFDeriv_const_smul_apply ((hf.contDiffAt (hs.mem_nhds hp)).of_le (by simp)),
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (hj j hjm) (by positivity)).trans ?_
  rw [mul_comm (C * A ^ (k + m * k + m)), mul_assoc, mul_comm (t ^ k)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ ht.1 ht.2)) (by positivity)

/-- A uniform polynomial mixed-jet bound on a chosen radial region. The
weight is typically `1 + |r|` on the logarithmic interval and `1` on a
compact interval. -/
@[expose] def LayerJetGrowth {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (U : ι → Set E) (W : ι → E → ℝ) (f : ι → E → ℝ) : Prop :=
  ∃ C ≥ 0, ∃ b : ℕ, ∀ i p, p ∈ U i → LayerMovingJetLE m p (f i) (C * W i p ^ b)

private theorem layer_jetGrowth_add {ι : Type*} {m : ℕ} {U : ι → Set E}
    {W : ι → E → ℝ} (hW : ∀ i p, p ∈ U i → 1 ≤ W i p)
    {f g : ι → E → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (hfJ : LayerJetGrowth m U W f) (hgJ : LayerJetGrowth m U W g) :
    LayerJetGrowth m U W (fun i p ↦ f i p + g i p) := by
  obtain ⟨C, hC, b, hfc⟩ := hfJ
  obtain ⟨D, hD, d, hgc⟩ := hgJ
  refine ⟨C + D, add_nonneg hC hD, max b d, fun i p hp j hj ↦ ?_⟩
  change ‖iteratedFDeriv ℝ j (f i + g i) p‖ ≤ _
  rw [iteratedFDeriv_add_apply ((hf i).of_le (by simp)).contDiffAt
    ((hg i).of_le (by simp)).contDiffAt]
  refine (norm_add_le _ _).trans ((add_le_add (hfc i p hp j hj) (hgc i p hp j hj)).trans ?_)
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hW i p hp) (le_max_left _ _)) hC)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hW i p hp) (le_max_right _ _)) hD)

private theorem layer_jetGrowth_mul {ι : Type*} {m : ℕ} {U : ι → Set E}
    {W : ι → E → ℝ} (hW : ∀ i p, p ∈ U i → 1 ≤ W i p)
    {f g : ι → E → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (hfJ : LayerJetGrowth m U W f) (hgJ : LayerJetGrowth m U W g) :
    LayerJetGrowth m U W (fun i p ↦ f i p * g i p) := by
  obtain ⟨C, hC, b, hfc⟩ := hfJ
  obtain ⟨D, hD, d, hgc⟩ := hgJ
  refine ⟨2 ^ m * (C * D), by positivity, b + d, fun i p hp ↦ ?_⟩
  have hw := zero_le_one.trans (hW i p hp)
  convert layer_jet_mul isOpen_univ (mem_univ p) (hf i).contDiffOn (hg i).contDiffOn
    (mul_nonneg hC (pow_nonneg hw _)) (mul_nonneg hD (pow_nonneg hw _))
    (hfc i p hp) (hgc i p hp) using 1
  rw [pow_add]
  ring

private theorem layer_jetGrowth_pow {ι : Type*} {m : ℕ} {U : ι → Set E}
    {W : ι → E → ℝ} (hW : ∀ i p, p ∈ U i → 1 ≤ W i p)
    {f : ι → E → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hfJ : LayerJetGrowth m U W f)
    (k : ℕ) : LayerJetGrowth m U W (fun i p ↦ f i p ^ k) := by
  obtain ⟨C, hC, b, hfc⟩ := hfJ
  refine ⟨(2 ^ m * C) ^ k, by positivity, b * k, fun i p hp ↦ ?_⟩
  convert layer_jet_pow isOpen_univ (mem_univ p) (hf i).contDiffOn
    (mul_nonneg hC (pow_nonneg (zero_le_one.trans (hW i p hp)) _)) (hfc i p hp) k using 1
  rw [pow_mul, ← mul_pow]
  ring

private theorem layer_jetGrowth_const {ι : Type*} {m : ℕ} {U : ι → Set E}
    {W : ι → E → ℝ} {c : ι → ℝ} {C : ℝ} (hC : 0 ≤ C) (hc : ∀ i, |c i| ≤ C) :
    LayerJetGrowth m U W (fun i _ ↦ c i) := by
  refine ⟨C, hC, 0, fun i p _ j _ ↦ ?_⟩
  rw [pow_zero, mul_one]
  cases j with
  | zero => simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hc i
  | succ j => simpa only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero] using hC

private theorem layer_jetGrowth_inv {ι : Type*} {m : ℕ} {U : ι → Set E}
    {W : ι → E → ℝ} (hW : ∀ i p, p ∈ U i → 1 ≤ W i p)
    {f : ι → E → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hfpos : ∀ i p, 0 < f i p) (hfbox : ∀ i p, p ∈ U i → f i p ∈ Icc (1 / 2) 2)
    (hfJ : LayerJetGrowth m U W f) : LayerJetGrowth m U W (fun i p ↦ (f i p)⁻¹) := by
  obtain ⟨C, hC, b, hfc⟩ := hfJ
  obtain ⟨D, hD, hinv⟩ := layer_inverse_jet_bound (E := E) m
  refine ⟨D * (max 1 C) ^ m, by positivity, b * m, fun i p hp ↦ ?_⟩
  have hw := (hW i p hp)
  have hA : 1 ≤ max 1 C * W i p ^ b :=
    one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ hw)
  have hj : LayerMovingJetLE m p (f i) (max 1 C * W i p ^ b) := fun j hj ↦
    (hfc i p hp j hj).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  convert hinv isOpen_univ (mem_univ p) (hf i).contDiffOn (fun x _ ↦ hfpos i x)
    (hfbox i p hp) hA hj using 1
  rw [mul_pow, pow_mul, mul_assoc]

/-- Mixed-jet growth of the frozen radial and reaction Taylor coefficients
follows from the velocity, graph data and their normalized leading defects.
Both denominators here use the displaced inward velocity. -/
theorem layer_frozen_taylor_jetGrowth {ι : Type*} {m : ℕ} {U : ι → Set E}
    {W : ι → E → ℝ} (hW : ∀ i p, p ∈ U i → 1 ≤ W i p)
    (ε : ι → ℝ) (hε : ∀ i, 0 < ε i) (hε₁ : ∀ i, ε i ≤ 1)
    (V tilt Γ curvature radial speed Z u₀ : ι → E → ℝ)
    (hV : ∀ i, ContDiff ℝ ∞ (V i)) (ht : ∀ i, ContDiff ℝ ∞ (tilt i))
    (hΓ : ∀ i, ContDiff ℝ ∞ (Γ i)) (hc : ∀ i, ContDiff ℝ ∞ (curvature i))
    (hr : ∀ i, ContDiff ℝ ∞ (radial i)) (hd : ∀ i, ContDiff ℝ ∞ (speed i))
    (hZ : ∀ i, ContDiff ℝ ∞ (Z i)) (hu : ∀ i, ContDiff ℝ ∞ (u₀ i))
    (hpV : ∀ i p, 0 < V i p) (hpD : ∀ i p, 0 < V i p - ε i ^ 2 * u₀ i p)
    (hbV : ∀ i p, p ∈ U i → V i p ∈ Icc (1 / 2) 2)
    (hbD : ∀ i p, p ∈ U i → V i p - ε i ^ 2 * u₀ i p ∈ Icc (1 / 2) 2)
    (hVJ : LayerJetGrowth m U W V) (huJ : LayerJetGrowth m U W u₀)
    (hrJ : LayerJetGrowth m U W radial) (hdJ : LayerJetGrowth m U W speed)
    (hZJ : LayerJetGrowth m U W Z)
    (heV : LayerJetGrowth m U W (fun i p ↦ (1 - V i p) / ε i))
    (het : LayerJetGrowth m U W (fun i p ↦ (tilt i p - Γ i p) / ε i))
    (hec : LayerJetGrowth m U W (fun i p ↦ (curvature i p - Z i p) / ε i))
    (her : LayerJetGrowth m U W (fun i p ↦ (radial i p - (-1 + Z i p)) / ε i))
    (hed : LayerJetGrowth m U W (fun i p ↦ (speed i p - 1) / ε i))
    (k : ℕ) :
    LayerJetGrowth m U W
        (fun i p ↦ layerRadialTaylor (ε i) (V i p) (tilt i p) (Γ i p) (u₀ i p) k) ∧
      LayerJetGrowth m U W
        (fun i p ↦ layerZerothTaylor (ε i) (V i p) (curvature i p)
          (radial i p) (speed i p) (Z i p) (u₀ i p) k) := by
  let D (i : ι) (p : E) := V i p - ε i ^ 2 * u₀ i p
  have hD (i : ι) : ContDiff ℝ ∞ (D i) := (hV i).sub (contDiff_const.mul (hu i))
  have hDj : LayerJetGrowth m U W D := by
    simp_rw [D, sub_eq_add_neg, ← neg_mul]
    exact layer_jetGrowth_add hW hV (fun i ↦ contDiff_const.mul (hu i)) hVJ
      (layer_jetGrowth_mul hW (fun _ ↦ contDiff_const) hu
        (layer_jetGrowth_const zero_le_one (fun i ↦ by
          rw [abs_neg, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_one₀ (hε i).le (hε₁ i))) huJ)
  have hDi (i : ι) : ContDiff ℝ ∞ (fun p ↦ (D i p)⁻¹) :=
    (hD i).inv (fun p ↦ (hpD i p).ne')
  have hVi (i : ι) : ContDiff ℝ ∞ (fun p ↦ (V i p)⁻¹) :=
    (hV i).inv (fun p ↦ (hpV i p).ne')
  have hDiJ := layer_jetGrowth_inv hW hD hpD hbD hDj
  have hViJ := layer_jetGrowth_inv hW hV hpV hbV hVJ
  have hεp (j : ℕ) : LayerJetGrowth m U W (fun i _ ↦ ε i ^ j) :=
    layer_jetGrowth_const zero_le_one (fun i ↦ by
      rw [abs_of_nonneg (pow_nonneg (hε i).le _)]
      exact pow_le_one₀ (hε i).le (hε₁ i))
  have h1 : LayerJetGrowth m U W (fun _ _ ↦ 1) :=
    layer_jetGrowth_const zero_le_one (fun _ ↦ abs_one.le)
  have heVs (i : ι) : ContDiff ℝ ∞ (fun p ↦ (1 - V i p) / ε i) :=
    (contDiff_const.sub (hV i)).div_const _
  have hs (i : ι) : ContDiff ℝ ∞ (fun p ↦ (1 - V i p) / ε i * (1 + V i p) + ε i * V i p * u₀ i p) :=
    ((heVs i).mul (contDiff_const.add (hV i))).add ((contDiff_const.mul (hV i)).mul (hu i))
  have hsj := layer_jetGrowth_add hW
    (fun i ↦ (heVs i).mul ((contDiff_const (c := (1 : ℝ))).add (hV i)))
    (fun i ↦ ((contDiff_const (c := ε i)).mul (hV i)).mul (hu i))
    (layer_jetGrowth_mul hW heVs (fun i ↦ contDiff_const.add (hV i)) heV
      (layer_jetGrowth_add hW (fun _ ↦ contDiff_const) hV h1 hVJ))
    (layer_jetGrowth_mul hW (fun i ↦ contDiff_const.mul (hV i)) hu
      (by simpa only [pow_one] using
        layer_jetGrowth_mul hW (fun _ ↦ contDiff_const) hV (hεp 1) hVJ) huJ)
  have hrec (i : ι) : ContDiff ℝ ∞ (fun p ↦ layerVelocityReciprocal (ε i) (V i p) (u₀ i p)) := by
    simp only [layerVelocityReciprocal, one_div, mul_inv_rev]
    exact (hDi i).mul (hVi i)
  have hrecJ : LayerJetGrowth m U W
      (fun i p ↦ layerVelocityReciprocal (ε i) (V i p) (u₀ i p)) := by
    simp only [layerVelocityReciprocal, one_div, mul_inv_rev]
    exact layer_jetGrowth_mul hW hDi hVi hDiJ hViJ
  have hx := layer_jetGrowth_mul hW hs hrec hsj hrecJ
  have hxs (i : ι) := (hs i).mul (hrec i)
  constructor
  · cases k with
    | zero =>
      simp_rw [layerRadialTaylor, layer_normalized_radial_center _ (hε _).ne'
        (hpV _ _).ne' (hpD _ _).ne']
      exact layer_jetGrowth_add hW (fun i ↦ ((ht i).sub (hΓ i)).div_const _)
        (fun i ↦ (hu i).mul (hxs i)) het (layer_jetGrowth_mul hW hu hxs huJ hx)
    | succ k =>
      cases k with
      | zero =>
        simp only [layerRadialTaylor, layerRadialTaylorOne, div_eq_mul_inv, ← inv_pow]
        have hεu := layer_jetGrowth_mul hW (fun _ ↦ contDiff_const) hu (hεp 1) huJ
        simp only [pow_one] at hεu
        have hin := layer_jetGrowth_add hW heVs (fun i ↦ (contDiff_const (c := ε i)).mul (hu i))
          heV hεu
        have hmid := layer_jetGrowth_add hW (fun _ ↦ contDiff_const) hD h1 hDj
        exact layer_jetGrowth_mul hW (fun i ↦
          ((heVs i).add ((contDiff_const (c := ε i)).mul (hu i))).mul
            ((contDiff_const (c := (1 : ℝ))).add (hD i)))
          (fun i ↦ (hDi i).pow 2)
          (layer_jetGrowth_mul hW (fun i ↦ (heVs i).add (contDiff_const.mul (hu i)))
            (fun i ↦ contDiff_const.add (hD i)) hin hmid)
          (layer_jetGrowth_pow hW hDi hDiJ 2)
      | succ k =>
        simp only [layerRadialTaylor, layerRadialTaylorHigher, div_eq_mul_inv, ← inv_pow]
        exact layer_jetGrowth_mul hW (fun _ ↦ contDiff_const) (fun i ↦ (hDi i).pow (k + 3))
          (hεp _) (layer_jetGrowth_pow hW hDi hDiJ _)
  · cases k with
    | zero =>
      simp_rw [layerZerothTaylor, layer_normalized_zeroth_center _ (hε _).ne'
        (hpV _ _).ne' (hpD _ _).ne']
      have hcs (i : ι) : ContDiff ℝ ∞ (fun p ↦ (curvature i p - Z i p) / ε i) :=
        ((hc i).sub (hZ i)).div_const _
      have hrs (i : ι) : ContDiff ℝ ∞ (fun p ↦ (radial i p - (-1 + Z i p)) / ε i) :=
        ((hr i).sub (contDiff_const.add (hZ i))).div_const _
      have hds (i : ι) : ContDiff ℝ ∞ (fun p ↦ (speed i p - 1) / ε i) :=
        ((hd i).sub contDiff_const).div_const _
      have hzj : LayerJetGrowth m U W (fun i p ↦ -1 + 2 * Z i p) :=
        layer_jetGrowth_add hW (fun _ ↦ contDiff_const)
          (fun i ↦ contDiff_const.mul (hZ i))
          (layer_jetGrowth_const zero_le_one (fun _ ↦ by norm_num))
          (layer_jetGrowth_mul hW (fun _ ↦ contDiff_const) hZ
            (layer_jetGrowth_const (C := 2) (by norm_num) (fun _ ↦ by norm_num)) hZJ)
      exact layer_jetGrowth_add hW
        (fun i ↦ (hd i).mul (((hcs i).add (hrs i)).add ((hr i).mul (hxs i))))
        (fun i ↦ (hds i).mul (contDiff_const.add (contDiff_const.mul (hZ i))))
        (layer_jetGrowth_mul hW hd
          (fun i ↦ ((hcs i).add (hrs i)).add ((hr i).mul (hxs i))) hdJ
          (layer_jetGrowth_add hW (fun i ↦ (hcs i).add (hrs i))
            (fun i ↦ (hr i).mul (hxs i)) (layer_jetGrowth_add hW hcs hrs hec her)
            (layer_jetGrowth_mul hW hr hxs hrJ hx)))
        (layer_jetGrowth_mul hW hds
          (fun i ↦ contDiff_const.add (contDiff_const.mul (hZ i))) hed hzj)
    | succ k =>
      simp only [layerZerothTaylor, layerZerothTaylorSucc, div_eq_mul_inv, ← inv_pow]
      exact layer_jetGrowth_mul hW
        (fun i ↦ ((hd i).mul (hr i)).mul (hVi i))
        (fun i ↦ (contDiff_const (c := ε i ^ (2 * k + 1))).mul ((hDi i).pow (k + 2)))
        (layer_jetGrowth_mul hW (fun i ↦ (hd i).mul (hr i)) hVi
          (layer_jetGrowth_mul hW hd hr hdJ hrJ) hViJ)
        (layer_jetGrowth_mul hW (fun _ ↦ contDiff_const) (fun i ↦ (hDi i).pow (k + 2))
          (hεp _) (layer_jetGrowth_pow hW hDi hDiJ _))

/-- Along the segment to `u₀ + ε * w`, the radial Taylor error through degree
`n + 1` has mixed-jet size `ε^(3*n+3)` times a polynomial in the input jet
budget. The center and the segment endpoint both use the actual velocity
denominator. -/
theorem exists_layer_normalized_radial_segment_jet_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (m n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {s : Set E}, IsOpen s → ∀ {p : E}, p ∈ s →
      ∀ {w V u₀ tilt Γ : E → ℝ}, ContDiffOn ℝ ∞ w s → ContDiffOn ℝ ∞ V s →
        ContDiffOn ℝ ∞ u₀ s → (∀ x ∈ s, V x ≠ 0) →
        ∀ {ε t : ℝ}, 0 < ε → t ∈ Icc (0 : ℝ) 1 →
          let u := fun x ↦ u₀ x + ε * t * w x
          let D := fun x ↦ V x - ε ^ 2 * u₀ x
          let D' := fun x ↦ V x - ε ^ 2 * u x
          MapsTo D s (Ioi 0) → MapsTo D' s (Ioi 0) →
          D p ∈ Icc (1 / 2) 2 → D' p ∈ Icc (1 / 2) 2 →
          ∀ {A : ℝ}, 1 ≤ A → LayerMovingJetLE m p w A →
            LayerMovingJetLE m p D A → LayerMovingJetLE m p D' A →
            LayerMovingJetLE m p (fun x ↦
              layerNormalizedRadial ε (V x) (tilt x) (Γ x) (u x) -
                (layerNormalizedRadial ε (V x) (tilt x) (Γ x) (u₀ x) +
                  layerRadialTaylorOne ε (V x) (u₀ x) * (u x - u₀ x) +
                  ∑ k ∈ Finset.range n,
                    layerRadialTaylorHigher ε (V x) (u₀ x) k * (u x - u₀ x) ^ (k + 2)))
              (C * A ^ (n + 2 + m * (n + 2) + m) * ε ^ (3 * n + 3)) := by
  obtain ⟨C, hC, hj⟩ := exists_layer_velocity_segment_remainder_jet_le (E := E)
    m (n + 2) (2 * n + 1)
  refine ⟨C, hC, ?_⟩
  intro s hs p hp w V u₀ tilt Γ hw hV hU hV₀ ε t hε ht u D D' hpD hpD' hbox hbox' A hA hwj hDj hDj'
  have h := hj hs hp hw hV hU hε.le ht hpD hpD' hbox hbox' hA hwj hDj hDj'
  have he : EqOn (fun x ↦ layerNormalizedRadial ε (V x) (tilt x) (Γ x) (u x) -
      (layerNormalizedRadial ε (V x) (tilt x) (Γ x) (u₀ x) +
        layerRadialTaylorOne ε (V x) (u₀ x) * (u x - u₀ x) +
        ∑ k ∈ Finset.range n,
          layerRadialTaylorHigher ε (V x) (u₀ x) k * (u x - u₀ x) ^ (k + 2)))
      (fun x ↦ ε ^ (2 * n + 1) * (u x - u₀ x) ^ (n + 2) / (D x ^ (n + 2) * D' x)) s := by
    intro x hx
    dsimp only
    rw [layer_normalized_radial_taylor ε hε.ne' (hV₀ x hx) (hpD hx).ne' (hpD' hx).ne' n,
      add_sub_cancel_left]
  intro j hjm
  rw [← iteratedFDerivWithin_of_isOpen _ hs hp, iteratedFDerivWithin_congr he hp,
    iteratedFDerivWithin_of_isOpen _ hs hp, show 3 * n + 3 = 2 * n + 1 + (n + 2) by omega]
  exact h j hjm

/-- Along the segment to `u₀ + ε * w`, the reaction Taylor error through
degree `n` has mixed-jet size `ε^(3*n+2)` with the velocity multiplier
controlled by the original radial derivative and graph speed. -/
theorem exists_layer_normalized_zeroth_segment_jet_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (m n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {s : Set E}, IsOpen s → ∀ {p : E}, p ∈ s →
      ∀ {w V u₀ curvature radial speed Z : E → ℝ},
        ContDiffOn ℝ ∞ w s → ContDiffOn ℝ ∞ V s → ContDiffOn ℝ ∞ u₀ s →
        ContDiffOn ℝ ∞ radial s → ContDiffOn ℝ ∞ speed s →
        MapsTo V s (Ioi 0) → V p ∈ Icc (1 / 2) 2 →
        ∀ {ε t : ℝ}, 0 < ε → t ∈ Icc (0 : ℝ) 1 →
          let u := fun x ↦ u₀ x + ε * t * w x
          let D := fun x ↦ V x - ε ^ 2 * u₀ x
          let D' := fun x ↦ V x - ε ^ 2 * u x
          MapsTo D s (Ioi 0) → MapsTo D' s (Ioi 0) →
          D p ∈ Icc (1 / 2) 2 → D' p ∈ Icc (1 / 2) 2 →
          ∀ {A : ℝ}, 1 ≤ A → LayerMovingJetLE m p w A → LayerMovingJetLE m p V A →
            LayerMovingJetLE m p D A → LayerMovingJetLE m p D' A →
            LayerMovingJetLE m p speed A → LayerMovingJetLE m p radial A →
            LayerMovingJetLE m p (fun x ↦
              layerNormalizedZeroth ε (V x) (curvature x) (radial x) (speed x) (Z x) (u x) -
                (layerNormalizedZeroth ε (V x) (curvature x) (radial x) (speed x) (Z x) (u₀ x) +
                  ∑ k ∈ Finset.range n,
                    layerZerothTaylorSucc ε (V x) (radial x) (speed x) (u₀ x) k *
                      (u x - u₀ x) ^ (k + 1)))
              (C * A ^ (2 + m + (n + 1 + m * (n + 1) + m)) * ε ^ (3 * n + 2)) := by
  obtain ⟨C, hC, hj⟩ := exists_layer_velocity_segment_remainder_jet_le (E := E)
    m (n + 1) (2 * n + 1)
  obtain ⟨K, hK, hInv⟩ := layer_inverse_jet_bound (E := E) m
  refine ⟨2 ^ m * (2 ^ m * (2 ^ m * K)) * C, by positivity, ?_⟩
  intro s hs p hp w V u₀ curvature radial speed Z hw hV hU hr hd hV₀ hv
    ε t hε ht u D D' hpD hpD' hbox hbox' A hA hwj hVj hDj hDj' hdj hrj
  have hA₀ := zero_le_one.trans hA
  have h := hj hs hp hw hV hU hε.le ht hpD hpD' hbox hbox' hA hwj hDj hDj'
  have hi := hInv hs hp hV hV₀ hv hA hVj
  have hVs := hV.inv (fun x hx ↦ (hV₀ hx).ne')
  have hdrc := layer_jet_mul hs hp hd hr hA₀ hA₀ hdj hrj
  have hmul := layer_jet_mul hs hp (hd.mul hr) hVs (by positivity) (by positivity) hdrc hi
  have hD : ContDiffOn ℝ ∞ D s := hV.sub (contDiffOn_const.mul hU)
  have hD' : ContDiffOn ℝ ∞ D' s :=
    hV.sub (contDiffOn_const.mul (hU.add (contDiffOn_const.mul hw)))
  have hu : ContDiffOn ℝ ∞ u s := hU.add (contDiffOn_const.mul hw)
  have hrem : ContDiffOn ℝ ∞
      (fun x ↦ ε ^ (2 * n + 1) * (u x - u₀ x) ^ (n + 1) / (D x ^ (n + 1) * D' x)) s :=
    (contDiffOn_const.mul ((hu.sub hU).pow _)).div ((hD.pow _).mul hD') (fun x hx ↦
      mul_ne_zero (pow_ne_zero _ (hpD hx).ne') (hpD' hx).ne')
  have he : EqOn (fun x ↦
      layerNormalizedZeroth ε (V x) (curvature x) (radial x) (speed x) (Z x) (u x) -
        (layerNormalizedZeroth ε (V x) (curvature x) (radial x) (speed x) (Z x) (u₀ x) +
          ∑ k ∈ Finset.range n, layerZerothTaylorSucc ε (V x) (radial x) (speed x) (u₀ x) k *
            (u x - u₀ x) ^ (k + 1)))
      (fun x ↦ (speed x * radial x * (V x)⁻¹) *
        (ε ^ (2 * n + 1) * (u x - u₀ x) ^ (n + 1) / (D x ^ (n + 1) * D' x))) s := by
    intro x hx
    dsimp only
    rw [layer_normalized_zeroth_taylor ε hε.ne' (hV₀ hx).ne' (hpD hx).ne' (hpD' hx).ne' n,
      add_sub_cancel_left]
    rfl
  intro j hjm
  rw [← iteratedFDerivWithin_of_isOpen _ hs hp, iteratedFDerivWithin_congr he hp,
    iteratedFDerivWithin_of_isOpen _ hs hp]
  have hprod := layer_jet_mul hs hp ((hd.mul hr).mul hVs) hrem
    (by positivity) (by positivity) hmul h
  refine (hprod j hjm).trans_eq ?_
  rw [show 3 * n + 2 = 2 * n + 1 + (n + 1) by omega, pow_add A (2 + m), pow_add A 2 m, pow_two A]
  ring

end Remainder

section Graph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The exact graph equation written with the normalized frozen coefficient
functions, using the actual inward trace and inward radial derivative at the
same displaced graph point as the corrected solution. -/
theorem flat_graph_layer_equation_normalized
    {G Gin R Rin : ℝ × E → ℝ} {B : ℝ → E → ℝ}
    (hG : ContDiff ℝ 2 G) (hGin : ContDiff ℝ 2 Gin)
    (hR : ContDiff ℝ 1 R) (hRin : ContDiff ℝ 1 Rin)
    (hGR : ∀ p, R p = 2 * fderiv ℝ G p (1, 0))
    (hGinRin : ∀ p, Rin p = 2 * fderiv ℝ Gin p (1, 0))
    {ε r dB : ℝ} (L Γ Z : ℝ) (x D0 Y1 Y2 : E)
    (hB : ContDiff ℝ 2 (B r))
    (hBr : HasDerivAt (fun t ↦ B t x) (-(ε ^ 2) * dB) r)
    (hε : ε ≠ 0) (hdB : dB ≠ 0) (hU : R (B r x, x) ≠ 0)
    (hUin : Rin (B r x, x) ≠ 0) :
    let P := fun y ↦ (B r y, y)
    let U := R ∘ P
    let V := Rin ∘ P
    let u := fun y ↦ (V y - U y) / ε ^ 2
    let h := fun y ↦ (G (P y) - Gin (P y)) / ε ^ 4
    let ur := deriv (fun t ↦ (Rin (B t x, x) - R (B t x, x)) / ε ^ 2) r
    let yB := (fderiv ℝ (B r) x Y1, fderiv ℝ (B r) x Y2)
    let tilt := -graphTilt ε (B r x) (V x) (fderiv ℝ (B r) x D0) yB / ε ^ 2
    let curvature := -(graphSecond (B r) x Y1 + graphSecond (B r) x Y2) / (4 * ε ^ 2)
    let transport := fderiv ℝ u x D0 / ε -
      planarDot yB (fderiv ℝ u x Y1, fderiv ℝ u x Y2) / (2 * ε ^ 2)
    let residual := fun (F S : ℝ × E → ℝ) ↦
      flatGraphResidual ε (B r x) (S (P x)) (fderiv ℝ S (P x) (1, 0)) L
        (fderiv ℝ S (P x) (0, D0))
        (graphSecond F (P x) (0, Y1) + graphSecond F (P x) (0, Y2))
    (Γ + u x + ε * layerNormalizedRadial ε (V x) tilt Γ (u x)) * ur +
      dB * transport - dB / 2 * (graphSecond h x Y1 + graphSecond h x Y2) +
      (-1 + 2 * Z + ε *
        layerNormalizedZeroth ε (V x) curvature (fderiv ℝ Rin (P x) (1, 0)) dB Z (u x)) *
        u x = dB / ε ^ 2 * residual Gin Rin - dB / ε ^ 2 * residual G R := by
  intro P U V u h ur yB tilt curvature transport residual
  have huv : V x - ε ^ 2 * u x = U x := by
    dsimp only [u]
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero 2 hε)]
    ring
  have hA : Γ + u x + ε * layerNormalizedRadial ε (V x) tilt Γ (u x) =
      tilt + u x / (V x * U x) := by
    unfold layerNormalizedRadial layerVelocityReciprocal
    rw [huv, ← mul_div_assoc, mul_div_cancel_left₀ _ hε]
    ring
  have hc : -1 + 2 * Z + ε *
      layerNormalizedZeroth ε (V x) curvature (fderiv ℝ Rin (P x) (1, 0)) dB Z (u x) =
      dB * (curvature + fderiv ℝ Rin (P x) (1, 0) / (V x * U x)) := by
    unfold layerNormalizedZeroth layerVelocityReciprocal
    rw [huv, ← mul_div_assoc, mul_div_cancel_left₀ _ hε]
    ring
  rw [hA, hc]
  exact flat_graph_layer_equation hG hGin hR hRin hGR hGinRin L x D0 Y1 Y2 hB hBr
    hε hdB hU hUin

/-- Dividing the corrected tilt error by epsilon leaves one explicit
power of epsilon in its mixed jets. -/
theorem layer_normalized_corrected_tilt_error_jets
    {ε K M C : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (J : ℝ) (v₀ v₁ v₂ vᵣ : E)
    {F : ℝ × E → ℝ} (hF : ContDiff ℝ ∞ F) {B g χ e m Γ : E → ℝ}
    (hB : ContDiff ℝ ∞ B) (hg : ContDiff ℝ ∞ g)
    (hχ : ContDiff ℝ ∞ χ) (he₀ : ContDiff ℝ ∞ e) (hm : ContDiff ℝ ∞ m)
    (hΓ : ContDiff ℝ ∞ Γ)
    (htransport : ∀ q, inwardTraceDirectional v₀ g q = χ q * (e q - m q))
    (he : e = layerMovingDefect ε (layerMovingNegativeTilt ε J v₀ v₁ v₂ vᵣ F B) Γ)
    {n : ℕ} {p : E}
    (hBjet : LayerMovingJetLE (n + 1) p B K)
    (hcorjet : LayerMovingJetLE (n + 1) p (fun q ↦ B q - ε ^ 2 * g q) K)
    (hgjet : LayerMovingJetLE (n + 1) p g C) (hM : 0 ≤ M)
    (hF₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j ≤ n,
      ‖iteratedFDeriv ℝ j (inwardTraceDirectional (1, 0) F)
        ((1 - t) * (ε * B p) + t * (ε * (B p - ε ^ 2 * g p)), p)‖ ≤ M) :
    LayerMovingJetLE n p (fun q ↦
      (layerMovingNegativeTilt ε J v₀ v₁ v₂ vᵣ F (fun z ↦ B z - ε ^ 2 * g z) q -
        (Γ q + ε * ((1 - χ q) * e q + χ q * m q))) / ε)
      (ε * (C + 2 ^ n * (C * (n.factorial * M * max 1 K ^ n)) +
        4⁻¹ * (2 ^ n * (C * (K + K))) *
          (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 + (J ^ 2)⁻¹ * ‖vᵣ‖ ^ 2))) := by
  let A : E → ℝ := fun z ↦ B z - ε ^ 2 * g z
  have hA : ContDiff ℝ ∞ A := hB.sub (contDiff_const.mul hg)
  have dir (v : E) := contDiff_inwardTraceDirectional hA v
  have hs : ContDiff ℝ ∞ (layerMovingSlope J v₁ v₂ vᵣ A) :=
    ((((dir v₁).pow 2).add ((dir v₂).pow 2)).sub
      (contDiff_const.mul ((dir vᵣ).pow 2))).div_const _
  have htrace : ContDiff ℝ ∞ (fun q ↦ F (ε * A q, q)) :=
    hF.comp ((contDiff_const.mul hA).prodMk contDiff_id)
  have ht : ContDiff ℝ ∞ (layerMovingNegativeTilt ε J v₀ v₁ v₂ vᵣ F A) :=
    ((((dir v₀).div_const ε).sub hA).sub (htrace.div_const ε)).sub hs
  have hd := ht.sub (hΓ.add ((contDiff_const (c := ε)).mul
    ((((contDiff_const (c := (1 : ℝ))).sub hχ).mul he₀).add (hχ.mul hm))))
  have hj := layerMovingNegativeTilt_corrected_jets hε hε₁ J v₀ v₁ v₂ vᵣ hF hB hg
    htransport he hBjet hcorjet hgjet hM hF₁
  intro j hjn
  rw [show (fun q ↦
      (layerMovingNegativeTilt ε J v₀ v₁ v₂ vᵣ F A q -
        (Γ q + ε * ((1 - χ q) * e q + χ q * m q))) / ε) =
      ε⁻¹ • (fun q ↦ layerMovingNegativeTilt ε J v₀ v₁ v₂ vᵣ F A q -
        (Γ q + ε * ((1 - χ q) * e q + χ q * m q))) from funext fun _ ↦ div_eq_inv_mul _ _,
    iteratedFDeriv_const_smul_apply ((hd.of_le (by simp)).contDiffAt),
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
  refine (mul_le_mul_of_nonneg_left (hj j hjn) (inv_nonneg.mpr hε.le)).trans_eq ?_
  field_simp [hε.ne']

/-- Dividing the fourth-order graph speed change by epsilon leaves an
order-epsilon jet error for the normalized speed correction. -/
theorem layer_normalized_corrected_speed_error_jets {ε C : ℝ} (hε : 0 < ε)
    {n : ℕ} {p v : E} {B g : E → ℝ}
    (hB : ContDiff ℝ ∞ B) (hg : ContDiff ℝ ∞ g)
    (hgjet : LayerMovingJetLE (n + 1) p g C) :
    LayerMovingJetLE n p (fun q ↦
      (-inwardTraceDirectional v (fun z ↦ B z - ε ^ 4 * g z) q / ε ^ 2 -
        (-inwardTraceDirectional v B q / ε ^ 2)) / ε)
      (ε * (C * ‖v‖)) := by
  have h₄ : ContDiff ℝ ∞ (fun z ↦ B z - ε ^ 4 * g z) := hB.sub (contDiff_const.mul hg)
  have hd := ((contDiff_inwardTraceDirectional h₄ v).neg.div_const (ε ^ 2)).sub
    ((contDiff_inwardTraceDirectional hB v).neg.div_const (ε ^ 2))
  have hj := layerMoving_corrected_speed_jets hε.ne' hB hg (v := v) hgjet
  intro j hjn
  rw [show (fun q ↦
      (-inwardTraceDirectional v (fun z ↦ B z - ε ^ 4 * g z) q / ε ^ 2 -
        (-inwardTraceDirectional v B q / ε ^ 2)) / ε) =
      ε⁻¹ • (fun q ↦
        -inwardTraceDirectional v (fun z ↦ B z - ε ^ 4 * g z) q / ε ^ 2 -
          (-inwardTraceDirectional v B q / ε ^ 2)) from funext fun _ ↦
            div_eq_inv_mul _ _]
  rw [iteratedFDeriv_const_smul_apply ((hd.of_le (by simp)).contDiffAt),
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
  refine (mul_le_mul_of_nonneg_left (hj j hjn) (inv_nonneg.mpr hε.le)).trans_eq ?_
  field_simp [hε.ne']

end Graph

section Fourier

private theorem iteratedFDeriv_affine_apply
    {X Y G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : Y → G} (hF : ContDiff ℝ ∞ F) (J : X →L[ℝ] Y) (b : Y)
    (n : ℕ) (x : X) (v : Fin n → X) :
    iteratedFDeriv ℝ n (fun y ↦ F (J y + b)) x v =
      iteratedFDeriv ℝ n F (J x + b) (fun k ↦ J (v k)) := by
  have hFb : ContDiff ℝ ∞ (F ∘ (· + b)) :=
    hF.comp (contDiff_id.add contDiff_const)
  change iteratedFDeriv ℝ n ((F ∘ (· + b)) ∘ J) x v = _
  rw [J.iteratedFDeriv_comp_right hFb x (by simp)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, Function.comp_def,
    iteratedFDeriv_comp_add_right]

private theorem deriv_iteratedFDeriv_affine_apply
    {Y G : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : Y → G} (hF : ContDiff ℝ ∞ F) (J : ℝ →L[ℝ] Y) (b : Y)
    (n : ℕ) (x : ℝ) (v : Fin n → Y) :
    deriv (fun y ↦ iteratedFDeriv ℝ n F (J y + b) v) x =
      iteratedFDeriv ℝ (n + 1) F (J x + b) (Fin.cons (J 1) v) := by
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ Y) G v
  have hjet : ContDiff ℝ ∞ (iteratedFDeriv ℝ n F) := hF.iteratedFDeriv_right (by simp)
  have hLe : ContDiff ℝ ∞ (fun y ↦ iteratedFDeriv ℝ n F y v) := L.contDiff.comp hjet
  have hL := hLe.differentiable (by simp) (J x + b)
  have ha : HasDerivAt (fun y ↦ J y + b) (J 1) x :=
    (J.hasFDerivAt.hasDerivAt).add_const b
  have heq := (hL.hasFDerivAt.comp_hasDerivAt x ha).deriv
  rw [Function.comp_def] at heq
  rw [heq]
  symm
  simpa only [Fin.cons_zero, Fin.tail_cons] using
    (hjet.differentiable (by simp) (J x + b)).iteratedFDeriv_succ_apply_left' (m := Fin.cons (J 1) v)

private def prependDirection {Y : Type*} (d : Y) {n : ℕ} (v : Fin n → Y) :
    (r : ℕ) → Fin (n + r) → Y
  | 0 => v
  | r + 1 => Fin.cons d (prependDirection d v r)

private theorem iteratedDeriv_iteratedFDeriv_affine_apply
    {Y G : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : Y → G} (hF : ContDiff ℝ ∞ F) (J : ℝ →L[ℝ] Y) (b : Y)
    (n r : ℕ) (x : ℝ) (v : Fin n → Y) :
    iteratedDeriv r (fun y ↦ iteratedFDeriv ℝ n F (J y + b) v) x =
      iteratedFDeriv ℝ (n + r) F (J x + b) (prependDirection (J 1) v r) := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    rw [iteratedDeriv_succ, funext ih, deriv_iteratedFDeriv_affine_apply hF]
    rfl

private theorem prod_norm_prependDirection
    {Y : Type*} [NormedAddCommGroup Y] (d : Y) (hd : ‖d‖ ≤ 1)
    {n : ℕ} (v : Fin n → Y) (r : ℕ) :
    ∏ j, ‖prependDirection d v r j‖ ≤ ∏ j, ‖v j‖ := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    change (∏ j : Fin ((n + r) + 1), ‖Fin.cons (α := fun _ ↦ Y) d (prependDirection d v r) j‖) ≤ _
    rw [Fin.prod_univ_succ (fun j : Fin ((n + r) + 1) ↦
      ‖Fin.cons (α := fun _ ↦ Y) d (prependDirection d v r) j‖), Fin.cons_zero]
    simp only [Fin.cons_succ]
    exact (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hd).trans ih

/-- Total Fréchet jets of a torus lift bound the mixed slow and two-angle jets
used by the weighted Fourier summability theorem. -/
theorem norm_torusTiltAngularJet_iteratedFDeriv_le
    {F : ProfilePoint × (ℝ × ℝ) → ℂ} (hF : ContDiff ℝ ∞ F)
    (x : ProfilePoint) (θ : ℝ × ℝ) (n r s : ℕ) (v : Fin n → ProfilePoint) :
    ‖torusTiltAngularJet r s
      (fun α ↦ iteratedFDeriv ℝ n (fun y ↦ F (y, α)) x v) θ‖ ≤
        ‖iteratedFDeriv ℝ (n + r + s) F (x, θ)‖ * ∏ j, ‖v j‖ := by
  let J := ContinuousLinearMap.inl ℝ ProfilePoint (ℝ × ℝ)
  let K := ContinuousLinearMap.inr ℝ ProfilePoint (ℝ × ℝ)
  let J₁ := K.comp (ContinuousLinearMap.inl ℝ ℝ ℝ)
  let J₂ := K.comp (ContinuousLinearMap.inr ℝ ℝ ℝ)
  let w : Fin n → ProfilePoint × (ℝ × ℝ) := fun k ↦ J (v k)
  have hw (α : ℝ × ℝ) :
      iteratedFDeriv ℝ n (fun y ↦ F (y, α)) x v = iteratedFDeriv ℝ n F (x, α) w := by
    simpa [J, w] using iteratedFDeriv_affine_apply hF J (0, α) n x v
  have h₁ (t : ℝ) :
      iteratedDeriv r (fun u ↦ iteratedFDeriv ℝ n F (x, (u, t)) w) θ.1 =
        iteratedFDeriv ℝ (n + r) F (x, (θ.1, t)) (prependDirection (J₁ 1) w r) := by
    simpa [J₁, K] using iteratedDeriv_iteratedFDeriv_affine_apply hF J₁ (x, (0, t)) n r θ.1 w
  have h₂ :
      iteratedDeriv s (fun t ↦
        iteratedFDeriv ℝ (n + r) F (x, (θ.1, t)) (prependDirection (J₁ 1) w r)) θ.2 =
      iteratedFDeriv ℝ (n + r + s) F (x, θ)
        (prependDirection (J₂ 1) (prependDirection (J₁ 1) w r) s) := by
    simpa [J₂, K, Prod.eta] using iteratedDeriv_iteratedFDeriv_affine_apply hF J₂
      (x, (θ.1, 0)) (n + r) s θ.2 (prependDirection (J₁ 1) w r)
  unfold torusTiltAngularJet
  simp_rw [hw, h₁, h₂]
  apply (ContinuousMultilinearMap.le_opNorm _ _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (prod_norm_prependDirection _ (by simp [J₂, K]) _ _).trans
    ((prod_norm_prependDirection _ (by simp [J₁, K]) _ _).trans ?_)
  simp [w, J]

local notation "LayerLift" => ProfilePoint × (ℝ × ℝ)
local notation "T₂" => (2 * Real.pi)
local notation "I₂" => (Icc (0 : ℝ) T₂)

private theorem layer_profile_of_torus_exists (a : ℝ) {F : LayerLift → ℂ}
    (hF : ContDiff ℝ ∞ F)
    (hp₁ : ∀ x t, Function.Periodic (fun s ↦ F (x, s, t)) T₂)
    (hp₂ : ∀ x s, Function.Periodic (fun t ↦ F (x, s, t)) T₂) :
    ∃ f : SlowProfile a, ∀ x : profileDomain a, ∀ q,
      f x q = torusTiltLatticeCoeff (fun θ ↦ F (x, θ)) q := by
  let c (x : ProfilePoint) := torusTiltLatticeCoeff (fun θ ↦ F (x, θ))
  have hc (q : WaveLattice) : ContDiff ℝ ∞ (fun x ↦ c x q) := contDiff_torusTiltLatticeCoeff hF q
  have hloc : LocallyRapidProfile a c := by
    apply LocallyRapidProfile.of_compact_bounds (fun q ↦ (hc q).contDiffOn)
    intro K hK hKa n j
    have hb (n r s : ℕ) : ∃ M ≥ (0 : ℝ), ∀ (_ : Unit) x, x ∈ K →
        ∀ θ ∈ I₂ ×ˢ I₂, ∀ v : Fin n → ProfilePoint,
        ‖torusTiltAngularJet r s
          (fun α ↦ iteratedFDeriv ℝ n (fun y ↦ F (y, α)) x v) θ‖ ≤
          M * (1 : ℝ) * ∏ k, ‖v k‖ := by
      have hk := hK.prod (isCompact_Icc.prod isCompact_Icc :
        IsCompact (I₂ ×ˢ I₂))
      obtain ⟨M, hM⟩ := hk.exists_bound_of_continuousOn
        (hF.continuous_iteratedFDeriv (by simp :
          ((n + r + s : ℕ) : ℕ∞ω) ≤ ∞)).continuousOn
      refine ⟨max 0 M, le_max_left _ _, fun _ x hx θ hθ v ↦ ?_⟩
      rw [mul_one]
      exact (norm_torusTiltAngularJet_iteratedFDeriv_le hF x θ n r s v).trans
        (mul_le_mul_of_nonneg_right ((hM _ ⟨hx, hθ⟩).trans (le_max_right _ _))
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
    obtain ⟨C, hC, hbound⟩ :=
      exists_weighted_torusTiltLatticeCoeff_family_le (F := fun _ : Unit ↦ F)
        (fun _ ↦ hF) (fun _ ↦ hp₁) (fun _ ↦ hp₂) (fun _ ↦ K) (fun _ _ ↦ 1)
        (fun _ _ _ ↦ zero_le_one) hb n j
    refine ⟨C, hC, fun x hx q ↦ ?_⟩
    rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_profile_domain a)
      ((hc q).of_le (by simp)).contDiffAt (hKa hx)]
    simpa only [mul_one] using hbound () x hx q
  exact ⟨SlowProfile.ofProfile c hloc, fun _ _ ↦ rfl⟩

/-- Smooth doubly periodic lifts yield slow profiles with exactly their joint
Fourier coefficients. -/
noncomputable def layerTorusProfile (a : ℝ) {F : LayerLift → ℂ}
    (hF : ContDiff ℝ ∞ F)
    (hp₁ : ∀ x t, Function.Periodic (fun s ↦ F (x, s, t)) T₂)
    (hp₂ : ∀ x s, Function.Periodic (fun t ↦ F (x, s, t)) T₂) : SlowProfile a :=
  (layer_profile_of_torus_exists a hF hp₁ hp₂).choose

/-- The bundled profile recovers the original lifted Fourier coefficients. -/
theorem layerTorusProfile_apply (a : ℝ) {F : LayerLift → ℂ} (hF : ContDiff ℝ ∞ F)
    (hp₁ : ∀ x t, Function.Periodic (fun s ↦ F (x, s, t)) T₂)
    (hp₂ : ∀ x s, Function.Periodic (fun t ↦ F (x, s, t)) T₂)
    (x : profileDomain a) (q : WaveLattice) :
    layerTorusProfile a hF hp₁ hp₂ x q = torusTiltLatticeCoeff (fun θ ↦ F (x, θ)) q :=
  (layer_profile_of_torus_exists a hF hp₁ hp₂).choose_spec x q

private theorem layerTorusProfile_jetSeminorm_eq (a : ℝ) {F : LayerLift → ℂ}
    (hF : ContDiff ℝ ∞ F)
    (hp₁ : ∀ x t, Function.Periodic (fun s ↦ F (x, s, t)) T₂)
    (hp₂ : ∀ x s, Function.Periodic (fun t ↦ F (x, s, t)) T₂)
    (n j : ℕ) (x : profileDomain a) :
    (layerTorusProfile a hF hp₁ hp₂).jetSeminorm n j x =
      ∑' q, latticeWeight q ^ j *
        ‖iteratedFDeriv ℝ n (fun y ↦ torusTiltLatticeCoeff (fun θ ↦ F (y, θ)) q) x.val‖ := by
  rw [SlowProfile.jetSeminorm_eq_of_representative _
    (fun y ↦ torusTiltLatticeCoeff (fun θ ↦ F (y, θ)))
    (fun z q ↦ (layerTorusProfile_apply a hF hp₁ hp₂ z q).symm)]
  unfold profileJetSeminorm
  apply tsum_congr
  intro q
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_profile_domain a)
    ((contDiff_torusTiltLatticeCoeff hF q).of_le (by simp)).contDiffAt x.property]

/-- A common full mixed-jet envelope passes to all slow Fourier seminorms.
The constant is uniform over the parameter family and region. -/
theorem exists_layerTorusProfile_jetSeminorm_le {ι : Type} (a : ι → ℝ)
    {F : ι → LayerLift → ℂ} (hF : ∀ i, ContDiff ℝ ∞ (F i))
    (hp₁ : ∀ i x t, Function.Periodic (fun s ↦ F i (x, s, t)) T₂)
    (hp₂ : ∀ i x s, Function.Periodic (fun t ↦ F i (x, s, t)) T₂)
    (U : ι → Set ProfilePoint) (W : ι → ProfilePoint → ℝ)
    (hW : ∀ i x, x ∈ U i → 0 ≤ W i x)
    (hb : ∀ m : ℕ, ∃ M ≥ 0, ∀ i x, x ∈ U i → ∀ θ ∈ I₂ ×ˢ I₂,
      ‖iteratedFDeriv ℝ m (F i) (x, θ)‖ ≤ M * W i x)
    (n j : ℕ) :
    ∃ C ≥ 0, ∀ i (x : profileDomain (a i)), x.val ∈ U i →
      (layerTorusProfile (a i) (hF i) (hp₁ i) (hp₂ i)).jetSeminorm n j x ≤ C * W i x.val := by
  have hm (n r s : ℕ) := hb (n + r + s)
  choose M hM hbound using hm
  obtain ⟨C, hC, hsum⟩ := exists_weighted_torusTiltLatticeCoeff_sum_le hF hp₁ hp₂ U W hW
    (fun n r s ↦ ⟨M n r s, hM n r s, fun i x hx θ hθ v ↦
      (norm_torusTiltAngularJet_iteratedFDeriv_le (hF i) x θ n r s v).trans
        (mul_le_mul_of_nonneg_right (hbound n r s i x hx θ hθ)
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))⟩) n j
  refine ⟨C, hC, fun i x hx ↦ ?_⟩
  rw [layerTorusProfile_jetSeminorm_eq]
  exact (hsum i x.val hx).2

/-- An order-dependent polynomial bound on the logarithmic interval passes to
the Fourier seminorms. At fixed weight only finitely many full jet orders
enter the integration by parts. -/
theorem exists_layerTorusProfile_log_jetSeminorm_le {ι : Type} (a : ι → ℝ)
    {F : ι → LayerLift → ℂ} (hF : ∀ i, ContDiff ℝ ∞ (F i))
    (hp₁ : ∀ i x t, Function.Periodic (fun s ↦ F i (x, s, t)) T₂)
    (hp₂ : ∀ i x s, Function.Periodic (fun t ↦ F i (x, s, t)) T₂)
    (W : ι → ProfilePoint → ℝ) (hW : ∀ i x, 0 ≤ W i x)
    (hb : ∀ m : ℕ, ∃ M ≥ 0, ∃ b : ℕ, ∀ k ≤ m, ∀ i (x : profileDomain (a i)),
      x.val.1 ≤ 0 → ∀ θ ∈ I₂ ×ˢ I₂,
      ‖iteratedFDeriv ℝ k (F i) (x.val, θ)‖ ≤ M * (1 + |x.val.1|) ^ b * W i x.val)
    (n j : ℕ) :
    ∃ C ≥ 0, ∃ b : ℕ, ∀ i (x : profileDomain (a i)), x.val.1 ≤ 0 →
      (layerTorusProfile (a i) (hF i) (hp₁ i) (hp₂ i)).jetSeminorm n j x ≤
        C * (1 + |x.val.1|) ^ b * W i x.val := by
  let d := j + 8
  obtain ⟨M, hM, b, hbound⟩ := hb (n + d + d)
  let S := ∑' q : WaveLattice, (latticeWeight q)⁻¹ ^ 8
  have hS : 0 ≤ S := tsum_nonneg fun q ↦
    pow_nonneg (inv_nonneg.mpr (zero_le_one.trans (one_le_lattice_weight q))) 8
  refine ⟨2 ^ d * (2 ^ d * (2 ^ d * M)) * S, by positivity, b, fun i x hx ↦ ?_⟩
  let H := M * (1 + |x.val.1|) ^ b * W i x.val
  have hH : 0 ≤ H := mul_nonneg (mul_nonneg hM (by positivity)) (hW i x.val)
  have hq := weighted_iteratedFDeriv_torusTiltLatticeCoeff_le (hF i) (hp₁ i) (hp₂ i)
    n d x.val hH (fun r hr s hs θ hθ v ↦ ?_)
  · let f := layerTorusProfile (a i) (hF i) (hp₁ i) (hp₂ i)
    have hsum := f.summable_jetSeminorm n j x
    have hdom (q : WaveLattice) :
        latticeWeight q ^ j *
          ‖iteratedFDerivWithin ℝ n (fun y ↦ f.representative y q) (profileDomain (a i)) x.val‖ ≤
          (2 ^ d * (2 ^ d * (2 ^ d * H))) * (latticeWeight q)⁻¹ ^ 8 := by
      rw [f.iteratedFDerivWithin_representative_eq
        (fun y ↦ torusTiltLatticeCoeff (fun θ ↦ F i (y, θ)))
        (fun z p ↦ (layerTorusProfile_apply _ (hF i) (hp₁ i) (hp₂ i) z p).symm),
        iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_profile_domain _)
          ((contDiff_torusTiltLatticeCoeff (hF i) q).of_le (by simp)).contDiffAt x.property]
      have he : latticeWeight q ^ j =
          latticeWeight q ^ d * (latticeWeight q)⁻¹ ^ 8 := by
        dsimp [d]
        rw [pow_add, inv_pow, mul_assoc, mul_inv_cancel₀, mul_one]
        exact pow_ne_zero _ (zero_lt_one.trans_le (one_le_lattice_weight q)).ne'
      rw [he, mul_right_comm]
      exact mul_le_mul_of_nonneg_right (hq q) (by positivity)
    have hs := summable_inv_lattice_weight_pow_eight.mul_left
      (2 ^ d * (2 ^ d * (2 ^ d * H)))
    change (∑' q, _) ≤ _
    refine (hsum.tsum_le_tsum hdom hs).trans_eq ?_
    rw [tsum_mul_left]
    change _ * S = _
    dsimp only [H]
    ring
  · have hr' : r ≤ d := by rcases hr with rfl | rfl <;> omega
    have hs' : s ≤ d := by rcases hs with rfl | rfl <;> omega
    exact (norm_torusTiltAngularJet_iteratedFDeriv_le (hF i) x.val θ n r s v).trans
      (mul_le_mul_of_nonneg_right (hbound (n + r + s) (by omega) i x hx θ hθ)
        (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))

/-- Uniform full mixed jets on the compact radial interval yield the compact
profile bounds used in the finite normalized recursion. -/
theorem layerCompactBound_layerTorusProfile {ι : Type} (a : ι → ℝ) (R : ℝ)
    {F : ι → LayerLift → ℂ} (hF : ∀ i, ContDiff ℝ ∞ (F i))
    (hp₁ : ∀ i x t, Function.Periodic (fun s ↦ F i (x, s, t)) T₂)
    (hp₂ : ∀ i x s, Function.Periodic (fun t ↦ F i (x, s, t)) T₂)
    (hb : ∀ m : ℕ, ∃ M ≥ 0, ∀ i (x : profileDomain (a i)), x.val.1 ∈ Icc 0 R →
      ∀ θ ∈ I₂ ×ˢ I₂, ‖iteratedFDeriv ℝ m (F i) (x.val, θ)‖ ≤ M) :
    SlowProfile.LayerCompactBound a R
      (fun i ↦ layerTorusProfile (a i) (hF i) (hp₁ i) (hp₂ i)) := by
  intro n j
  let U (i : ι) := {x : ProfilePoint | x ∈ profileDomain (a i) ∧ x.1 ∈ Icc 0 R}
  have h (m : ℕ) : ∃ M ≥ 0, ∀ i x, x ∈ U i → ∀ θ ∈ I₂ ×ˢ I₂,
      ‖iteratedFDeriv ℝ m (F i) (x, θ)‖ ≤ M * 1 := by
    obtain ⟨M, hM, hbound⟩ := hb m
    exact ⟨M, hM, fun i x hx θ hθ ↦ (hbound i ⟨x, hx.1⟩ hx.2 θ hθ).trans_eq (mul_one M).symm⟩
  obtain ⟨C, hC, hbound⟩ := exists_layerTorusProfile_jetSeminorm_le a hF hp₁ hp₂ U
    (fun _ _ ↦ 1) (fun _ _ _ ↦ zero_le_one) h n j
  exact ⟨C, hC, fun i x hx ↦ (hbound i x ⟨x.property, hx⟩).trans_eq (mul_one C)⟩

/-- The polynomial torus estimate gives the inward bound used by the
normalized recursion, on each profile's logarithmic interval. -/
theorem layerUniformBound_layerTorusProfile {ι : Type} (a : ι → ℝ)
    {F : ι → LayerLift → ℂ} (hF : ∀ i, ContDiff ℝ ∞ (F i))
    (hp₁ : ∀ i x t, Function.Periodic (fun s ↦ F i (x, s, t)) T₂)
    (hp₂ : ∀ i x s, Function.Periodic (fun t ↦ F i (x, s, t)) T₂)
    (hb : ∀ m : ℕ, ∃ M ≥ 0, ∃ b : ℕ, ∀ k ≤ m, ∀ i (x : profileDomain (a i)),
      x.val.1 ≤ 0 → ∀ θ ∈ I₂ ×ˢ I₂,
      ‖iteratedFDeriv ℝ k (F i) (x.val, θ)‖ ≤ M * (1 + |x.val.1|) ^ b) :
    SlowProfile.LayerUniformBound a (fun _ _ ↦ 1)
      (fun i ↦ layerTorusProfile (a i) (hF i) (hp₁ i) (hp₂ i)) := by
  intro n j
  apply exists_layerTorusProfile_log_jetSeminorm_le a hF hp₁ hp₂ _ (fun _ _ ↦ zero_le_one)
  simpa only [mul_one] using hb

/-- A polynomial mixed-jet bound on both radial intervals constructs the
Fourier profile with the inward and compact seminorm bounds. -/
theorem exists_layer_torus_profile_on_intervals {ι : Type} (a : ι → ℝ) {R : ℝ} (hR : 0 ≤ R)
    {f : ι → LayerLift → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hp₁ : ∀ i x t, Function.Periodic (fun s ↦ f i (x, s, t)) T₂)
    (hp₂ : ∀ i x s, Function.Periodic (fun t ↦ f i (x, s, t)) T₂)
    (hj : ∀ m, LayerJetGrowth m
      (fun i ↦ {p : LayerLift | p.1 ∈ profileDomain (a i) ∧ p.1.1 ≤ R})
      (fun _ p ↦ 1 + |p.1.1|) f) :
    ∃ u : ∀ i, SlowProfile (a i),
      (∀ i (x : profileDomain (a i)) q,
        u i x q = torusTiltLatticeCoeff (fun θ ↦ (f i (x.val, θ) : ℂ)) q) ∧
      SlowProfile.LayerUniformBound a (fun _ _ ↦ 1) u ∧
      SlowProfile.LayerCompactBound a R u := by
  let F (i : ι) (p : LayerLift) : ℂ := f i p
  have hF (i : ι) : ContDiff ℝ ∞ (F i) := Complex.ofRealCLM.contDiff.comp (hf i)
  have hpF₁ (i x t) : Function.Periodic (fun s ↦ F i (x, s, t)) T₂ :=
    fun s ↦ congrArg Complex.ofReal (hp₁ i x t s)
  have hpF₂ (i x s) : Function.Periodic (fun t ↦ F i (x, s, t)) T₂ :=
    fun t ↦ congrArg Complex.ofReal (hp₂ i x s t)
  have hnorm : ‖Complex.ofRealCLM‖ ≤ 1 :=
    Complex.ofRealCLM.opNorm_le_bound zero_le_one
      (fun x ↦ by rw [Complex.ofRealCLM_apply, Complex.norm_real, one_mul])
  have hjet (m : ℕ) := hj m
  have hbound (m : ℕ) : ∃ C ≥ 0, ∃ b : ℕ, ∀ k ≤ m,
      ∀ i (x : profileDomain (a i)), x.val.1 ≤ R → ∀ θ ∈ I₂ ×ˢ I₂,
        ‖iteratedFDeriv ℝ k (F i) (x.val, θ)‖ ≤ C * (1 + |x.val.1|) ^ b := by
    obtain ⟨C, hC, b, h⟩ := hjet m
    refine ⟨C, hC, b, fun k hk i x hx θ _ ↦ ?_⟩
    exact (Complex.ofRealCLM.norm_iteratedFDeriv_comp_left (hf i).contDiffAt (by simp)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hnorm).trans (h i (x.val, θ) ⟨x.property, hx⟩ k hk))
  refine ⟨fun i ↦ layerTorusProfile (a i) (hF i) (hpF₁ i) (hpF₂ i),
    fun i x q ↦ layerTorusProfile_apply (a i) (hF i) (hpF₁ i) (hpF₂ i) x q, ?_, ?_⟩
  · apply layerUniformBound_layerTorusProfile
    intro m
    obtain ⟨C, hC, b, h⟩ := hbound m
    exact ⟨C, hC, b, fun k hk i x hx ↦ h k hk i x (hx.trans hR)⟩
  · apply layerCompactBound_layerTorusProfile
    intro m
    obtain ⟨C, hC, b, h⟩ := hbound m
    refine ⟨C * (1 + R) ^ b, by positivity, fun i x hx θ hθ ↦ ?_⟩
    refine (h m le_rfl i x hx.2 θ hθ).trans (mul_le_mul_of_nonneg_left ?_ hC)
    exact pow_le_pow_left₀ (by positivity) (by simpa only [abs_of_nonneg hx.1] using add_le_add_right hx.2 1) b

private theorem contDiff_layerRadialTaylor {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ε : ℝ) {V tilt Γ u₀ : E → ℝ}
    (hV : ContDiff ℝ ∞ V) (ht : ContDiff ℝ ∞ tilt) (hΓ : ContDiff ℝ ∞ Γ)
    (hu : ContDiff ℝ ∞ u₀) (hpos : ∀ p, V p ≠ 0) (hden : ∀ p, V p - ε ^ 2 * u₀ p ≠ 0)
    (k : ℕ) : ContDiff ℝ ∞ (fun p ↦ layerRadialTaylor ε (V p) (tilt p) (Γ p) (u₀ p) k) := by
  have hD := hV.sub ((contDiff_const (c := ε ^ 2)).mul hu)
  rcases k with _ | _ | k
  · have hrec : ContDiff ℝ ∞ (fun p ↦ layerVelocityReciprocal ε (V p) (u₀ p)) :=
      contDiff_const.div (hV.mul hD) (fun p ↦ mul_ne_zero (hpos p) (hden p))
    exact (((ht.add (hu.mul hrec)).sub hΓ).sub hu).div_const _
  · exact ((((contDiff_const.sub hV).div_const ε).add (contDiff_const.mul hu)).mul
      (contDiff_const.add hD)).div (hD.pow 2) (fun p ↦ pow_ne_zero _ (hden p))
  · exact contDiff_const.div (hD.pow (k + 3)) (fun p ↦ pow_ne_zero _ (hden p))

private theorem contDiff_layerZerothTaylor {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ε : ℝ) {V curvature radial speed Z u₀ : E → ℝ}
    (hV : ContDiff ℝ ∞ V) (hc : ContDiff ℝ ∞ curvature) (hr : ContDiff ℝ ∞ radial)
    (hd : ContDiff ℝ ∞ speed) (hZ : ContDiff ℝ ∞ Z) (hu : ContDiff ℝ ∞ u₀)
    (hpos : ∀ p, V p ≠ 0) (hden : ∀ p, V p - ε ^ 2 * u₀ p ≠ 0) (k : ℕ) :
    ContDiff ℝ ∞ (fun p ↦ layerZerothTaylor ε (V p) (curvature p) (radial p) (speed p)
      (Z p) (u₀ p) k) := by
  have hD := hV.sub ((contDiff_const (c := ε ^ 2)).mul hu)
  cases k with
  | zero =>
    have hrec : ContDiff ℝ ∞ (fun p ↦ layerVelocityReciprocal ε (V p) (u₀ p)) :=
      contDiff_const.div (hV.mul hD) (fun p ↦ mul_ne_zero (hpos p) (hden p))
    exact ((((hd.mul (hc.add (hr.mul hrec))).add contDiff_const).sub
      (contDiff_const.mul hZ))).div_const _
  | succ k =>
    exact ((hd.mul hr).div hV hpos).mul
      (contDiff_const.div (hD.pow (k + 2)) (fun p ↦ pow_ne_zero _ (hden p)))

/-- Construct both frozen Taylor profile families for the normalized layer
recursion. The reciprocal and all its Taylor coefficients use the trace of
`Rin` at `Bsharp`. The jet inputs concern only the original graph fields,
the leading velocity and the normalized leading defects. -/
theorem exists_layer_frozen_taylor_profiles {ι : Type} (a : ι → ℝ)
    {R : ℝ} (hR : 0 ≤ R) (ε : ι → ℝ) (hε : ∀ i, 0 < ε i) (hε₁ : ∀ i, ε i ≤ 1)
    (Rin : ι → ℝ × LayerLift → ℝ) (Bsharp : ι → LayerLift → ℝ)
    (hRin : ∀ i, ContDiff ℝ ∞ (Rin i)) (hB : ∀ i, ContDiff ℝ ∞ (Bsharp i))
    (tilt Γ curvature radial speed Z u₀ : ι → LayerLift → ℝ) :
    let V := fun i p ↦ Rin i (Bsharp i p, p)
    let U := fun i ↦ {p : LayerLift | p.1 ∈ profileDomain (a i) ∧ p.1.1 ≤ R}
    let fields := [V, tilt, Γ, curvature, radial, speed, Z, u₀]
    (∀ f ∈ fields, ∀ i, ContDiff ℝ ∞ (f i)) →
    (∀ f ∈ fields, ∀ i x t, Function.Periodic (fun s ↦ f i (x, s, t)) T₂) →
    (∀ f ∈ fields, ∀ i x s, Function.Periodic (fun t ↦ f i (x, s, t)) T₂) →
    (∀ i p, 0 < V i p) → (∀ i p, 0 < V i p - ε i ^ 2 * u₀ i p) →
    (∀ i p, p ∈ U i → V i p ∈ Icc (1 / 2) 2) →
    (∀ i p, p ∈ U i → V i p - ε i ^ 2 * u₀ i p ∈ Icc (1 / 2) 2) →
    (∀ m f, f ∈ [V, u₀, radial, speed, Z,
      (fun i p ↦ (1 - V i p) / ε i), (fun i p ↦ (tilt i p - Γ i p) / ε i),
      (fun i p ↦ (curvature i p - Z i p) / ε i),
      (fun i p ↦ (radial i p - (-1 + Z i p)) / ε i),
      (fun i p ↦ (speed i p - 1) / ε i)] →
      LayerJetGrowth m U (fun _ p ↦ 1 + |p.1.1|) f) →
    ∃ radialTaylor zerothTaylor : ∀ i, ℕ → SlowProfile (a i),
      (∀ i k (x : profileDomain (a i)) q,
        radialTaylor i k x q = torusTiltLatticeCoeff (fun θ ↦
          (layerRadialTaylor (ε i) (V i (x.val, θ)) (tilt i (x.val, θ))
            (Γ i (x.val, θ)) (u₀ i (x.val, θ)) k : ℂ)) q ∧
        zerothTaylor i k x q = torusTiltLatticeCoeff (fun θ ↦
          (layerZerothTaylor (ε i) (V i (x.val, θ)) (curvature i (x.val, θ))
            (radial i (x.val, θ)) (speed i (x.val, θ)) (Z i (x.val, θ))
            (u₀ i (x.val, θ)) k : ℂ)) q) ∧
      (∀ k, SlowProfile.LayerUniformBound a (fun _ _ ↦ 1) (fun i ↦ radialTaylor i k)) ∧
      (∀ k, SlowProfile.LayerUniformBound a (fun _ _ ↦ 1) (fun i ↦ zerothTaylor i k)) ∧
      (∀ k, SlowProfile.LayerCompactBound a R (fun i ↦ radialTaylor i k)) ∧
      (∀ k, SlowProfile.LayerCompactBound a R (fun i ↦ zerothTaylor i k)) := by
  intro V U fields hs hp₁ hp₂ hpos hden hVbox hDbox hj
  have hV (i : ι) : ContDiff ℝ ∞ (V i) := (hRin i).comp ((hB i).prodMk contDiff_id)
  have ht := hs tilt (by simp [fields])
  have hΓ := hs Γ (by simp [fields])
  have hc := hs curvature (by simp [fields])
  have hr := hs radial (by simp [fields])
  have hd := hs speed (by simp [fields])
  have hZ := hs Z (by simp [fields])
  have hu := hs u₀ (by simp [fields])
  have hg (m k : ℕ) := layer_frozen_taylor_jetGrowth
    (U := U) (W := fun _ p ↦ 1 + |p.1.1|) (m := m)
    (fun _ _ _ ↦ le_add_of_nonneg_right (abs_nonneg _)) ε hε hε₁
    V tilt Γ curvature radial speed Z u₀ hV ht hΓ hc hr hd hZ hu hpos hden hVbox hDbox
    (hj m _ (by simp)) (hj m _ (by simp)) (hj m _ (by simp)) (hj m _ (by simp))
    (hj m _ (by simp)) (hj m _ (by simp)) (hj m _ (by simp)) (hj m _ (by simp))
    (hj m _ (by simp)) (hj m _ (by simp)) k
  have hpr₁ (i x t s) := hp₁ V (by simp [fields]) i x t s
  have hpr₂ (i x s t) := hp₂ V (by simp [fields]) i x s t
  have hpt₁ (i x t s) := hp₁ tilt (by simp [fields]) i x t s
  have hpt₂ (i x s t) := hp₂ tilt (by simp [fields]) i x s t
  have hpg₁ (i x t s) := hp₁ Γ (by simp [fields]) i x t s
  have hpg₂ (i x s t) := hp₂ Γ (by simp [fields]) i x s t
  have hpu₁ (i x t s) := hp₁ u₀ (by simp [fields]) i x t s
  have hpu₂ (i x s t) := hp₂ u₀ (by simp [fields]) i x s t
  have hrad (k : ℕ) := exists_layer_torus_profile_on_intervals a hR
    (fun i ↦ contDiff_layerRadialTaylor (ε i) (hV i) (ht i) (hΓ i) (hu i)
      (fun p ↦ (hpos i p).ne') (fun p ↦ (hden i p).ne') k)
    (fun i x t s ↦ by simp only [hpr₁, hpt₁, hpg₁, hpu₁])
    (fun i x s t ↦ by simp only [hpr₂, hpt₂, hpg₂, hpu₂]) (fun m ↦ (hg m k).1)
  have hzr (k : ℕ) := exists_layer_torus_profile_on_intervals a hR
    (fun i ↦ contDiff_layerZerothTaylor (ε i) (hV i) (hc i) (hr i) (hd i) (hZ i) (hu i)
      (fun p ↦ (hpos i p).ne') (fun p ↦ (hden i p).ne') k)
    (fun i x t s ↦ by
      simp only [hpr₁, hp₁ curvature (by simp [fields]) i x t s, hp₁ radial (by simp [fields]) i x t s,
        hp₁ speed (by simp [fields]) i x t s, hp₁ Z (by simp [fields]) i x t s, hpu₁])
    (fun i x s t ↦ by
      simp only [hpr₂, hp₂ curvature (by simp [fields]) i x s t, hp₂ radial (by simp [fields]) i x s t,
        hp₂ speed (by simp [fields]) i x s t, hp₂ Z (by simp [fields]) i x s t, hpu₂])
    (fun m ↦ (hg m k).2)
  choose rad hrad_eq hrad_in hrad_c using hrad
  choose z hrz_eq hrz_in hrz_c using hzr
  exact ⟨fun i k ↦ rad k i, fun i k ↦ z k i,
    fun i k x q ↦ ⟨hrad_eq k i x q, hrz_eq k i x q⟩, hrad_in, hrz_in, hrad_c, hrz_c⟩

end Fourier

end NLW
