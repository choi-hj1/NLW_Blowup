module

public import NLW.Acoustic.SeedTrialOpTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The outer representation of a second-order operator of the ball

Section 5.1. An operator of order two on the ball with coefficients in the frame of the ball is
written near the interface in `∂_x`, `∂_Ω` and the scaled rotations. The coefficients are cut off to
`0.8 K < κ < 1.7 K`. On `0.9 K ≤ κ ≤ 1.6 K` and the unit sphere the new operator applied to the
outer representation of a field is the outer representation of the source.
-/

public section

open Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Frame" => Option (Option (Fin 3))

section Compose

variable {A ι : Type*} [Fintype ι] [CommRing A] [Algebra ℝ A] (W : ι → Derivation ℝ A A)

/-- An operator of order two in given fields. -/
@[expose] def seedTrialOpApply (c₂ : ι → ι → A) (c₁ : ι → A) (c₀ F : A) : A :=
  ∑ n, ∑ p, c₂ n p * W n (W p F) + ∑ p, c₁ p * W p F + c₀ * F

private theorem expand_field (a b : ι → A) (d F : A) (n : ι) :
    a n * W n (∑ p, b p * W p F + d * F) =
      ∑ p, a n * b p * W n (W p F) + ∑ p, a n * W n (b p) * W p F +
        a n * d * W n F + a n * W n d * F := by
  have h (p : ι) : W n (b p * W p F) = b p * W n (W p F) + W p F * W n (b p) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  rw [map_add, map_sum, sum_congr rfl fun p _ => h p, sum_add_distrib, Derivation.leibniz,
    smul_eq_mul, smul_eq_mul, mul_add, mul_add, mul_sum, mul_sum]
  have h₁ : ∑ p, a n * (b p * W n (W p F)) = ∑ p, a n * b p * W n (W p F) :=
    sum_congr rfl fun p _ => (mul_assoc _ _ _).symm
  have h₂ : ∑ p, a n * (W p F * W n (b p)) = ∑ p, a n * W n (b p) * W p F :=
    sum_congr rfl fun p _ => by ring
  rw [h₁, h₂]
  ring

/-- The composition of two operators of order one. -/
theorem seedTrialOp_compose (a b : ι → A) (c d F : A) :
    ∑ n, a n * W n (∑ p, b p * W p F + d * F) + c * (∑ p, b p * W p F + d * F) =
      seedTrialOpApply W (fun n p => a n * b p)
        (fun p => ∑ n, a n * W n (b p) + a p * d + c * b p) (∑ n, a n * W n d + c * d) F := by
  rw [sum_congr rfl fun n _ => expand_field W a b d F n, sum_add_distrib, sum_add_distrib,
    sum_add_distrib, sum_comm (f := fun n p => a n * W n (b p) * W p F), seedTrialOpApply]
  simp only [add_mul, sum_add_distrib, sum_mul, mul_add, mul_sum]
  have h : ∑ p, c * (b p * W p F) = ∑ p, c * b p * W p F :=
    sum_congr rfl fun p _ => (mul_assoc _ _ _).symm
  rw [h]
  ring

variable (c₂ d₂ : ι → ι → A) (c₁ d₁ : ι → A) (c₀ d₀ F : A)

theorem seedTrialOpApply_mul (a : A) : seedTrialOpApply W (fun n p => a * c₂ n p)
    (fun p => a * c₁ p) (a * c₀) F = a * seedTrialOpApply W c₂ c₁ c₀ F := by
  simp only [seedTrialOpApply, mul_add, mul_sum, mul_assoc]

theorem seedTrialOpApply_add : seedTrialOpApply W (fun n p => c₂ n p + d₂ n p)
    (fun p => c₁ p + d₁ p) (c₀ + d₀) F =
      seedTrialOpApply W c₂ c₁ c₀ F + seedTrialOpApply W d₂ d₁ d₀ F := by
  simp only [seedTrialOpApply, add_mul, sum_add_distrib]
  ring

theorem seedTrialOpApply_sum {κ : Type*} (s : Finset κ) (c₂ : κ → ι → ι → A) (c₁ : κ → ι → A)
    (c₀ : κ → A) (F : A) : seedTrialOpApply W (fun n p => ∑ k ∈ s, c₂ k n p)
      (fun p => ∑ k ∈ s, c₁ k p) (∑ k ∈ s, c₀ k) F =
        ∑ k ∈ s, seedTrialOpApply W (c₂ k) (c₁ k) (c₀ k) F := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [seedTrialOpApply]
  | insert k s hk ih =>
    simp only [sum_insert hk]
    rw [seedTrialOpApply_add, ih]

/-- An operator of order one as an operator of order two. -/
theorem seedTrialOpApply_first (c₁ : ι → A) (c₀ F : A) :
    seedTrialOpApply W 0 c₁ c₀ F = ∑ p, c₁ p * W p F + c₀ * F := by
  simp [seedTrialOpApply]

end Compose

variable (q : JoinedParams)

theorem contDiff_seedTrialOpOuterPoint : ContDiff ℝ ∞ q.outerPoint :=
  ((contDiff_fst.comp contDiff_snd).add
    ((q.contDiff_phase.comp contDiff_fst).smul contDiff_const)).prodMk
      ((q.contDiff_radius.comp contDiff_fst).smul (contDiff_snd.comp contDiff_snd))

/-- A function on the ball at the point which corresponds to a point of the outer interval. -/
@[expose] noncomputable def seedTrialOpPull (b : Ball) : Smooth :=
  ⟨fun z => (b : Cell → ℝ) (q.outerPoint z), mem_joinedSmoothAlgebra
    ((joinedSmoothAlgebra_contDiff b).comp (contDiff_seedTrialOpOuterPoint q))⟩

theorem contDiff_seedTrialOpScale : ContDiff ℝ ∞ fun x => q.ε ^ 2 / (4 * q.kappa x) :=
  contDiff_const.div (contDiff_const.mul q.contDiff_kappa) fun x =>
    (mul_pos four_pos (q.kappa_pos x)).ne'

/-- The factor `ε² / (4 κ)` between the sources and the fields. -/
@[expose] noncomputable def seedTrialOpScale : Smooth :=
  joinedSmoothRadialFunction _ (contDiff_seedTrialOpScale q)

/-- The cutoff to the interval on which the change of representation is exact. -/
@[expose] noncomputable def seedTrialOpTransferCut : Smooth :=
  joinedSmoothRadialFunction (fun x => joinedLinearBand (4 / 5) (17 / 10) ((1 + q.ε * x) / q.K))
    ((contDiff_joinedLinearBand _ _).comp
      ((contDiff_const.add (contDiff_const.mul contDiff_id)).div_const _))

/-- The coefficients of first order of the composition of two fields of the ball. -/
@[expose] noncomputable def seedTrialOpTransfer₂₁ (k l : Option (Fin 3)) (p : Frame) : Smooth :=
  ∑ n, seedTrialOpTransfer₁ q k n * q.outerField n (seedTrialOpTransfer₁ q l p) +
    seedTrialOpTransfer₁ q k p * seedTrialOpTransfer₀ q l +
      seedTrialOpTransfer₀ q k * seedTrialOpTransfer₁ q l p

/-- The coefficient of order zero of the composition of two fields of the ball. -/
@[expose] noncomputable def seedTrialOpTransfer₂₀ (k l : Option (Fin 3)) : Smooth :=
  ∑ n, seedTrialOpTransfer₁ q k n * q.outerField n (seedTrialOpTransfer₀ q l) +
    seedTrialOpTransfer₀ q k * seedTrialOpTransfer₀ q l

variable (b₂ : Option (Fin 3) → Option (Fin 3) → Ball) (b₁ : Option (Fin 3) → Ball) (b₀ : Ball)

/-- The coefficients of second order of the transferred operator. -/
@[expose] noncomputable def seedTrialOpTransferC₂ (n p : Frame) : Smooth :=
  seedTrialOpTransferCut q * (seedTrialOpScale q * ∑ k, ∑ l, seedTrialOpPull q (b₂ k l) *
    (seedTrialOpTransfer₁ q k n * seedTrialOpTransfer₁ q l p))

/-- The coefficients of first order of the transferred operator. -/
@[expose] noncomputable def seedTrialOpTransferC₁ (p : Frame) : Smooth :=
  seedTrialOpTransferCut q * (seedTrialOpScale q *
    (∑ k, ∑ l, seedTrialOpPull q (b₂ k l) * seedTrialOpTransfer₂₁ q k l p +
      ∑ k, seedTrialOpPull q (b₁ k) * seedTrialOpTransfer₁ q k p))

/-- The coefficient of order zero of the transferred operator. -/
@[expose] noncomputable def seedTrialOpTransferC₀ : Smooth :=
  seedTrialOpTransferCut q * (seedTrialOpScale q *
    (∑ k, ∑ l, seedTrialOpPull q (b₂ k l) * seedTrialOpTransfer₂₀ q k l +
      ∑ k, seedTrialOpPull q (b₁ k) * seedTrialOpTransfer₀ q k + seedTrialOpPull q b₀))

/-- The coefficients of second order are symmetric. -/
theorem seedTrialOpTransferC₂_comm (h : ∀ k l, b₂ k l = b₂ l k) (n p : Frame) :
    seedTrialOpTransferC₂ q b₂ n p = seedTrialOpTransferC₂ q b₂ p n := by
  rw [seedTrialOpTransferC₂, seedTrialOpTransferC₂, sum_comm]
  refine congrArg _ (congrArg _ (sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_))
  rw [h l k, mul_comm (seedTrialOpTransfer₁ q l n)]

/-- The composition of two fields of the ball in the outer representation. -/
theorem seedTrialOpTransferField_comp (k l : Option (Fin 3)) (F : Smooth) :
    seedTrialOpTransferField q k (seedTrialOpTransferField q l F) =
      seedTrialOpApply q.outerField (fun n p => seedTrialOpTransfer₁ q k n * seedTrialOpTransfer₁ q l p)
        (seedTrialOpTransfer₂₁ q k l) (seedTrialOpTransfer₂₀ q k l) F :=
  seedTrialOp_compose q.outerField _ _ _ _ F

variable {q}

/-- On the unit sphere two derivatives along the frame of the ball are an operator of order two in
the outer representation. -/
theorem transition_ballField_ballField (k l : Option (Fin 3)) (f : Ball) {z : Outer}
    (hz : z.1 ∈ q.clampInterval) (hy : ‖z.2.2‖ = 1) :
    (q.transition (q.ballField k (q.ballField l f)) : Outer → ℝ) z =
      (seedTrialOpTransferField q k (seedTrialOpTransferField q l (q.transition f)) : Outer → ℝ) z := by
  rw [transition_ballField q k _ hz hy, seedTrialOpTransferField_apply,
    seedTrialOpTransferField_apply]
  have h (z : Outer) (hz : z.1 ∈ q.clampInterval) (hy : ‖z.2.2‖ = 1) :=
    transition_ballField q l f hz hy
  rw [h z hz hy]
  refine congrArg (· + _) (sum_congr rfl fun n _ => congrArg _ ?_)
  exact seedTrialOp_outerField_eq_of_sphere q q.isOpen_clampInterval hz hy h n

/-- The transferred operator through the fields of the ball. -/
private theorem transfer_eq (F : Smooth) :
    seedTrialOpApply q.outerField (seedTrialOpTransferC₂ q b₂) (seedTrialOpTransferC₁ q b₂ b₁)
        (seedTrialOpTransferC₀ q b₂ b₁ b₀) F =
      seedTrialOpTransferCut q * (seedTrialOpScale q *
        (∑ k, ∑ l, seedTrialOpPull q (b₂ k l) *
            seedTrialOpTransferField q k (seedTrialOpTransferField q l F) +
          ∑ k, seedTrialOpPull q (b₁ k) * seedTrialOpTransferField q k F +
            seedTrialOpPull q b₀ * F)) := by
  have h₁ : ∑ k, ∑ l, seedTrialOpPull q (b₂ k l) *
      seedTrialOpTransferField q k (seedTrialOpTransferField q l F) =
        seedTrialOpApply q.outerField (fun n p => ∑ k, ∑ l, seedTrialOpPull q (b₂ k l) *
          (seedTrialOpTransfer₁ q k n * seedTrialOpTransfer₁ q l p))
          (fun p => ∑ k, ∑ l, seedTrialOpPull q (b₂ k l) * seedTrialOpTransfer₂₁ q k l p)
          (∑ k, ∑ l, seedTrialOpPull q (b₂ k l) * seedTrialOpTransfer₂₀ q k l) F := by
    rw [seedTrialOpApply_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [seedTrialOpApply_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [seedTrialOpApply_mul, seedTrialOpTransferField_comp]
  have h₂ : ∑ k, seedTrialOpPull q (b₁ k) * seedTrialOpTransferField q k F =
      seedTrialOpApply q.outerField (fun _ _ => 0)
        (fun p => ∑ k, seedTrialOpPull q (b₁ k) * seedTrialOpTransfer₁ q k p)
          (∑ k, seedTrialOpPull q (b₁ k) * seedTrialOpTransfer₀ q k) F := by
    have h := seedTrialOpApply_sum q.outerField univ
      (fun (_ : Option (Fin 3)) (_ _ : Frame) => (0 : Smooth))
      (fun k p => seedTrialOpPull q (b₁ k) * seedTrialOpTransfer₁ q k p)
      (fun k => seedTrialOpPull q (b₁ k) * seedTrialOpTransfer₀ q k) F
    simp only [sum_const_zero] at h
    rw [h]
    refine sum_congr rfl fun k _ => ?_
    have h' := seedTrialOpApply_mul q.outerField (fun _ _ => 0) (seedTrialOpTransfer₁ q k)
      (seedTrialOpTransfer₀ q k) F (seedTrialOpPull q (b₁ k))
    simp only [mul_zero] at h'
    rw [h']
    refine congrArg _ ?_
    exact (seedTrialOpApply_first q.outerField _ _ F).symm
  have h₃ : seedTrialOpPull q b₀ * F = seedTrialOpApply q.outerField (fun _ _ => 0) (fun _ => 0)
      (seedTrialOpPull q b₀) F := by
    simp only [seedTrialOpApply, zero_mul, sum_const_zero, zero_add]
  rw [h₁, h₂, h₃, ← seedTrialOpApply_add, ← seedTrialOpApply_add, ← seedTrialOpApply_mul,
    ← seedTrialOpApply_mul]
  simp only [add_zero]
  rfl

/-- Section 5.1: the transferred operator applied to the outer representation of a field is the
cutoff times the outer representation of the source, on the unit sphere and where the change of
representation is exact. -/
theorem seedTrialOpTransfer_apply (f : Ball) {z : Outer} (hz : z.1 ∈ q.clampInterval)
    (hy : ‖z.2.2‖ = 1) :
    ((seedTrialOpApply q.outerField (seedTrialOpTransferC₂ q b₂) (seedTrialOpTransferC₁ q b₂ b₁)
        (seedTrialOpTransferC₀ q b₂ b₁ b₀) (q.transition f) : Smooth) : Outer → ℝ) z =
      (seedTrialOpTransferCut q : Outer → ℝ) z *
        (q.sourceTransition (seedTrialOpApply q.ballField b₂ b₁ b₀ f) : Outer → ℝ) z := by
  rw [transfer_eq]
  have hs (b g : Ball) : (q.sourceTransition (b * g) : Outer → ℝ) z =
      (seedTrialOpScale q : Outer → ℝ) z * ((seedTrialOpPull q b : Outer → ℝ) z *
        (q.transition g : Outer → ℝ) z) := by
    change q.amplitude z.1 * (q.ε ^ 2 / (4 * q.kappa z.1)) * ((b : Cell → ℝ) (q.outerPoint z) *
      (g : Cell → ℝ) (q.outerPoint z)) = q.ε ^ 2 / (4 * q.kappa z.1) *
        ((b : Cell → ℝ) (q.outerPoint z) * (q.amplitude z.1 * (g : Cell → ℝ) (q.outerPoint z)))
    ring
  have hsum {ι : Type} (s : Finset ι) (u : ι → Smooth) :
      ((∑ i ∈ s, u i : Smooth) : Outer → ℝ) z = ∑ i ∈ s, (u i : Outer → ℝ) z := by
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  have h₁ : (q.sourceTransition (seedTrialOpApply q.ballField b₂ b₁ b₀ f) : Outer → ℝ) z =
      (seedTrialOpScale q : Outer → ℝ) z *
        (∑ k, ∑ l, (seedTrialOpPull q (b₂ k l) : Outer → ℝ) z *
            (q.transition (q.ballField k (q.ballField l f)) : Outer → ℝ) z +
          ∑ k, (seedTrialOpPull q (b₁ k) : Outer → ℝ) z *
            (q.transition (q.ballField k f) : Outer → ℝ) z +
          (seedTrialOpPull q b₀ : Outer → ℝ) z * (q.transition f : Outer → ℝ) z) := by
    rw [seedTrialOpApply, map_add, map_add, map_sum, map_sum]
    simp only [map_sum]
    change ((∑ k, ∑ l, q.sourceTransition (b₂ k l * q.ballField k (q.ballField l f)) : Smooth) :
        Outer → ℝ) z + ((∑ k, q.sourceTransition (b₁ k * q.ballField k f) : Smooth) :
          Outer → ℝ) z + _ = _
    simp only [hsum, hs, mul_add, mul_sum]
  rw [h₁]
  change (seedTrialOpTransferCut q : Outer → ℝ) z * ((seedTrialOpScale q : Outer → ℝ) z *
    (((∑ k, ∑ l, seedTrialOpPull q (b₂ k l) * seedTrialOpTransferField q k
        (seedTrialOpTransferField q l (q.transition f)) : Smooth) : Outer → ℝ) z +
      ((∑ k, seedTrialOpPull q (b₁ k) * seedTrialOpTransferField q k (q.transition f) : Smooth) :
        Outer → ℝ) z + (seedTrialOpPull q b₀ : Outer → ℝ) z *
          (q.transition f : Outer → ℝ) z)) = _
  simp only [hsum]
  refine congrArg _ (congrArg _ (congrArg₂ _ (congrArg₂ _ ?_ ?_) rfl))
  · refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    exact congrArg ((seedTrialOpPull q (b₂ k l) : Outer → ℝ) z * ·)
      (transition_ballField_ballField k l f hz hy).symm
  · refine sum_congr rfl fun k _ => ?_
    exact congrArg ((seedTrialOpPull q (b₁ k) : Outer → ℝ) z * ·)
      (transition_ballField q k f hz hy).symm

end NLW
