module

public import NLW.Scalar.BoxClassical

/-! # Smoothness of second-order semilinear systems on open spacetime domains

The induction raises the joint spacetime regularity of both spatial derivative
families. The polynomial time source has the same finite regularity as its inputs.
-/

public section

namespace NLW

open Set
open scoped ContDiff

local notation "Coordinates" => Fin 4 → ℝ

/-- A finite polynomial in two spatial derivative families, with coefficients smooth on `Ω`. -/
inductive BoxJetPolynomial (Ω : Set Coordinates) where
  /-- A site-dependent coefficient smooth on the open domain. -/
  | coeff (a : Coordinates → ℝ) (ha : ContDiffOn ℝ ∞ a Ω)
  /-- An entry of the first spatial derivative family. -/
  | u (is : List (Fin 3))
  /-- An entry of the second spatial derivative family. -/
  | v (is : List (Fin 3))
  /-- The sum of two polynomial expressions. -/
  | add (p q : BoxJetPolynomial Ω)
  /-- The product of two polynomial expressions. -/
  | mul (p q : BoxJetPolynomial Ω)

namespace BoxJetPolynomial

variable {Ω : Set Coordinates}
variable {U V : List (Fin 3) → Coordinates → ℝ}

/-- Evaluate a polynomial in the two families at a spacetime point. -/
@[expose] def eval (U V : List (Fin 3) → Coordinates → ℝ) :
    BoxJetPolynomial Ω → Coordinates → ℝ
  | .coeff a _ => a
  | .u is => U is
  | .v is => V is
  | .add p q => p.eval U V + q.eval U V
  | .mul p q => p.eval U V * q.eval U V

/-- A polynomial source preserves the joint regularity of its input families at any finite order. -/
theorem contDiffOn_eval (p : BoxJetPolynomial Ω) (n : ℕ)
    (hU : ∀ is, ContDiffOn ℝ n (U is) Ω) (hV : ∀ is, ContDiffOn ℝ n (V is) Ω) :
    ContDiffOn ℝ n (p.eval U V) Ω := by
  induction p with
  | coeff a ha => exact contDiffOn_infty.mp ha n
  | u is => exact hU is
  | v is => exact hV is
  | add p q hp hq => exact hp.add hq
  | mul p q hp hq => exact hp.mul hq

end BoxJetPolynomial

section

variable {Ω : Set Coordinates} {U V F : List (Fin 3) → Coordinates → ℝ}

private theorem weak_partials_of_spatial_and_time {f g : Coordinates → ℝ}
    {w : Fin 3 → Coordinates → ℝ}
    (ht : HasWeakPartialOn Ω 0 f g) (hs : ∀ i, HasWeakPartialOn Ω i.succ f (w i)) :
    ∀ j, HasWeakPartialOn Ω j f (Fin.cases g w j) :=
  Fin.cases ht hs

private theorem forall_fin_cases {α : Type*} {g : α} {w : Fin 3 → α}
    (P : α → Prop) (h₀ : P g) (hs : ∀ i, P (w i)) :
    ∀ j, P (Fin.cases g w j) :=
  Fin.cases h₀ hs

variable (hΩ : IsOpen Ω)
variable (hU : ∀ is, ContinuousOn (U is) Ω) (hV : ∀ is, ContinuousOn (V is) Ω)
variable (hUs : ∀ is (i : Fin 3), HasWeakPartialOn Ω i.succ (U is) (U (i :: is)))
variable (hVs : ∀ is (i : Fin 3), HasWeakPartialOn Ω i.succ (V is) (V (i :: is)))
variable (hUt : ∀ is, HasWeakPartialOn Ω 0 (U is) (V is))
variable (hVt : ∀ is, HasWeakPartialOn Ω 0 (V is) (F is))
variable (hF : ∀ is, ∃ p : BoxJetPolynomial Ω, EqOn (F is) (p.eval U V) Ω)

include hΩ hU hV hUs hVs hUt hVt hF

/-- The weak spatial and time equations raise both continuous families to each finite
order of joint spacetime regularity. -/
theorem contDiffOn_nat_of_box_semilinear (n : ℕ) :
    ∀ is, ContDiffOn ℝ n (U is) Ω ∧ ContDiffOn ℝ n (V is) Ω := by
  induction n with
  | zero => exact fun is ↦ ⟨contDiffOn_zero.mpr (hU is), contDiffOn_zero.mpr (hV is)⟩
  | succ n ih =>
    intro is
    obtain ⟨p, hp⟩ := hF is
    have hFn : ContDiffOn ℝ n (F is) Ω :=
      (p.contDiffOn_eval n (fun js ↦ (ih js).1) (fun js ↦ (ih js).2)).congr hp
    constructor
    · simpa only [Nat.cast_succ] using
        (contDiffOn_succ_of_weak_partials (n := n) hΩ (hU is)
          (weak_partials_of_spatial_and_time (hUt is) (hUs is))
          (forall_fin_cases (fun f ↦ ContDiffOn ℝ n f Ω)
            (ih is).2 (fun i ↦ (ih (i :: is)).1)))
    · simpa only [Nat.cast_succ] using
        (contDiffOn_succ_of_weak_partials (n := n) hΩ (hV is)
          (weak_partials_of_spatial_and_time (hVt is) (hVs is))
          (forall_fin_cases (fun f ↦ ContDiffOn ℝ n f Ω)
            hFn (fun i ↦ (ih (i :: is)).2)))

/-- Continuous spatial derivative families satisfying a second-order weak semilinear
system are smooth on the open domain and obey the classical first and second time equations. -/
theorem contDiffOn_infty_and_time_partials_of_box_semilinear (is : List (Fin 3)) :
    ContDiffOn ℝ ∞ (U is) Ω ∧ ContDiffOn ℝ ∞ (V is) Ω ∧
      EqOn (boxPartial 0 (U is)) (V is) Ω ∧
      EqOn (boxPartial 0 (boxPartial 0 (U is))) (F is) Ω := by
  have hn (n : ℕ) := contDiffOn_nat_of_box_semilinear hΩ hU hV hUs hVs hUt hVt hF n
  obtain ⟨p, hp⟩ := hF is
  have hFc : ContinuousOn (F is) Ω :=
    ((p.contDiffOn_eval 0 (fun js ↦ (hn 0 js).1) (fun js ↦ (hn 0 js).2)).congr hp).continuousOn
  have htU : EqOn (boxPartial 0 (U is)) (V is) Ω :=
    boxPartial_eq_of_continuous_weak_partials hΩ (hU is)
      (forall_fin_cases (fun f ↦ ContinuousOn f Ω) (hV is) (fun i ↦ hU (i :: is)))
      (weak_partials_of_spatial_and_time (hUt is) (hUs is)) 0
  have htV : EqOn (boxPartial 0 (V is)) (F is) Ω :=
    boxPartial_eq_of_continuous_weak_partials hΩ (hV is)
      (forall_fin_cases (fun f ↦ ContinuousOn f Ω) hFc (fun i ↦ hV (i :: is)))
      (weak_partials_of_spatial_and_time (hVt is) (hVs is)) 0
  refine ⟨contDiffOn_infty.mpr (fun n ↦ (hn n is).1),
    contDiffOn_infty.mpr (fun n ↦ (hn n is).2), htU, ?_⟩
  intro x hx
  have he := htU.eventuallyEq_of_mem (hΩ.mem_nhds hx)
  exact (congrArg (fun d : Coordinates →L[ℝ] ℝ ↦ d (Pi.single 0 1))
    (he.fderiv_eq (𝕜 := ℝ))).trans (htV hx)

end

end NLW
