module

public import NLW.Acoustic.SeedTrialOpFarHat
import NLW.Radial.JoinedLinearDefsPeriodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The conditions on the small operator of the outer prescription

Proof of Lemma 6.2 on the outer interval. This file proves ingredients of the conditions
`JoinedSmallOperator.Small` for the small operator of a trial field on the outer interval: bounds
under the change of fields, the size `α` of the remainder of the leading part, periodicity,
symmetry, and vanishing where the cutoff vanishes. The conditions are concluded in
`exists_seedTrialOpFarE_small` (`SeedTrialOpFarOperator`).
-/

public section

open Filter Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Frame" => Option (Option (Fin 3))

section FrameBounds

variable {X : Type*} {P : JoinedParams → X → Outer → Prop} {N : ℕ}
  (hP : ∀ q x z, P q x z → SeedTrialOpSpot q z)
  (hF : ∀ q x z, P q x z → SeedTrialOpFarIn (N + 1) q z.1)

include hP

omit hP in
private theorem mild_ite {s : JoinedParams → X → Outer → ℝ} (hs : ∀ q x z, P q x z → 0 ≤ s q x z)
    {p : Prop} [Decidable p] {F : JoinedParams → X → Smooth} (h : SeedTrialOpMild P N s F) :
    SeedTrialOpMild P N s fun q x => if p then F q x else 0 := by
  by_cases hp : p
  · exact h.congr fun q x => ite_eq_left hp
  · exact (SeedTrialOpMild.zero hs).congr fun q x => ite_eq_right hp

private theorem of_alpha {F : JoinedParams → X → Smooth}
    (h : SeedTrialOpMild P N (fun q _ _ => q.α) F) : SeedTrialOpMild P N (fun _ _ _ => 1) F :=
  h.mono hP (a := 0) fun q x z _ => by
    rw [pow_zero, one_mul]
    linarith only [q.alpha_lt]

include hF

private theorem mild_tilt (n : Frame) :
    SeedTrialOpMild P N (fun q _ _ => q.α) fun q _ => seedTrialOpTilt q n :=
  mild_ite (fun q _ _ _ => q.alpha_pos.le) (.neg hP (seedTrialOpMild_turn hP hF))

private theorem mild_rate (k : Frame) :
    SeedTrialOpMild P N (fun q _ _ => q.α) fun q _ => seedTrialOpHatRate q k :=
  mild_ite (fun q _ _ _ => q.alpha_pos.le) (.neg hP (seedTrialOpMild_growth hP hF))

private theorem mild_frame (k n : Frame) :
    SeedTrialOpMild P N (fun _ _ _ => 1) fun q _ => seedTrialOpHatFrame q k n :=
  .add hP (fun _ _ _ _ => zero_le_one) (mild_ite (fun _ _ _ _ => zero_le_one) .one)
    (mild_ite (fun _ _ _ _ => zero_le_one) (of_alpha hP (mild_tilt hP hF n)))

end FrameBounds

section Bounds

variable {X : Type*} {P : JoinedParams → X → Outer → Prop} {N : ℕ}
  (hP : ∀ q x z, P q x z → SeedTrialOpSpot q z)
  (hF : ∀ q x z, P q x z → SeedTrialOpFarIn (N + 1 + 1) q z.1)

include hP hF

/-- A derivative of the frame is of size `α`. -/
private theorem mild_deriv_frame (n l p : Frame) : SeedTrialOpMild P N (fun q _ _ => q.α)
    fun q _ => q.outerField n (seedTrialOpHatFrame q l p) := by
  have h₁ : SeedTrialOpMild P (N + 1) (fun q _ _ => q.α) fun q _ =>
      if l = none then seedTrialOpTilt q p else 0 :=
    mild_ite (fun q _ _ _ => q.alpha_pos.le) (mild_tilt hP hF p)
  refine (SeedTrialOpMild.outerField hP (fun q _ _ _ => q.alpha_pos.le) h₁ n).congr fun q x => ?_
  rw [seedTrialOpHatFrame, map_add]
  have h₂ : q.outerField n (if l = p then 1 else 0) = 0 := by
    split_ifs
    · exact Derivation.map_one_eq_zero _
    · exact map_zero _
  rw [h₂, zero_add]

omit hP in
private theorem hF_pred : ∀ q x z, P q x z → SeedTrialOpFarIn (N + 1) q z.1 :=
  fun q x z h => (hF q x z h).of_le (Nat.le_succ _)

private theorem mild_hat₂₁ (k l p : Frame) : SeedTrialOpMild P N (fun q _ _ => q.α)
    fun q _ => seedTrialOpHat₂₁ q k l p := by
  have hF' := hF_pred hF
  have h0 : ∀ (q : JoinedParams) (x : X) (z : Outer), P q x z → 0 ≤ q.α := fun q _ _ _ => q.alpha_pos.le
  exact .add hP h0 (.add hP h0 (.sum hP h0 univ fun n _ => .mul hP (mild_frame hP hF' k n)
    (mild_deriv_frame hP hF n l p)) (.mul hP (mild_frame hP hF' k p) (mild_rate hP hF' l)))
      (.mul' hP (mild_rate hP hF' k) (mild_frame hP hF' l p))

private theorem mild_hat₂₀ (k l : Frame) : SeedTrialOpMild P N (fun q _ _ => q.α)
    fun q _ => seedTrialOpHat₂₀ q k l := by
  have hF' := hF_pred hF
  have h0 : ∀ (q : JoinedParams) (x : X) (z : Outer), P q x z → 0 ≤ q.α := fun q _ _ _ => q.alpha_pos.le
  exact .add hP h0 (.sum hP h0 univ fun n _ => .mul hP (mild_frame hP hF' k n)
    (.outerField hP h0 (mild_rate hP hF l) n)) (.mul hP (of_alpha hP (mild_rate hP hF' k))
      (mild_rate hP hF' l))

variable {s : JoinedParams → X → Outer → ℝ} (hs : ∀ q x z, P q x z → 0 ≤ s q x z)
  {a₂ : Frame → Frame → JoinedParams → X → Smooth} {a₁ : Frame → JoinedParams → X → Smooth}

include hs

/-- The change of fields keeps the bounds of the coefficients. -/
theorem seedTrialOpMild_lift (h₂ : ∀ k l, SeedTrialOpMild P N s (a₂ k l))
    (h₁ : ∀ k, SeedTrialOpMild P N s (a₁ k)) :
    (∀ n p, SeedTrialOpMild P N s fun q x => seedTrialOpLift₂ q (fun k l => a₂ k l q x) n p) ∧
      (∀ p, SeedTrialOpMild P N s fun q x =>
        seedTrialOpLift₁ q (fun k l => a₂ k l q x) (fun k => a₁ k q x) p) ∧
      SeedTrialOpMild P N s fun q x =>
        seedTrialOpLift₀ q (fun k l => a₂ k l q x) (fun k => a₁ k q x) := by
  have hF' := hF_pred hF
  refine ⟨fun n p => ?_, fun p => ?_, ?_⟩
  · exact .sum hP hs univ fun k _ => .sum hP hs univ fun l _ => .mul' hP (h₂ k l)
      (.mul hP (mild_frame hP hF' k n) (mild_frame hP hF' l p))
  · exact .add hP hs (.sum hP hs univ fun k _ => .sum hP hs univ fun l _ => .mul' hP (h₂ k l)
      (of_alpha hP (mild_hat₂₁ hP hF k l p))) (.sum hP hs univ fun k _ => .mul' hP (h₁ k)
        (mild_frame hP hF' k p))
  · exact .add hP hs (.sum hP hs univ fun k _ => .sum hP hs univ fun l _ => .mul' hP (h₂ k l)
      (of_alpha hP (mild_hat₂₀ hP hF k l))) (.sum hP hs univ fun k _ => .mul' hP (h₁ k)
        (of_alpha hP (mild_rate hP hF' k)))

omit hs in
/-- The remainder of the leading part is of size `α`, with a polynomial loss, given the bounds of
`P₁` and of its rate. -/
theorem seedTrialOpMild_lead {A : JoinedParams → X → Smooth}
    (hW : SeedTrialOpMild P (N + 1) (fun _ _ _ => 1) fun q x => seedTrialOpWave q (A q x))
    (hR : SeedTrialOpMild P N (fun _ _ _ => 1) fun q x => seedTrialOpWaveRate q (A q x)) :
    (∀ n p, SeedTrialOpMild P N (fun q _ _ => q.α) fun q x => seedTrialOpLead₂ q (A q x) n p) ∧
      (∀ p, SeedTrialOpMild P N (fun q _ _ => q.α) fun q x => seedTrialOpLead₁ q (A q x) p) ∧
      SeedTrialOpMild P N (fun q _ _ => q.α) fun q x => seedTrialOpLead₀ q (A q x) := by
  have hF' := hF_pred hF
  have h0 : ∀ (q : JoinedParams) (x : X) (z : Outer), P q x z → 0 ≤ q.α := fun q _ _ _ => q.alpha_pos.le
  have h1 : ∀ (q : JoinedParams) (x : X) (z : Outer), P q x z → (0 : ℝ) ≤ 1 :=
    fun _ _ _ _ => zero_le_one
  have hW' := hW.order_le (Nat.le_succ N)
  refine ⟨fun n p => ?_, fun p => ?_, ?_⟩
  · exact .mul hP hW' (.add hP h0 (.mul' hP (mild_tilt hP hF' n) (mild_frame hP hF' none p))
      (.mul hP (mild_ite h1 .one) (mild_tilt hP hF' p)))
  · exact .sub hP h0 (.add hP h0 (.mul hP hW' (mild_hat₂₁ hP hF none none p))
      (.mul hP hR (mild_tilt hP hF' p))) (mild_ite h0 (.mul' hP (seedTrialOpMild_turn hP hF')
        (.outerField hP h1 hW (some none))))
  · exact .add hP h0 (.mul hP hW' (mild_hat₂₀ hP hF none none)) (.mul hP hR (mild_rate hP hF' none))

end Bounds

section Structure

variable (q : JoinedParams)

theorem seedTrialOpRadialOf_mem_smallPeriodic (g : ℝ → ℝ) : seedTrialOpRadialOf g ∈ smallPeriodic := by
  unfold seedTrialOpRadialOf
  split_ifs
  · exact radialFunction_mem_smallPeriodic _
  · exact zero_mem _

theorem seedTrialOpTurnField_mem_smallPeriodic : seedTrialOpTurnField q ∈ smallPeriodic :=
  Subalgebra.smul_mem _ (seedTrialOpRadialOf_mem_smallPeriodic _) _

private theorem tilt_mem (n : Frame) : seedTrialOpTilt q n ∈ smallPeriodic := by
  unfold seedTrialOpTilt
  split_ifs
  · exact neg_mem (seedTrialOpTurnField_mem_smallPeriodic q)
  · exact zero_mem _

theorem seedTrialOpHatFrame_mem_smallPeriodic (k n : Frame) : seedTrialOpHatFrame q k n ∈ smallPeriodic := by
  unfold seedTrialOpHatFrame
  refine add_mem ?_ ?_
  · split_ifs
    · exact one_mem _
    · exact zero_mem _
  · split_ifs
    · exact tilt_mem q n
    · exact zero_mem _

theorem seedTrialOpHatRate_mem_smallPeriodic (k : Frame) : seedTrialOpHatRate q k ∈ smallPeriodic := by
  unfold seedTrialOpHatRate
  split_ifs
  · exact neg_mem (neg_mem (Subalgebra.smul_mem _ (seedTrialOpRadialOf_mem_smallPeriodic _) _))
  · exact zero_mem _

private theorem hat₂₁_mem (k l p : Frame) : seedTrialOpHat₂₁ q k l p ∈ smallPeriodic :=
  have hF := seedTrialOpHatFrame_mem_smallPeriodic q
  have hR := seedTrialOpHatRate_mem_smallPeriodic q
  add_mem (add_mem (sum_mem fun n _ => mul_mem (hF k n) (q.outerField_periodic n (hF l p)))
    (mul_mem (hF k p) (hR l))) (mul_mem (hR k) (hF l p))

private theorem hat₂₀_mem (k l : Frame) : seedTrialOpHat₂₀ q k l ∈ smallPeriodic :=
  have hR := seedTrialOpHatRate_mem_smallPeriodic q
  add_mem (sum_mem fun n _ => mul_mem (seedTrialOpHatFrame_mem_smallPeriodic q k n)
    (q.outerField_periodic n (hR l))) (mul_mem (hR k) (hR l))

variable {q} {A V : Smooth}

/-- The operator has periodic coefficients if its building blocks are periodic. -/
theorem seedTrialOpFarE_periodic (h₂ : ∀ k n, seedTrialOpHat₂ q A V k n ∈ smallPeriodic)
    (h₁ : ∀ k, seedTrialOpHat₁ q A V k ∈ smallPeriodic) (hW : seedTrialOpWave q A ∈ smallPeriodic)
    (hR : seedTrialOpWaveRate q A ∈ smallPeriodic) :
    (seedTrialOpFarE q A V).OuterForall (· ∈ smallPeriodic) := by
  refine ⟨fun n p => add_mem ?_ ?_, fun p => add_mem ?_ (sub_mem ?_ ?_), add_mem ?_ ?_⟩
  · exact sum_mem fun k _ => sum_mem fun l _ => mul_mem (h₂ k l)
      (mul_mem (seedTrialOpHatFrame_mem_smallPeriodic q k n) (seedTrialOpHatFrame_mem_smallPeriodic q l p))
  · refine mul_mem hW (add_mem (mul_mem (tilt_mem q n) (seedTrialOpHatFrame_mem_smallPeriodic q none p))
      (mul_mem ?_ (tilt_mem q p)))
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  · exact add_mem (sum_mem fun k _ => sum_mem fun l _ => mul_mem (h₂ k l) (hat₂₁_mem q k l p))
      (sum_mem fun k _ => mul_mem (h₁ k) (seedTrialOpHatFrame_mem_smallPeriodic q k p))
  · exact add_mem (mul_mem hW (hat₂₁_mem q none none p)) (mul_mem hR (tilt_mem q p))
  · split_ifs
    · exact mul_mem (seedTrialOpTurnField_mem_smallPeriodic q) (q.outerField_periodic _ hW)
    · exact zero_mem _
  · exact add_mem (sum_mem fun k _ => sum_mem fun l _ => mul_mem (h₂ k l) (hat₂₀_mem q k l))
      (sum_mem fun k _ => mul_mem (h₁ k) (seedTrialOpHatRate_mem_smallPeriodic q k))
  · exact add_mem (mul_mem hW (hat₂₀_mem q none none)) (mul_mem hR (seedTrialOpHatRate_mem_smallPeriodic q none))

/-- The coefficients of second order are symmetric. -/
theorem seedTrialOpFarE_symm (h₂ : ∀ k n, seedTrialOpHat₂ q A V k n = seedTrialOpHat₂ q A V n k)
    (n p : Frame) : (seedTrialOpFarE q A V).outer₂ n p = (seedTrialOpFarE q A V).outer₂ p n := by
  change seedTrialOpLift₂ q _ n p + seedTrialOpLead₂ q A n p =
    seedTrialOpLift₂ q _ p n + seedTrialOpLead₂ q A p n
  congr 1
  · rw [seedTrialOpLift₂, seedTrialOpLift₂, sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [h₂ l k, mul_comm (seedTrialOpHatFrame q l n)]
  · simp only [seedTrialOpLead₂, seedTrialOpHatFrame, ite_true]
    ring

/-- The value at a point. -/
private noncomputable def ev (z : Outer) : Smooth →ₐ[ℝ] ℝ :=
  (Pi.evalAlgHom ℝ (fun _ : Outer => ℝ) z).comp (joinedSmoothAlgebra Outer).val

private theorem outerField_eq_zero (n : Frame) {u : Smooth} {z : Outer}
    (h : (u : Outer → ℝ) =ᶠ[𝓝 z] 0) : (q.outerField n u : Outer → ℝ) z = 0 := by
  have h₁ : fderiv ℝ (u : Outer → ℝ) z = 0 := by
    rw [h.fderiv_eq]
    exact fderiv_const_apply _
  match n with
  | none =>
    change fderiv ℝ (u : Outer → ℝ) z _ = 0
    rw [h₁]
    rfl
  | some none =>
    change q.Ω.1 * fderiv ℝ (u : Outer → ℝ) z _ + q.Ω.2 * fderiv ℝ (u : Outer → ℝ) z _ = 0
    rw [h₁]
    simp
  | some (some i) =>
    change fderiv ℝ (u : Outer → ℝ) z _ = 0
    rw [h₁]
    rfl

/-- The coefficients vanish at the points near which the cutoff vanishes. -/
theorem seedTrialOpFarE_eq_zero
    (h₂ : ∀ k n, SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q)
      (seedTrialOpFarD₂ q A V k n))
    (h₁ : ∀ k, SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q)
      (seedTrialOpFarD₁ q A V k))
    (hW : SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q)
      (seedTrialOpFarGap q A))
    (hR : SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q)
      (seedTrialOpFarGapRate q A)) {z : Outer} (hz : seedTrialOpFarWeight q =ᶠ[𝓝 z.1] 0) :
    (seedTrialOpFarE q A V).OuterForall fun e => (e : Outer → ℝ) z = 0 := by
  have hz₀ : seedTrialOpFarWeight q z.1 = 0 := hz.self_of_nhds
  have e₂ (k n : Frame) : ev z (seedTrialOpHat₂ q A V k n) = 0 := (h₂ k n).eq_zero hz₀
  have e₁ (k : Frame) : ev z (seedTrialOpHat₁ q A V k) = 0 := (h₁ k).eq_zero hz₀
  have eW : ev z (seedTrialOpWave q A) = 0 := hW.eq_zero hz₀
  have eR : ev z (seedTrialOpWaveRate q A) = 0 := hR.eq_zero hz₀
  have eD : ev z (q.outerField (some none) (seedTrialOpWave q A)) = 0 := by
    refine outerField_eq_zero (some none) ?_
    filter_upwards [continuous_fst.continuousAt.eventually hz] with w hw
    exact hW.eq_zero hw
  refine ⟨fun n p => ?_, fun p => ?_, ?_⟩
  · change ev z (seedTrialOpLift₂ q _ n p + seedTrialOpLead₂ q A n p) = 0
    simp only [seedTrialOpLift₂, seedTrialOpLead₂, map_add, map_sum, map_mul, e₂, eW, zero_mul,
      sum_const_zero, add_zero]
  · change ev z (seedTrialOpLift₁ q _ _ p + seedTrialOpLead₁ q A p) = 0
    simp only [seedTrialOpLift₁, seedTrialOpLead₁, map_add, map_sub, map_sum, map_mul, e₂, e₁, eW, eR,
      zero_mul, sum_const_zero, add_zero, zero_sub, zero_add, neg_eq_zero]
    split_ifs
    · rw [map_mul, eD, mul_zero]
    · exact map_zero _
  · change ev z (seedTrialOpLift₀ q _ _ + seedTrialOpLead₀ q A) = 0
    simp only [seedTrialOpLift₀, seedTrialOpLead₀, map_add, map_sum, map_mul, e₂, e₁, eW, eR, zero_mul,
      sum_const_zero, add_zero]

end Structure

end NLW
