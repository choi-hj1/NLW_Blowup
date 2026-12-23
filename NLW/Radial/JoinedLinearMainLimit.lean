module

public import NLW.Radial.JoinedLinearMainRegular
import NLW.Radial.ApriorSolveLimit
import NLW.Radial.JoinedLinearDefsSolve

/-! # Limits of solution operators and compatibility of the orders

Proposition 5.3, step 3 of the proof (`τ → 0`). Solution operators on the sources of order `j` with
one estimate for every weight give a bounded solver of the limiting operator with the same
estimates, if the operators converge in norm from the fields of order `j` to the slots of order
zero. The proof takes a weak limit along a finer filter; convergence of the solution operators along
the given filter is not asserted. Solvers for different orders are compatible, because the estimate
of order zero determines the solution. The solution operator on sources of order zero is the
extension by density of the one of the lowest order. -/

public section

open Filter Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

namespace JoinedParams

variable {q : JoinedParams} {i₀ : Option UnitSphere}

section Weights

variable {A B : Type*} [Fintype A] [Fintype B]

/-- The slots read in the measure of the center `i`, in the space whose norm is the sum of the norms
of the slots. -/
private noncomputable def weightMap (q : JoinedParams) (i₀ i : Option UnitSphere) :
    JoinedLinearSlots A B (q.ballMeasure i₀) (q.outerMeasure i₀) →L[ℝ]
      PiLp 1 fun s : A ⊕ B => MeasureTheory.Lp ℝ 2
        (joinedLinearMeasure (q.ballMeasure i) (q.outerMeasure i) s) :=
  ((PiLp.continuousLinearEquiv 1 ℝ fun s : A ⊕ B => MeasureTheory.Lp ℝ 2
    (joinedLinearMeasure (q.ballMeasure i) (q.outerMeasure i) s)).symm : _ →L[ℝ] _) ∘L
      ContinuousLinearMap.pi fun s => (q.reweight i₀ i s).comp (PiLp.proj 2
        (fun s : A ⊕ B => MeasureTheory.Lp ℝ 2
          (joinedLinearMeasure (q.ballMeasure i₀) (q.outerMeasure i₀) s)) s)

private theorem norm_weightMap (i : Option UnitSphere)
    (u : JoinedLinearSlots A B (q.ballMeasure i₀) (q.outerMeasure i₀)) :
    ‖weightMap q i₀ i u‖ = q.slotNorm i u := by
  rw [PiLp.norm_eq_of_L1]
  rfl

end Weights

/-- Proposition 5.3, step 3 of the proof, `τ → 0`: if solution operators have one estimate for every
weight and the operators converge in norm from the fields of order `j` to the slots of order zero,
then there is a bounded solver of the limiting operator with the same estimate. Convergence of the
solution operators along `l` is not asserted. -/
theorem exists_solve_limit {ι : Type*} {l : Filter ι} [l.NeBot] {j : ℕ} {C : ℝ} (hC : 0 ≤ C)
    {S : ι → q.Source j i₀ →L[ℝ] q.Field j i₀} {L : ι → q.Field j i₀ →L[ℝ] q.SourceSlots 0 i₀}
    {L₀ : q.Field j i₀ →L[ℝ] q.SourceSlots 0 i₀}
    (hS : ∀ᶠ n in l, ∀ (i : Option UnitSphere) (g : q.Source j i₀),
      q.fieldNorm i (S n g : q.FieldSlots j i₀) ≤ C * q.sourceNorm i (g : q.SourceSlots j i₀))
    (heq : ∀ᶠ n in l, ∀ g : q.Source j i₀, L n (S n g) = q.lowerSourceSlots (Nat.zero_le j) i₀ g)
    (hL : Tendsto L l (𝓝 L₀)) :
    ∃ S₀ : q.Source j i₀ →L[ℝ] q.Field j i₀,
      (∀ (i : Option UnitSphere) (g : q.Source j i₀), q.fieldNorm i (S₀ g : q.FieldSlots j i₀) ≤
        C * q.sourceNorm i (g : q.SourceSlots j i₀)) ∧
      ∀ g : q.Source j i₀, L₀ (S₀ g) = q.lowerSourceSlots (Nat.zero_le j) i₀ g := by
  obtain ⟨D, hD, hDu⟩ := q.exists_slotNorm_le (A := JoinedLinearWord (Fin 2 ⊕ Fin 3) j)
    (B := JoinedLinearWord (Option (Fin 2 ⊕ Fin 3)) j) (i₀ := i₀) i₀
  let R (i : Option UnitSphere) := (weightMap (A := JoinedLinearBallIndex j)
    (B := JoinedLinearOuterIndex j) q i₀ i).comp (q.Field j i₀).subtypeL
  have hR (i : Option UnitSphere) (u : q.Field j i₀) :
      ‖R i u‖ = q.fieldNorm i (u : q.FieldSlots j i₀) := norm_weightMap i _
  obtain ⟨S₀, -, h₁, h₂⟩ := exists_limit_solve_of_tests (l := l) S L L₀
    ((q.lowerSourceSlots (Nat.zero_le j) i₀).comp (q.Source j i₀).subtypeL) R
    (fun i g => C * q.sourceNorm i (g : q.SourceSlots j i₀)) (K := C * D)
    (fun φ : StrongDual ℝ (q.SourceSlots 0 i₀) => φ)
    (fun z hz => SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) hz)
    (fun g => hS.mono fun n h => by
      refine ((q.norm_le_slotNorm _).trans (h i₀ g)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hDu _) hC)
    (fun i g => hS.mono fun n h => (hR i _).trans_le (h i g))
    (fun φ => ((continuous_const.clm_comp continuous_id).tendsto L₀).comp hL)
    (fun φ g => tendsto_const_nhds.congr' (heq.mono fun n h => (congrArg φ (h g)).symm))
  exact ⟨S₀, fun i g => (hR i _).symm.trans_le (h₁ i g), h₂⟩

section Compatible

theorem lowerField_lowerField {j j' j'' : ℕ} (h : j' ≤ j) (h' : j'' ≤ j') (u : q.Field j i₀) :
    q.lowerField h' i₀ (q.lowerField h i₀ u) = q.lowerField (h'.trans h) i₀ u := by
  have h₁ : (q.lowerField h' i₀).comp (q.lowerField h i₀) = q.lowerField (h'.trans h) i₀ :=
    field_clm_ext fun z => by
      have hz {k k' : ℕ} (hk : k' ≤ k) : q.lowerField hk i₀ (q.baseField k i₀ z) =
          q.baseField k' i₀ z := Subtype.ext (q.lowerFieldSlots_jet hk i₀ z)
      change q.lowerField h' i₀ (q.lowerField h i₀ (q.baseField j i₀ z)) = _
      rw [hz h, hz h', hz (h'.trans h)]
  exact congrArg (fun A : q.Field j i₀ →L[ℝ] q.Field j'' i₀ => A u) h₁

theorem lowerSource_lowerSource {j j' j'' : ℕ} (h : j' ≤ j) (h' : j'' ≤ j') (g : q.Source j i₀) :
    q.lowerSource h' i₀ (q.lowerSource h i₀ g) = q.lowerSource (h'.trans h) i₀ g := by
  refine (denseRange_joinedHigherSourceOf (V := q.sourceSpace)
    (q.smoothSourceJet j i₀)).induction_on (p := fun g =>
      q.lowerSource h' i₀ (q.lowerSource h i₀ g) = q.lowerSource (h'.trans h) i₀ g) g
      (isClosed_eq ?_ (q.lowerSource (h'.trans h) i₀).continuous) fun z => ?_
  · exact (q.lowerSource h' i₀).continuous.comp (q.lowerSource h i₀).continuous
  · have hz {k k' : ℕ} (hk : k' ≤ k) : q.lowerSource hk i₀
        (joinedHigherSourceOf (V := q.sourceSpace) (q.smoothSourceJet k i₀) z) =
          joinedHigherSourceOf (V := q.sourceSpace) (q.smoothSourceJet k' i₀) z :=
      Subtype.ext (q.lowerSourceSlots_smoothJet hk i₀ z)
    rw [hz h, hz h', hz (h'.trans h)]

/-- A field of order `j` with zero norm of order zero vanishes at order zero. -/
private theorem lowerField_eq_zero {j : ℕ} {u : q.Field j i₀}
    (h : q.fieldNorm i₀ (q.lowerField (Nat.zero_le j) i₀ u : q.FieldSlots 0 i₀) ≤ 0) :
    q.lowerField (Nat.zero_le j) i₀ u = 0 :=
  Subtype.ext (norm_eq_zero.1 (le_antisymm ((q.norm_le_slotNorm _).trans h) (norm_nonneg _)))

/-- Section 5.6: solution operators for all the orders `j₀ ≤ j ≤ m` are compatible at order zero,
and extend to the sources of order zero with the same estimate, if the estimate of order zero holds
for the fields of order `j₀`. The operators are given on the fields of each order with values in the
slots of order zero. -/
theorem exists_compatible_solve {j₀ m : ℕ} (hj₀ : 0 < j₀) (hm : j₀ ≤ m) {C : ℝ} (hC : 0 ≤ C)
    {L : ∀ j, q.Field j i₀ →L[ℝ] q.SourceSlots 0 i₀}
    (hL : ∀ j (hj : j₀ ≤ j), j ≤ m → ∀ u, L j₀ (q.lowerField hj i₀ u) = L j u)
    (hap : ∀ (i : Option UnitSphere) (u : q.Field j₀ i₀),
      q.fieldNorm i (q.lowerField (Nat.zero_le j₀) i₀ u : q.FieldSlots 0 i₀) ≤
        C * q.sourceNorm i (L j₀ u))
    (hex : ∀ j, j₀ ≤ j → j ≤ m → ∃ S : q.Source j i₀ →L[ℝ] q.Field j i₀,
      (∀ (i : Option UnitSphere) (g : q.Source j i₀), q.fieldNorm i (S g : q.FieldSlots j i₀) ≤
        C * q.sourceNorm i (g : q.SourceSlots j i₀)) ∧
      ∀ g : q.Source j i₀, L j (S g) = q.lowerSourceSlots (Nat.zero_le j) i₀ g) :
    ∃ solve : ∀ j, q.Source j i₀ →L[ℝ] q.Field j i₀,
      (∀ j, (j = 0 ∨ j₀ ≤ j) → j ≤ m → ∀ (i : Option UnitSphere) (g : q.Source j i₀),
        q.fieldNorm i (solve j g : q.FieldSlots j i₀) ≤
          C * q.sourceNorm i (g : q.SourceSlots j i₀)) ∧
      (∀ j, j₀ ≤ j → j ≤ m → ∀ g : q.Source j i₀,
        L j (solve j g) = q.lowerSourceSlots (Nat.zero_le j) i₀ g) ∧
      ∀ j, j₀ ≤ j → j ≤ m → ∀ g : q.Source j i₀, q.lowerField (Nat.zero_le j) i₀ (solve j g) =
        solve 0 (q.lowerSource (Nat.zero_le j) i₀ g) := by
  classical
  have hex' (j : ℕ) : ∃ S : q.Source j i₀ →L[ℝ] q.Field j i₀, j₀ ≤ j → j ≤ m →
      (∀ (i : Option UnitSphere) (g : q.Source j i₀), q.fieldNorm i (S g : q.FieldSlots j i₀) ≤
        C * q.sourceNorm i (g : q.SourceSlots j i₀)) ∧
      ∀ g : q.Source j i₀, L j (S g) = q.lowerSourceSlots (Nat.zero_le j) i₀ g := by
    by_cases h : j₀ ≤ j ∧ j ≤ m
    · obtain ⟨S, hS⟩ := hex j h.1 h.2
      exact ⟨S, fun _ _ => hS⟩
    · exact ⟨0, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ h⟩
  choose S hS using hex'
  obtain ⟨-, hS₀⟩ := hS j₀ le_rfl hm
  -- the solution operator of the lowest order, read at order zero
  let f : q.Source j₀ i₀ →ₗ[ℝ] q.Field 0 i₀ :=
    ((q.lowerField (Nat.zero_le j₀) i₀).comp (S j₀)).toLinearMap
  let e : q.Source j₀ i₀ →ₗ[ℝ] q.Source 0 i₀ := (q.lowerSource (Nat.zero_le j₀) i₀).toLinearMap
  have he : DenseRange e := q.denseRange_lowerSource (Nat.zero_le j₀) i₀
  have hzero (i : Option UnitSphere) (g : q.Source j₀ i₀) : q.fieldNorm i
      (f g : q.FieldSlots 0 i₀) ≤ C * q.sourceNorm i (e g : q.SourceSlots 0 i₀) := by
    have h := hap i (S j₀ g)
    rwa [hS₀ g] at h
  obtain ⟨D, hD, hDu⟩ := q.exists_slotNorm_le (A := JoinedLinearWord (Fin 2 ⊕ Fin 3) 0)
    (B := JoinedLinearWord (Option (Fin 2 ⊕ Fin 3)) 0) (i₀ := i₀) i₀
  have hnorm : ∃ C', ∀ g, ‖f g‖ ≤ C' * ‖e g‖ := ⟨C * D, fun g => by
    refine ((q.norm_le_slotNorm _).trans (hzero i₀ g)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hDu _) hC⟩
  let T : q.Source 0 i₀ →L[ℝ] q.Field 0 i₀ := f.extendOfNorm e
  have hT (g : q.Source j₀ i₀) : T (e g) = f g := LinearMap.extendOfNorm_eq he hnorm g
  refine ⟨Function.update S 0 T, fun j hj hjm i g => ?_, fun j hj hjm g => ?_, fun j hj hjm g => ?_⟩
  · rcases hj with rfl | hj
    · rw [Function.update_self]
      refine he.induction_on (p := fun g => q.fieldNorm i (T g : q.FieldSlots 0 i₀) ≤
        C * q.sourceNorm i (g : q.SourceSlots 0 i₀)) g (isClosed_le ?_ ?_) fun g => ?_
      · exact (q.continuous_slotNorm i).comp (continuous_subtypeVal.comp T.continuous)
      · exact continuous_const.mul ((q.continuous_slotNorm i).comp continuous_subtypeVal)
      · rw [hT]
        exact hzero i g
    · rw [Function.update_of_ne (hj₀.trans_le hj).ne']
      exact (hS j hj hjm).1 i g
  · rw [Function.update_of_ne (hj₀.trans_le hj).ne']
    exact (hS j hj hjm).2 g
  · rw [Function.update_of_ne (hj₀.trans_le hj).ne', Function.update_self]
    let u : q.Field j₀ i₀ := q.lowerField hj i₀ (S j g) - S j₀ (q.lowerSource hj i₀ g)
    have hu : L j₀ u = 0 := by
      rw [map_sub, hL j hj hjm, (hS j hj hjm).2, hS₀, sub_eq_zero]
      exact (congrArg (fun x : q.Source 0 i₀ => (x : q.SourceSlots 0 i₀))
        (lowerSource_lowerSource hj (Nat.zero_le j₀) g)).symm
    have h₁ : q.lowerField (Nat.zero_le j₀) i₀ u = 0 := by
      refine lowerField_eq_zero ?_
      have h₂ := hap i₀ u
      have h₃ : q.sourceNorm i₀ (0 : q.SourceSlots 0 i₀) = 0 := q.slotNorm_zero i₀
      rwa [hu, h₃, mul_zero] at h₂
    rw [map_sub, sub_eq_zero, lowerField_lowerField] at h₁
    rw [h₁, ← lowerSource_lowerSource hj (Nat.zero_le j₀) g]
    exact (hT (q.lowerSource hj i₀ g)).symm

end Compatible

end JoinedParams

end NLW
