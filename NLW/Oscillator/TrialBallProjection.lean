module

public import NLW.Acoustic.GraphTrialFromBall
public import NLW.Oscillator.TrialResidualJetBudget

import Mathlib.Tactic.Positivity

/-! # Oscillator projection and normalized correction on a closed spatial ball -/

public section

open Function MeasureTheory Metric Set
open scoped BigOperators ContDiff

namespace NLW

variable {A Y : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [ProperSpace Y]

/-- Extension of a forcing from the closed spatial ball, with a joint jet bound
linear in its within-ball jet bound. The angle and each slow parameter period
are translations in the unreflected factor. -/
theorem exists_trialBall_forcing_extension {periods : Set A} {R T : ℝ}
    (m : ℕ) (hR : 0 < R) :
    ∃ K ≥ (0 : ℝ), ∀ {F : (A × ℝ) × Y → ℝ} {B : ℝ}, 0 ≤ B →
      ContDiffOn ℝ m F (trialBallDomain (A × ℝ) R) →
      (∀ j ≤ m, ∀ z ∈ trialBallDomain (A × ℝ) R,
        ‖iteratedFDerivWithin ℝ j F (trialBallDomain (A × ℝ) R) z‖ ≤ B) →
      (∀ a ∈ periods, ∀ y ∈ closedBall (0 : Y) R, ∀ t,
        Periodic (fun b => F ((b, t), y)) a) →
      (∀ a, ∀ y ∈ closedBall (0 : Y) R, Periodic (fun t => F ((a, t), y)) T) →
      ∃ S : (A × Y) → ℝ → ℝ,
        TrialJointJets ((fun a : A => (a, (0 : Y))) '' periods) T m S (K * B) ∧
        ∀ x ∈ trialBallDomain A R, S x = fun t => F ((x.1, t), x.2) := by
  let e : ((A × Y) × ℝ) ≃L[ℝ] ((A × ℝ) × Y) :=
    (ContinuousLinearEquiv.prodAssoc ℝ A Y ℝ).trans
      (((ContinuousLinearEquiv.refl ℝ A).prodCongr (ContinuousLinearEquiv.prodComm ℝ Y ℝ)).trans
        (ContinuousLinearEquiv.prodAssoc ℝ A ℝ Y).symm)
  let r := R / (2 * ((m : ℝ) + 1))
  have hm : 0 < (m : ℝ) + 1 := by positivity
  have hr : 0 < r := div_pos hR (mul_pos (by positivity) hm)
  have hcollar : ((m : ℝ) + 1) * r ≤ R / 2 := by
    dsimp only [r]
    rw [← mul_div_assoc, mul_comm (2 : ℝ), mul_div_mul_left _ _ hm.ne']
  choose D hD hbound using fun i : Fin (m + 1) =>
    exists_norm_iteratedFDeriv_trialBallReflection_le
      (P := A × ℝ) (Y := Y) (F := ℝ) (Nat.le_of_lt_succ i.isLt) hR hr hcollar
  let L : ((A × Y) × ℝ) →L[ℝ] ((A × ℝ) × Y) := e
  let K := fun i : Fin (m + 1) => D i * ‖L‖ ^ (i : ℕ)
  have hK (i) : 0 ≤ K i :=
    mul_nonneg (zero_le_one.trans (hD i)) (pow_nonneg (norm_nonneg L) (i : ℕ))
  refine ⟨∑ i, K i, Finset.sum_nonneg fun i _ => hK i, ?_⟩
  intro F B hB hF hjet hslow hangle
  let S := fun x t => trialBallCoefficientExtension e m R F (x, t)
  have hperiod : ∀ d ∈ ((fun a : A => (a, (0 : ℝ))) '' periods ∪ {(0, T)}),
      ∀ y ∈ closedBall (0 : Y) R, Periodic (fun b => F (b, y)) d := by
    intro d hd y hy b
    rcases hd with hd | hd
    · obtain ⟨a, ha, rfl⟩ := hd
      change F ((b.1 + a, b.2 + 0), y) = F (b, y)
      rw [add_zero]
      exact hslow a ha y hy b.2 b.1
    · have hd' : d = (0, T) := mem_singleton_iff.mp hd
      subst d
      change F ((b.1 + 0, b.2 + T), y) = F (b, y)
      rw [add_zero]
      exact hangle b.1 y hy b.2
  obtain ⟨hreg, _, hagree, hper, _, _⟩ :=
    trialBallCoefficientExtension_jets e hR hB hF hjet hperiod
  refine ⟨S, ⟨hreg, ?_, ?_, ?_⟩, ?_⟩
  · intro x t
    have h := hper (0, T) (Or.inr (mem_singleton _)) (x, t)
    change S (x + 0) (t + T) = S x t at h
    simpa only [add_zero] using h
  · rintro _ ⟨a, ha, rfl⟩ x
    funext t
    have h := hper (a, 0) (Or.inl ⟨a, ha, rfl⟩) (x, t)
    change S (x + (a, 0)) (t + 0) = S x t at h
    simpa only [add_zero] using h
  · intro x t _ j hj
    let i : Fin (m + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    have hreflection := contDiff_trialBallReflection hR hr hcollar hF
    change ‖iteratedFDeriv ℝ j (trialBallReflection m R r F ∘ L) (x, t)‖ ≤ _
    rw [L.iteratedFDeriv_comp_right hreflection (x, t) (Nat.cast_le.mpr hj)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc
      _ ≤ D i * B * ‖L‖ ^ j :=
        mul_le_mul_of_nonneg_right
          (hbound i F B hB hF (fun l hl => hjet l (hl.trans hj)) (L (x, t)))
          (pow_nonneg (norm_nonneg L) j)
      _ = K i * B := mul_right_comm _ _ _
      _ ≤ (∑ i, K i) * B :=
        mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ => hK i) (Finset.mem_univ i)) hB
  · intro x hx
    funext t
    have hz : ((x.1, t), x.2) ∈ trialBallDomain (A × ℝ) R := ⟨mem_univ _, hx.2⟩
    exact hagree hz

/-- The canonical projection and normalized Hill corrector on the closed ball.
Both inherit every slow parameter period. Each within-ball slow jet of the
corrector retains two angle derivatives beyond the total forcing order, with
the forced equation and normalization valid on the entire closed ball. -/
theorem exists_oscillator_trial_ball_correction_jets {periods : Set A}
    {p : ℕ} {P v : ℝ → ℝ} {R T : ℝ} (m : ℕ) (hR : 0 < R)
    (hp : 1 < p) (hodd : Odd p)
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (h₀ : P 0 ≠ 0 ∨ v 0 ≠ 0) (hPT : Periodic P T) (hT : 0 < T) :
    ∃ C ≥ (0 : ℝ), ∀ {F : (A × ℝ) × Y → ℝ} {B : ℝ}, 0 ≤ B →
      ContDiffOn ℝ m F (trialBallDomain (A × ℝ) R) →
      (∀ j ≤ m, ∀ z ∈ trialBallDomain (A × ℝ) R,
        ‖iteratedFDerivWithin ℝ j F (trialBallDomain (A × ℝ) R) z‖ ≤ B) →
      (∀ a ∈ periods, ∀ y ∈ closedBall (0 : Y) R, ∀ t,
        Periodic (fun b => F ((b, t), y)) a) →
      (∀ a, ∀ y ∈ closedBall (0 : Y) R, Periodic (fun t => F ((a, t), y)) T) →
      let s := trialBallDomain A (Y := Y) R
      let S := fun (x : A × Y) t => F ((x.1, t), x.2)
      let b := fun x => oscillatorTrialCoefficient v (S x) T
      let W := fun x => oscillatorTrialProfile p P v (S x) T
      ContDiffOn ℝ m b s ∧ ContDiffOn ℝ m (uncurry W) (s ×ˢ (univ : Set ℝ)) ∧
      (∀ a ∈ periods, ∀ y ∈ closedBall (0 : Y) R,
        Periodic (fun b' => b (b', y)) a ∧ Periodic (fun b' => W (b', y)) a) ∧
      ∀ x ∈ s,
        (∀ k ≤ m, ‖iteratedFDerivWithin ℝ k b s x‖ ≤ C * B) ∧
        Periodic (W x) T ∧ ContDiff ℝ 2 (W x) ∧
        (∫ t in 0..T, W x t * v t) = 0 ∧
        (∀ k ≤ m, ContDiff ℝ (↑(m - k + 2) : ℕ∞)
          (fun t => iteratedFDerivWithin ℝ k (fun y => W y t) s x) ∧
          ∀ j ≤ m - k + 2, ∀ t ∈ Icc 0 T,
            ‖iteratedDeriv j (fun u => iteratedFDerivWithin ℝ k (fun y => W y u) s x) t‖ ≤ C * B) ∧
        ∀ t, deriv (deriv (W x)) t + (p : ℝ) * P t ^ (p - 1) * W x t +
          b x * v t + S x t = 0 := by
  obtain ⟨K, hK, hext⟩ := exists_trialBall_forcing_extension
    (A := A) (Y := Y) (periods := periods) (T := T) m hR
  obtain ⟨D, hD, hsolve⟩ := exists_oscillator_trial_correction_jets
    (periods := (fun a : A => (a, (0 : Y))) '' periods) m hp hodd hP hv h₀ hPT hT
  refine ⟨D * K, mul_nonneg hD hK, ?_⟩
  intro F B hB hF hjet hslow hangle
  obtain ⟨S', hS', hagree⟩ := hext hB hF hjet hslow hangle
  obtain ⟨hb', hW', heq⟩ := hsolve (mul_nonneg hK hB) hS'.to_mixedJets
  dsimp only
  let s := trialBallDomain A (Y := Y) R
  let S := fun (x : A × Y) t => F ((x.1, t), x.2)
  let b := fun x => oscillatorTrialCoefficient v (S x) T
  let W := fun x => oscillatorTrialProfile p P v (S x) T
  let b' := fun x => oscillatorTrialCoefficient v (S' x) T
  let W' := fun x => oscillatorTrialProfile p P v (S' x) T
  have hb : EqOn b' b s :=
    fun x hx => congrArg (fun f => oscillatorTrialCoefficient v f T) (hagree x hx)
  have hW : EqOn W' W s :=
    fun x hx => congrArg (fun f => oscillatorTrialProfile p P v f T) (hagree x hx)
  have hs : UniqueDiffOn ℝ s :=
    uniqueDiffOn_univ.prod (uniqueDiffOn_convex (convex_closedBall (0 : Y) R)
      ((nonempty_ball.mpr hR).mono ball_subset_interior_closedBall))
  refine ⟨hb'.contDiff.contDiffOn.congr hb.symm,
    hW'.contDiff.contDiffOn.congr (fun z hz => congrFun (hW hz.1).symm z.2), ?_, ?_⟩
  · intro a ha y hy
    have hmem (b : A) : (b, y) ∈ s := ⟨mem_univ _, hy⟩
    have ha' : (a, (0 : Y)) ∈ (fun a : A => (a, (0 : Y))) '' periods := ⟨a, ha, rfl⟩
    constructor
    · intro d
      change b (d + a, y) = b (d, y)
      rw [← hb (hmem (d + a)), ← hb (hmem d)]
      simpa only [Prod.mk_add_mk, add_zero] using hb'.periodic (a, 0) ha' (d, y)
    · intro d
      change W (d + a, y) = W (d, y)
      rw [← hW (hmem (d + a)), ← hW (hmem d)]
      simpa only [Prod.mk_add_mk, add_zero] using hW'.slowPeriodic (a, 0) ha' (d, y)
  · intro x hx
    have hbjet (k) (hk : k ≤ m) :
        iteratedFDerivWithin ℝ k b s x = iteratedFDeriv ℝ k b' x :=
      (iteratedFDerivWithin_congr hb.symm hx k).trans
        (iteratedFDerivWithin_eq_iteratedFDeriv hs
          (hb'.contDiff.of_le (Nat.cast_le.mpr hk)).contDiffAt hx)
    have hWjet (k) (hk : k ≤ m) :
        (fun t => iteratedFDerivWithin ℝ k (fun y => W y t) s x) =
          fun t => iteratedFDeriv ℝ k (fun y => W' y t) x := by
      funext t
      have hsec : ContDiff ℝ k (fun y => W' y t) :=
        (hW'.contDiff.of_le (Nat.cast_le.mpr hk)).comp (contDiff_id.prodMk contDiff_const)
      exact (iteratedFDerivWithin_congr (fun y hy => congrFun (hW hy).symm t) hx k).trans
        (iteratedFDerivWithin_eq_iteratedFDeriv hs hsec.contDiffAt hx)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk
      rw [hbjet k hk, mul_assoc]
      exact hb'.bound x k hk
    · change Periodic (W x) T
      rw [← hW hx]
      exact hW'.anglePeriodic x
    · change ContDiff ℝ 2 (W x)
      rw [← hW hx]
      exact hW'.fiberContDiff x
    · change (∫ t in 0..T, W x t * v t) = 0
      rw [← hW hx]
      exact hW'.orthogonal x
    · intro k hk
      rw [hWjet k hk]
      refine ⟨hW'.jetContDiff x k hk, ?_⟩
      intro j hj t ht
      rw [mul_assoc]
      exact hW'.bound x k hk j hj t ht
    · intro t
      change deriv (deriv (W x)) t + (p : ℝ) * P t ^ (p - 1) * W x t +
        b x * v t + S x t = 0
      have hSx : S' x = S x := hagree x hx
      rw [← hW hx, ← hb hx, ← hSx]
      exact heq x t

end NLW
