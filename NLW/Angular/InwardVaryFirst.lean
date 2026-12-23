module

public import NLW.Angular.InwardSequence
public import NLW.Angular.AdjustedIteration
public import NLW.Angular.GlobalFirstSource

import NLW.Angular.FirstHeatSolution
import NLW.Angular.FirstOrderUniform
import NLW.Angular.EnvelopeWords
import NLW.Angular.InwardResidualHeat
import NLW.Angular.UniformHeatJets
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Uniform first inward heat jets for varying starts -/

public section

open Set
open scoped BigOperators ContDiff

namespace NLW

open SlowProfile

/-- Common incident envelope and correction bounds control the actual adjusted
first heat coefficients over arbitrary starts in `[0,1]`. The spherical
estimate has amplitude `D₁²` at time order zero and amplitude one at positive
time orders. The cutoff chart has scale-`D₁²` decay, and its time derivative
has uniform joint jets. The constants precede the starts and packet data. -/
theorem exists_uniform_inward_first_heat_jets_of_packet_data
    {N Λ : ℕ} (hN : 0 < N) (hΛ : 4 ≤ Λ)
    (B C : ℕ → ℝ) (hC : ∀ m, 0 ≤ C m) :
    ∃ K L Q : ℕ → ℕ → ℝ, (∀ n b, 0 ≤ K n b) ∧ (∀ n b, 0 ≤ L n b) ∧
      (∀ n j, 0 ≤ Q n j) ∧
      ∀ {ι : Type*} {a J D D₁ : ι → ℝ} {aStar d : ℝ}
        (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) d)
        (_ha : ∀ u, a u ∈ Icc (0 : ℝ) 1) (_hd : 1 ≤ d)
        (hD : ∀ u, 1 ≤ D u) (_hJ : ∀ u, 12 * D u ≤ J u) (_hD₁ : ∀ u, 1 ≤ D₁ u)
        (_henv : ∀ u k m x, ‖iteratedFDeriv ℝ m ((P u).envelope k) x‖ ≤ C m)
        (_hcorr : ∀ u m x, ‖iteratedFDeriv ℝ m (fun y : Space => ((Λ : ℝ) ^ 2 * N) *
          (P u).correction y) x‖ ≤ B m * ((d / J u)⁻¹) ^ m)
        (H₀ : ∀ u, InwardSmoothBackground (a u))
        (_ : ∀ u, inward_adjusted_heat_rule (J u) (D₁ u) (P u).correction 0
          (globalFirstHeatSource N Λ (P u).centers (P u).envelope
            (P u).radius_ge_one (hD u)) (H₀ u)),
        (∀ n b u m (w : List (Fin 3 × Fin 3)), m + w.length ≤ n →
          ∀ t ≥ a u, ∀ y : UnitSphere,
            |scaledSphereWord (J u) w (fun x => iteratedDerivWithin m
              (fun s => (H₀ u).value (s, x)) (Ici (a u)) t) y| ≤
              K n b * (if m = 0 then D₁ u ^ 2 else 1) / (1 + t / D₁ u ^ 2) ^ b) ∧
        (∀ n j b u (k : Fin (P u).count) (z : profileDomain (a u)),
          ((H₀ u).chart ((P u).centers k) (P u).chart_pos
            (P u).chart_lt (P u).chart_inside).jetSeminorm n j z ≤
            L n b * D₁ u ^ 2 / (1 + z.val.1 / D₁ u ^ 2) ^ b) ∧
        (∀ n j u (k : Fin (P u).count) (z : profileDomain (a u)),
          (kappaDerivation (a u) ((H₀ u).chart ((P u).centers k) (P u).chart_pos
            (P u).chart_lt (P u).chart_inside)).jetSeminorm n j z ≤ Q n j) := by
  classical
  obtain ⟨T, hT, hsource⟩ := exists_globalFirstHeatSource_derivative_bounds
    (Nat.one_le_of_lt hN) (zero_lt_four.trans_le hΛ) C hC
  choose W hW hword using fun n => exists_bound_scaledSphereWord_of_iteratedFDeriv_const_mul B n
  obtain ⟨A, hA, hheat⟩ := exists_uniform_angularHeatAdjusted_jets
  let M (n b m : ℕ) := max (W (n + 2 * (m - 1))) (T (n + 2 * max 1 m) m (b + 2))
  have hM (n b m : ℕ) : 0 ≤ M n b m := (hW _).trans (le_max_left _ _)
  let K (n b : ℕ) := ∑ m ∈ Finset.range (n + 1), A m b * M n b m
  have hK (n b : ℕ) : 0 ≤ K n b :=
    Finset.sum_nonneg fun m _ => mul_nonneg (hA m b) (hM n b m)
  obtain ⟨L, hL, hchart⟩ := exists_jetSeminorm_inwardChartSlowPotential_le
  choose Q hQ htimeChart using fun n j =>
    exists_uniform_jetSeminorm_kappaDerivation_first_heat_chart
      (fun k m => K (m + 1 + k) 0) (fun k m => hK (m + 1 + k) 0) n j
  refine ⟨K, fun n b => L n * K n b, Q, hK, fun n b => mul_nonneg (hL n) (hK n b), hQ, ?_⟩
  intro ι a J D D₁ aStar d P ha hd hD hJ hD₁ henv hcorr H₀ hactual
  let f := fun u => globalFirstHeatSource N Λ (P u).centers (P u).envelope
    (P u).radius_ge_one (hD u)
  have hScale : 1 ≤ (Λ : ℝ) ^ 2 * N := by
    have hΛr : (4 : ℝ) ≤ Λ := by exact_mod_cast hΛ
    exact one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ 4).trans hΛr))
      (Nat.one_le_cast.mpr (Nat.one_le_of_lt hN))
  have hf (u : ι) : ContDiff ℝ ∞ (Function.uncurry (f u)) :=
    contDiff_globalFirstHeatSource (P u).envelope_smooth (P u).radius_ge_one (hD u)
  have hSrc (u : ι) := hsource (P u).geometry (P u).radius_ge_one (hD u)
    (P u).envelope_smooth (henv u) (a u) (ha u).1
  have hdec (u : ι) : HasScaledSphereSourceDecay (J u) (a u) 1 (f u) := by
    intro w b
    refine ⟨T w.length 0 b, hT _ _ _, fun t ht y => ?_⟩
    simpa only [iteratedDerivWithin_zero, div_one] using
      hSrc u t ht w.length 0 b 0 le_rfl w le_rfl y
  choose U hU hUi g hg he hjets using fun u =>
    hheat (P u).radius_ge_one (hD₁ u) (ha u).1 (ha u).2 (hf u) (P u).correction_smooth (hdec u)
  let H := fun u => angularHeatAdjusted (J u) (D₁ u) (a u) (f u) (P u).correction (U u)
  have hval (u : ι) (t : ℝ) (ht : a u ≤ t) (y : UnitSphere) :
      (H₀ u).value (t, y) = H u t y := by
    obtain ⟨V, hV, hVi, hvalue⟩ := hactual u
    exact (hvalue t ht y).trans (congrFun (congrFun
      (angularHeatAdjusted_congr_initial_extension (F := (P u).correction) hV (hU u)
        (fun x => (hVi x).trans (hUi u x).symm)) t) y)
  have hsphere n b u m (w : List (Fin 3 × Fin 3)) (hw : m + w.length ≤ n)
      t (ht : a u ≤ t) (y : UnitSphere) :
      |scaledSphereWord (J u) w (fun x => iteratedDerivWithin m (fun s => H u s x)
        (Ici (a u)) t) y| ≤
        K n b * (if m = 0 then D₁ u ^ 2 else 1) / (1 + t / D₁ u ^ 2) ^ b := by
    refine (hjets u m n b (M n b m) (hM n b m) ?_ ?_ w (by omega) t ht y).trans ?_
    · intro v hv z
      exact (hword (n + 2 * (m - 1)) (P u).radius_ge_one hd hScale (P u).correction_smooth
        (fun k _ x => hcorr u k x) v hv z).trans (le_max_left _ _)
    · intro k hk v hv s hs z
      exact (hSrc u s hs _ _ (b + 2) k hk v hv z).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (inv_nonneg.mpr (pow_nonneg (add_nonneg zero_le_one ((ha u).1.trans hs)) _)))
    · rw [div_eq_mul_inv]
      have ht₀ := (ha u).1.trans ht
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun l _ => mul_nonneg (hA l b) (hM n b l))
          (Finset.mem_range_succ_iff.mpr (by omega : m ≤ n)))
        (by split <;> positivity)
  let I := Σ u : ι, Fin (P u).count
  have hcharts (u : ι) (k : Fin (P u).count) :
      (H₀ u).chart ((P u).centers k) (P u).chart_pos (P u).chart_lt (P u).chart_inside =
      inwardBackgroundProfile ((P u).centers k) (P u).chart_pos (P u).chart_lt
        (P u).chart_inside (g u) (hg u) :=
    inwardBackgroundProfile_congr_sphere _ _ _ _ _ (hg u)
      (fun t ht y => (hval u t ht y).trans (he u t ht y).symm)
  refine ⟨?_, ?_, ?_⟩
  · intro n b u m w hw t ht y
    rw [show (fun x : UnitSphere => iteratedDerivWithin m (fun s => (H₀ u).value (s, x))
      (Ici (a u)) t) = (fun x => iteratedDerivWithin m (fun s => H u s x) (Ici (a u)) t) from
        funext fun x => iteratedDerivWithin_congr (fun s hs => hval u s hs x) ht]
    exact hsphere n b u m w hw t ht y
  · intro n j b u k z
    rw [hcharts u k]
    let V (t : ℝ) := K n b * D₁ u ^ 2 / (1 + t / D₁ u ^ 2) ^ b
    have hV (t : ℝ) (ht : a u ≤ t) : 0 ≤ V t := by
      have ht₀ := (ha u).1.trans ht
      dsimp only [V]
      have hKn := hK n b
      positivity
    refine (hchart (hD u) (hJ u) ((P u).centers k) (hg u) (he u) V hV n j
      (fun m w hw t ht y => (hsphere n b u m w hw t ht y).trans ?_) z).trans_eq ?_
    · apply div_le_div_of_nonneg_right _ (by have := (ha u).1.trans ht; positivity)
      apply mul_le_mul_of_nonneg_left _ (hK n b)
      split
      · exact le_rfl
      · exact one_le_pow₀ (hD₁ u)
    · dsimp only [V]
      rw [← mul_div_assoc, ← mul_assoc]
  · intro n j u k z
    rw [hcharts u k, inwardBackgroundProfile_eq_zeroMode]
    exact htimeChart n j (a := fun x : I => a x.1) (J := fun x => J x.1) (D := fun x => D x.1)
      (fun x => (P x.1).centers x.2) (fun x => hD x.1) (fun x => hJ x.1)
      (fun x => H x.1) (fun x => g x.1) (fun x => hg x.1) (fun x => he x.1)
      (fun x k m w hw t ht y => by
        simpa only [Nat.add_one_ne_zero, ite_false, mul_one, pow_zero, div_one] using
          hsphere (m + 1 + k) 0 x.1 (m + 1) w (Nat.add_le_add_left hw _) t ht y)
      ⟨u, k⟩ z

/-- The degree-zero coefficients of singleton histories have common spherical
and cutoff chart budgets over their actual starts and over every completed
stage. The initial adjusted heat rule identifies the coefficient, and the
history update preserves it at every subsequent stage. -/
theorem exists_uniform_inward_singleton_history_first_heat_jets
    {ι : Type*} {N Λ : ℕ} {a J D D₁ : ι → ℝ} {aStar d ℓ : ℝ}
    (hN : 0 < N) (hΛ : 4 ≤ Λ)
    (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) d)
    (B C : ℕ → ℝ) (hC : ∀ m, 0 ≤ C m)
    (ha : ∀ u, a u ∈ Icc (0 : ℝ) 1) (hd : 1 ≤ d)
    (hD : ∀ u, 1 ≤ D u) (hJ : ∀ u, 12 * D u ≤ J u) (hD₁ : ∀ u, 1 ≤ D₁ u)
    (henv : ∀ u k m x, ‖iteratedFDeriv ℝ m ((P u).envelope k) x‖ ≤ C m)
    (hcorr : ∀ u m x, ‖iteratedFDeriv ℝ m (fun y : Space => ((Λ : ℝ) ^ 2 * N) *
      (P u).correction y) x‖ ≤ B m * ((d / J u)⁻¹) ^ m)
    (c : ℕ → ℝ) (M : ℕ)
    (p : ∀ u (k : Fin (P u).count), InitialProfile (a u) (incidentLabels hN hΛ) ((P u).envelope k))
    (S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit => (P u).count))
    (hist : ∀ u, InwardSequenceStage.History (fun _ : Unit => P u)
      (fun _ => D₁ u) hN hΛ (fun _ => p u) c ℓ M (S u))
    (hseed : ∀ u, inward_adjusted_heat_rule (J u) (D₁ u) (P u).correction 0
      (globalFirstHeatSource N Λ (P u).centers (P u).envelope (P u).radius_ge_one (hD u))
      ((S u 0).slow () 0)) :
    let H₀ := fun r u => (S u r).slow () 0
    ∃ K L Q : ℕ → ℕ → ℝ, (∀ n b, 0 ≤ K n b) ∧ (∀ n b, 0 ≤ L n b) ∧
      (∀ n j, 0 ≤ Q n j) ∧
      ∀ r ≤ M,
        (∀ n b u m (w : List (Fin 3 × Fin 3)), m + w.length ≤ n →
          ∀ t ≥ a u, ∀ y : UnitSphere,
            |scaledSphereWord (J u) w (fun x => iteratedDerivWithin m
              (fun s => (H₀ r u).value (s, x)) (Ici (a u)) t) y| ≤
              K n b * (if m = 0 then D₁ u ^ 2 else 1) / (1 + t / D₁ u ^ 2) ^ b) ∧
        (∀ n j b u (k : Fin (P u).count) (z : profileDomain (a u)),
          ((H₀ r u).chart ((P u).centers k) (P u).chart_pos
            (P u).chart_lt (P u).chart_inside).jetSeminorm n j z ≤
            L n b * D₁ u ^ 2 / (1 + z.val.1 / D₁ u ^ 2) ^ b) ∧
        (∀ n j u (k : Fin (P u).count) (z : profileDomain (a u)),
          (kappaDerivation (a u) ((H₀ r u).chart ((P u).centers k) (P u).chart_pos
            (P u).chart_lt (P u).chart_inside)).jetSeminorm n j z ≤ Q n j) := by
  dsimp only
  obtain ⟨K, L, Q, hK, hL, hQ, hbound⟩ :=
    exists_uniform_inward_first_heat_jets_of_packet_data hN hΛ B C hC
  refine ⟨K, L, Q, hK, hL, hQ, fun r hr => ?_⟩
  apply hbound P ha hd hD hJ hD₁ henv hcorr (fun u => (S u r).slow () 0)
  intro u
  rw [((hist u).agree_completed (fun _ : Unit => P u) (Nat.zero_le r) hr).2 () 0 le_rfl]
  exact hseed u

end NLW
