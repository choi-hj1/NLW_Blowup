module

public import NLW.Acoustic.ShiftedCloseGraphEnergy
public import NLW.Acoustic.ShiftedHigherNormalLimits
import all NLW.Acoustic.ShiftedTorusContinuation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Linear evolution with finitely differentiable coefficients

Lemma 6.5, (6.6) and Theorem 3(i). The linear symmetric system on a compact interval of graphs is
solved by the torus and sphere Galerkin scheme when the coefficients and the source only have
tangential jets through a finite order `m`. The solution has tangential words of every length below
`m` and a normal derivative with words of length at most `m - 2`.
-/

public section

namespace NLW

open Set Filter MeasureTheory
open scoped InnerProductSpace Topology BigOperators

local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "D" => shiftedAcousticTrialTangentialDeriv

private theorem shiftedCloseGraph_has_word_of_jet {J : ℝ} {m : ℕ} (x : List Letter → H)
    (hx : ∀ w : List Letter, w.length < m → ∀ i,
      HasShiftedAcousticTangentialDeriv J i (x w) (x (i :: w))) (w : List Letter)
    (hw : w.length ≤ m) : HasShiftedAcousticTangentialWord J w (x []) (x w) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have hlt : w.length < m := by simpa only [List.length_cons, Nat.succ_le_iff] using hw
    exact ⟨x w, ih hlt.le, hx w hlt i⟩

private theorem shiftedCloseGraph_massConstant_nonneg {c L : ℝ}
    (hc : 0 < c) (hL : 0 ≤ L) (k : ℕ) : 0 ≤ shiftedProjectedMassWordConstant c L k := by
  induction k with
  | zero => exact inv_nonneg.mpr hc.le
  | succ k ih =>
    change 0 ≤ shiftedProjectedMassWordConstant c L k +
      (1 + L * shiftedProjectedMassWordConstant c L k) / c
    positivity

/-- Theorem 3(i): the linear symmetric system on an interval of graphs with positive time matrix has
a strong solution with prescribed trace at the initial graph. Unlike
`exists_shifted_completed_galerkin`, only the coefficient jets through order `m` are used, so the
background may have finite regularity. -/
theorem exists_shifted_evolution_of_coefficient_jets
    (P : FiniteGraphOverlapCoefficients (OuterTorus × UnitSphere))
    (A Q : ℝ → List Letter → H →L[ℝ] H) (S : ℝ → Fin 4 → List Letter → H →L[ℝ] H)
    (A' : ℝ → H →L[ℝ] H) (f : ℝ → List Letter → H) (u₀ : H) (g : List Letter → H)
    {a b c J T C F : ℝ} {m : ℕ}
    (hm : 2 ≤ m) (hab : a ≤ b) (hc : 0 < c) (hJ : J ≠ 0)
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hF : 0 ≤ F)
    (hA : ∀ t, A t [] = P.mass t) (hS : ∀ t, ∀ j, S t j [] = P.flux j t)
    (hM : ∀ t ∈ Icc a b, ∀ x, (P.M t x).IsSymm)
    (hcoer : ∀ t ∈ Icc a b, ∀ x : H, c * ‖x‖ ^ 2 ≤ inner ℝ x (P.mass t x))
    (hAt : ∀ t ∈ Icc a b, HasDerivAt (P.mass (ν := outerTransverseMeasure)) (A' t) t)
    (hTimeBound : ∀ t ∈ Icc a b, ‖A' t‖ ≤ T)
    (hSc : ∀ j, ContinuousOn (P.flux (ν := outerTransverseMeasure) j) (Icc a b))
    (hQc : ContinuousOn (fun t => Q t []) (Icc a b))
    (hfc : ContinuousOn (fun t => f t []) (Icc a b))
    (hcoef : ∀ t ∈ Icc a b, ∀ w : List Letter, w.length ≤ m →
      ‖A t w‖ ≤ C ∧ ‖Q t w‖ ≤ C ∧ ∀ j, ‖S t j w‖ ≤ C)
    (hder : ∀ t ∈ Icc a b, ∀ p : List Letter, p.length < m → ∀ i,
      HasShiftedCoefficientDeriv J i (A t p) (A t (i :: p)) ∧
      HasShiftedCoefficientDeriv J i (Q t p) (Q t (i :: p)) ∧
      ∀ j, HasShiftedCoefficientDeriv J i (S t j p) (S t j (i :: p)))
    (hForcing : ∀ t ∈ Icc a b, ∀ w : List Letter, w.length ≤ m → ‖f t w‖ ≤ F)
    (hForcingDeriv : ∀ t ∈ Icc a b, ∀ w : List Letter, w.length < m → ∀ i,
      HasShiftedAcousticTangentialDeriv J i (f t w) (f t (i :: w)))
    (hTrace : ∀ w : List Letter, w.length ≤ m → HasShiftedAcousticTangentialWord J w u₀ (g w))
    (hTraceBound : ∀ w : List Letter, w.length ≤ m → ‖g w‖ ≤ F) :
    ∃ (R : ℝ) (U V : ℝ → H) (W : (w : List Letter) → w.length < m → ℝ → H)
      (Z : (w : List Letter) → w.length + 2 ≤ m → ℝ → H),
      0 ≤ R ∧ U a = u₀ ∧
      (∀ hw, EqOn (W [] hw) U (Icc a b)) ∧
      (∀ w hw, ContinuousOn (W w hw) (Icc a b)) ∧
      (∀ w hw t, t ∈ Icc a b → ‖W w hw t‖ ≤ R) ∧
      (∀ (i : Letter) w (hw : (i :: w).length < m) t, t ∈ Icc a b →
        HasShiftedAcousticTangentialDeriv J i
          (W w (by simp only [List.length_cons] at hw; omega) t) (W (i :: w) hw t)) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt U (V t) (Icc a b) t ∧
        P.mass t (V t) + (∑ j, P.flux j t
          (W [shiftedAcousticFluxDirection j] (by simp; omega) t)) =
          Q t [] (U t) + f t []) ∧
      ∀ w hw, ContinuousOn (Z w hw) (Icc a b) ∧ (∀ t ∈ Icc a b, ‖Z w hw t‖ ≤ R) ∧
        ∀ t ∈ Icc a b, HasDerivWithinAt (W w (by omega)) (Z w hw t) (Icc a b) t := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hac : ContinuousOn (P.mass (ν := outerTransverseMeasure)) (Icc a b) :=
    fun t ht => (hAt t ht).continuousAt.continuousWithinAt
  have hgal (N : ℕ) := exists_shifted_acoustic_galerkin_solution P N ha hc
    (fun j => (shiftedAcousticTrial N).subtypeL.comp (D N J (shiftedAcousticFluxDirection j)))
    (fun t => Q t []) (fun t => f t []) u₀ hac hSc hQc hfc hcoer
  choose u v hui hgal using hgal
  have hdu N t ht := (hgal N t ht).1
  have hEq (N : ℕ) (t : ℝ) (ht : t ∈ Icc a b) :
      (shiftedAcousticTrial N).orthogonalProjectionOnto
        (P.mass t (v N t) + ∑ j, P.flux j t
          (D N J (shiftedAcousticFluxDirection j) (u N t))) =
        (shiftedAcousticTrial N).orthogonalProjectionOnto (Q t [] (u N t) + f t []) :=
    (hgal N t ht).2
  have huc N : ContinuousOn (u N) (Icc a b) :=
    fun t ht => (hdu N t ht).continuousAt.continuousWithinAt
  have hvc N := continuousOn_shifted_galerkin_velocity P (fun t => Q t []) (fun t => f t [])
    (u N) (v N) hc hac hSc hQc hfc hcoer (huc N) (hEq N)
  -- the fluxes indexed by all five letters
  let S₅ (t : ℝ) : Letter → List Letter → H →L[ℝ] H :=
    Sum.elim (Fin.cases (S t 0) fun _ _ => 0) (fun j => S t j.succ)
  have hzero (i : Letter) : HasShiftedCoefficientDeriv J i (0 : H →L[ℝ] H) 0 :=
    ⟨fun _ => 0, rfl, hasDerivAt_const _ _, fun x => Eventually.of_forall fun r => by
      simp only [zero_apply]
      exact PiLp.ext fun _ => map_zero (torusSpherePullback _ _)⟩
  have hS₅ (t : ℝ) (q : (List Letter → H →L[ℝ] H) → Prop) (h0 : q fun _ => 0)
      (h : ∀ j, q (S t j)) (j : Letter) : q (S₅ t j) := by
    rcases j with j | j
    · exact Fin.cases (h 0) (fun _ => h0) j
    · exact h j.succ
  obtain ⟨E, hE, hEnergy⟩ := exists_shifted_projected_word_bound_of_coefficient_jets
    A Q S₅ A' (fun t => f t []) (F := F) (J := J) (by omega : 1 ≤ m) hab hc hC hT
    (fun t ht => by simpa only [hA] using hAt t ht) hTimeBound hfc
    (fun t ht => by
      have hp := P.symmetric (ν := outerTransverseMeasure) t (hM t ht)
      refine ⟨by rw [hA t]; exact hp.1, fun j => ?_⟩
      exact hS₅ t (fun X => (X [] : H →ₗ[ℝ] H).IsSymmetric) (by intro x y; simp)
        (fun j => by rw [hS t j]; exact hp.2 j) j)
    (fun t ht z => by rw [hA t]; exact hcoer t ht z)
    (fun t ht w hw => ⟨(hcoef t ht w hw).1, (hcoef t ht w hw).2.1, fun j =>
      hS₅ t (fun X => ‖X w‖ ≤ C) (by simpa only [norm_zero] using hC)
        (fun j => (hcoef t ht w hw).2.2 j) j⟩)
    (fun t ht p hp i => ⟨(hder t ht p hp i).1, (hder t ht p hp i).2.1, fun j =>
      hS₅ t (fun X => HasShiftedCoefficientDeriv J i (X p) (X (i :: p))) (hzero i)
        (fun j => (hder t ht p hp i).2.2 j) j⟩)
  have hU (N : ℕ) (t : ℝ) (ht : t ∈ Icc a b) : shiftedProjectedWordNorm J m (u N t) ≤ E := by
    let Y := shiftedAcousticTrial N
    apply hEnergy N (u N) (v N) (hdu N) _ _ _ t ht
    · intro r hr
      have hsum : (∑ i, Y.orthogonalProjectionOnto (S₅ r i [] (D N J i (u N r)))) =
          ∑ j, Y.orthogonalProjectionOnto (P.flux j r
            (D N J (shiftedAcousticFluxDirection j) (u N r))) := by
        rw [Fintype.sum_sum_type, Fin.sum_univ_two]
        conv_rhs => rw [Fin.sum_univ_succ]
        rw [show (1 : Fin 2) = Fin.succ 0 from rfl]
        simp only [S₅, shiftedAcousticFluxDirection, Sum.elim_inl, Sum.elim_inr, Fin.cases_zero,
          Fin.cases_succ, hS r, zero_apply, map_zero, add_zero]
      rw [hA r]
      change Y.orthogonalProjectionOnto (P.mass r (v N r)) +
        (∑ i, Y.orthogonalProjectionOnto (S₅ r i [] (D N J i (u N r)))) =
        Y.orthogonalProjectionOnto (Q r [] (u N r)) + Y.orthogonalProjectionOnto (f r [])
      rw [hsum, ← map_sum, ← map_add, ← map_add]
      exact hEq N r hr
    · intro w hw
      rw [hui N]
      exact (norm_shifted_projected_word_le_of_has_word (hTrace w hw) N).trans (hTraceBound w hw)
    · intro r hr w hw
      exact (norm_shifted_projected_word_le_of_has_word
        (shiftedCloseGraph_has_word_of_jet (f r) (hForcingDeriv r hr) w hw) N).trans
          (hForcing r hr w hw)
  -- the normal velocity
  let k := m - 1
  have hkm : k + 1 = m := by dsimp only [k]; omega
  let CF := Real.sqrt (graphWordsThrough Letter k).card * F
  let CM := shiftedProjectedMassWordConstant c ((2 : ℝ) ^ k * C) k
  let R := max (max F E) (CM * (5 * ((1 + (2 : ℝ) ^ k) * C * E) + CF))
  have hR : 0 ≤ R := hF.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hCM : 0 ≤ CM := shiftedCloseGraph_massConstant_nonneg hc (by positivity) k
  have hER : E ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hFR : F ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hV (N : ℕ) (t : ℝ) (ht : t ∈ Icc a b) (w : List Letter) (hw : w.length + 1 ≤ m) :
      ‖graphTangentialWord (D N J) w (v N t)‖ ≤ R := by
    let Y := shiftedAcousticTrial N
    have hFk : shiftedProjectedWordNorm J k (Y.orthogonalProjectionOnto (f t [])) ≤ CF := by
      rw [show CF = Real.sqrt ((graphWordsThrough Letter k).card * F ^ 2) by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hF]]
      apply Real.sqrt_le_sqrt
      rw [show (↑(graphWordsThrough Letter k).card : ℝ) * F ^ 2 =
        ∑ _w ∈ graphWordsThrough Letter k, F ^ 2 by simp]
      apply Finset.sum_le_sum
      intro p hp
      have hpm : p.length ≤ m := (mem_graphWordsThrough.mp hp).trans (by omega)
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_shifted_projected_word_le_of_has_word
          (shiftedCloseGraph_has_word_of_jet (f t) (hForcingDeriv t ht) p hpm) N).trans
          (hForcing t ht p hpm)) 2
    have hb := norm_shifted_projected_normal_word_le P t hc hC (A t) (Q t) (S t)
      (m := k) (hA t) (hS t)
      (fun p hp => hder t ht p (by omega)) (fun p hp => hcoef t ht p (by omega))
      (u N t) (v N t) (f t []) (hcoer t ht) (hEq N t ht) w (by omega)
    rw [hkm] at hb
    refine hb.trans ((mul_le_mul_of_nonneg_left (add_le_add ?_ hFk) hCM).trans (le_max_right _ _))
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hU N t ht) (by positivity)) (by norm_num)
  have hstart : Tendsto (fun n => (u n a : H)) atTop (𝓝 u₀) :=
    tendsto_shifted_galerkin_fixed_trace hui
  obtain ⟨U, V, W, hUa, hUlim, hVlim, hWlim, hW₀, hWb, _, hPair, hEqn, hInt⟩ :=
    exists_shifted_galerkin_continuation_on_Icc P hm ha hc hJ hT hC hR
      A Q S A' f u₀ u v (fun t _ => hA t) (fun t _ => hS t) hAt hTimeBound hM hcoer hSc hQc
      hcoef hder
      (fun t ht w hw => (hForcing t ht w hw).trans hFR) hForcingDeriv
      (fun N t ht w hw => (norm_shifted_projected_word_le_word_norm hw (u N t)).trans
        ((hU N t ht).trans hER))
      hV hvc hdu hstart hEq
  obtain ⟨Z, _, hZb, hZi⟩ := exists_shifted_galerkin_mixed_word_limits hm hJ hR u v V
    (fun w hw => W w (by omega)) hvc hdu hVlim (fun w hw => hWlim w (by omega)) hV
  have hVc : ContinuousOn V (Icc a b) :=
    hVlim.continuousOn (Eventually.frequently (Eventually.of_forall fun N =>
      (shiftedAcousticTrial N).subtypeL.continuous.comp_continuousOn (hvc N)))
  refine ⟨R, U, V, W, Z, hR, hUa, hW₀, ?_, hWb, ?_, ?_, ?_⟩
  · intro w hw
    exact (hWlim w hw).continuousOn (Eventually.frequently (Eventually.of_forall fun N =>
      ((shiftedAcousticTrial N).subtypeL.comp
        (graphTangentialWord (D N J) w)).continuous.comp_continuousOn (huc N)))
  · intro i w hw t ht
    exact hasShiftedAcousticTangentialDeriv_of_trial_pairing (hPair i w hw t ht)
  · intro t ht
    exact ⟨hasDerivWithinAt_of_shifted_normal_integral hVc hInt ht, hEqn t ht⟩
  · intro w hw
    exact ⟨(hZi w hw).1, hZb w hw, fun t ht =>
      hasDerivWithinAt_of_shifted_normal_integral (hZi w hw).1 (hZi w hw).2 ht⟩

end NLW
