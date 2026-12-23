module

public import NLW.Acoustic.ShiftedCloseGraphSolve
public import NLW.Acoustic.ShiftedLinearExistence
import all NLW.Acoustic.ShiftedCloseGraphSolve
import all NLW.Acoustic.ShiftedLinearExistence
import all NLW.Acoustic.ShiftedTorusContinuation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The forward problem with two independent angles

Lemma 6.5, (6.6) and Theorem 3(i). The clock of the shifted operator is the combination `rate.1 ∂₁ +
rate.2 ∂₂` of both angle derivatives, so its flux occupies two of the five tangential directions.
The symmetric system is solved here with zero data and with one flux for each of the five
directions, for coefficients and sources having tangential jets only through a finite order.
-/

public section

namespace NLW

open Set Filter MeasureTheory
open scoped InnerProductSpace Topology BigOperators NNReal

local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "D" => shiftedAcousticTrialTangentialDeriv
local notation "Trial" => shiftedAcousticTrial

private theorem shiftedCloseGraph_word_unique {J : ℝ} {w : List Letter} {x y z : H}
    (hy : HasShiftedAcousticTangentialWord J w x y)
    (hz : HasShiftedAcousticTangentialWord J w x z) : y = z := by
  induction w generalizing y z with
  | nil => exact Eq.trans (Eq.symm hy) hz
  | cons i w ih =>
    obtain ⟨y', hy', hdy⟩ := hy
    obtain ⟨z', hz', hdz⟩ := hz
    obtain rfl := ih hy' hz'
    exact HasDerivAt.unique hdy hdz

private theorem shiftedCloseGraph_wordNorm_mono {N k m : ℕ} (hkm : k ≤ m) (J : ℝ)
    (x : Trial N) : shiftedProjectedWordNorm J k x ≤ shiftedProjectedWordNorm J m x :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hw => mem_graphWordsThrough.mpr ((mem_graphWordsThrough.mp hw).trans hkm))
    fun _ _ _ => sq_nonneg _)

/-- Theorem 3(i): the forward problem with zero data at the initial graph for the symmetric system
with positive time matrix `A` and one flux for each of the two angles and three rotations. The
coefficients and the source have tangential jets through order `m` only. The solution has continuous
and bounded tangential words of every length below `m`. -/
theorem exists_shiftedCloseGraph_forward_evolution
    (A Q : ℝ → List Letter → H →L[ℝ] H) (S : ℝ → Letter → List Letter → H →L[ℝ] H)
    (A' : ℝ → H →L[ℝ] H) (f : ℝ → List Letter → H)
    {a b c J T C F : ℝ} {m : ℕ}
    (hm : 2 ≤ m) (hab : a ≤ b) (hc : 0 < c) (hJ : J ≠ 0)
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hF : 0 ≤ F)
    (hsym : ∀ t ∈ Icc a b, (A t [] : H →ₗ[ℝ] H).IsSymmetric ∧
      ∀ j, (S t j [] : H →ₗ[ℝ] H).IsSymmetric)
    (hcoer : ∀ t ∈ Icc a b, ∀ z : H, c * ‖z‖ ^ 2 ≤ inner ℝ z (A t [] z))
    (hAt : ∀ t ∈ Icc a b, HasDerivAt (fun s => A s []) (A' t) t)
    (hTimeBound : ∀ t ∈ Icc a b, ‖A' t‖ ≤ T)
    (hSc : ∀ j, ContinuousOn (fun t => S t j []) (Icc a b))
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
      HasShiftedAcousticTangentialDeriv J i (f t w) (f t (i :: w))) :
    ∃ (R : ℝ) (V : ℝ → H) (W : List Letter → ℝ → H), 0 ≤ R ∧ W [] a = 0 ∧
      (∀ w, w.length < m → ContinuousOn (W w) (Icc a b)) ∧
      (∀ w, w.length < m → ∀ t ∈ Icc a b, ‖W w t‖ ≤ R) ∧
      (∀ (i : Letter) w, (i :: w).length < m → ∀ t ∈ Icc a b,
        HasShiftedAcousticTangentialDeriv J i (W w t) (W (i :: w) t)) ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt (W []) (V t) (Icc a b) t ∧
        A t [] (V t) + (∑ j, S t j [] (W [j] t)) = Q t [] (W [] t) + f t [] := by
  have hAc : ContinuousOn (fun t => A t []) (Icc a b) :=
    fun t ht => (hAt t ht).continuousAt.continuousWithinAt
  have hsyst : ShiftedHyperbolicCoefficients J a b c T C C (fun t => A t []) A'
      (fun j t => S t j []) (fun j t => S t j [j]) (fun t => Q t []) :=
    { continuousOn := hAc
      hasDerivAt := fun t ht => hAt t (Ioo_subset_Icc_self ht)
      coercive := hcoer
      symm := fun t ht => (hsym t ht).1
      flux_symm := fun t ht => (hsym t ht).2
      flux_deriv := fun t ht j => (hder t ht [] (by simp; omega) j).2.2 j
      deriv_bound := fun t ht => hTimeBound t (Ioo_subset_Icc_self ht)
      flux_deriv_bound := fun t ht j =>
        (hcoef t (Ioo_subset_Icc_self ht) [j] (by simp; omega)).2.2 j
      lower_bound := fun t ht => (hcoef t ht [] (by simp)).2.1 }
  choose u v hinit hdu he using fun N =>
    exists_shiftedAcousticLinear_galerkin hab hc hsyst hSc hQc hfc N
  -- the bound of all words through order `m`, uniform in the cutoff
  obtain ⟨R, hR, hEnergy⟩ := exists_shifted_projected_word_bound_of_coefficient_jets
    A Q S A' (fun t => f t []) (F := F) (J := J) (by omega : 1 ≤ m) hab hc hC hT hAt hTimeBound
    hfc hsym hcoer hcoef hder
  have hword (N : ℕ) (t : ℝ) (ht : t ∈ Icc a b) : shiftedProjectedWordNorm J m (u N t) ≤ R := by
    apply hEnergy N (u N) (v N) (hdu N) _ _ _ t ht
    · intro r hr
      change (Trial N).orthogonalProjectionOnto (A r [] (v N r)) +
        (∑ j, (Trial N).orthogonalProjectionOnto (S r j [] (D N J j (u N r)))) =
        (Trial N).orthogonalProjectionOnto (Q r [] (u N r)) +
          (Trial N).orthogonalProjectionOnto (f r [])
      rw [← map_sum, he N r hr, ← map_add, ← map_add]
      congr 1
      exact sub_add_cancel _ _
    · intro w _
      rw [hinit N, map_zero, norm_zero]
      exact hF
    · intro r hr w hw
      exact (norm_shifted_projected_word_le_of_has_word
        (shiftedCloseGraph_has_word_of_jet (f r) (hForcingDeriv r hr) w hw) N).trans
          (hForcing r hr w hw)
  -- a common Lipschitz bound in the evolution variable
  let K : ℝ := C * R + F + ∑ _j : Letter, C * R
  have hK : 0 ≤ K := by
    have : 0 ≤ ∑ _j : Letter, C * R := Finset.sum_nonneg fun _ _ => mul_nonneg hC hR
    have := mul_nonneg hC hR
    dsimp only [K]
    linarith
  let Lip : ℝ≥0 := ⟨K / c, div_nonneg hK hc.le⟩
  have hLip (N : ℕ) : LipschitzOnWith Lip (fun t => (u N t : H)) (Icc a b) := by
    have hd (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt (fun s => (u N s : H)) (v N t : H) t :=
      (Trial N).subtypeL.hasFDerivAt.comp_hasDerivAt t (hdu N t ht)
    apply (convex_Icc a b).lipschitzOnWith_of_nnNorm_deriv_le
    · exact fun t ht => (hd t ht).differentiableAt
    · intro t ht
      rw [(hd t ht).deriv]
      change ‖v N t‖ ≤ K / c
      apply (le_div_iff₀ hc).mpr
      rw [mul_comm]
      apply (mul_norm_le_graphGalerkinCompression (Trial N) (A t [])
        (fun x => hcoer t ht x) (v N t)).trans
      change ‖(Trial N).orthogonalProjectionOnto (A t [] (v N t))‖ ≤ K
      rw [he N t ht]
      apply ((Trial N).norm_orthogonalProjectionOnto_apply_le _).trans
      have h₀ := hcoef t ht [] (by simp)
      refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · exact ((Q t []).le_of_opNorm_le h₀.2.1 _).trans (mul_le_mul_of_nonneg_left
          ((norm_le_shiftedProjectedWordNorm J m _).trans (hword N t ht)) hC)
      · exact hForcing t ht [] (by simp)
      · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        exact ((S t j []).le_of_opNorm_le (h₀.2.2 j) _).trans (mul_le_mul_of_nonneg_left
          ((norm_shifted_projected_word_le_word_norm (w := [j]) (by simp; omega) (u N t)).trans
            (hword N t ht)) hC)
  obtain ⟨φ, hφ, U, hU⟩ := exists_subseq_finiteAcoustic_section_limit hab (by omega : 1 ≤ m)
    hJ hR u hword hLip
  obtain ⟨V, d, hs, h₀⟩ := exists_shiftedLinear_solution_of_galerkin_limits hab hc hJ hsyst hSc
    hQc hfc hφ.tendsto_atTop (fun n => u (φ n)) (fun n => v (φ n)) U hU (fun n => hinit (φ n))
    (fun n => hdu (φ n)) (fun n => he (φ n)) hR
    (fun n t ht => (shiftedCloseGraph_wordNorm_mono hm J _).trans (hword (φ n) t ht))
  obtain ⟨W, _, hWc, hWb, hW⟩ := exists_finiteAcoustic_strong_word_limits hJ hR
    (fun n => u (φ n)) U hU
    (fun n t ht => (hdu (φ n) t ht).continuousAt.continuousWithinAt) (fun n => hword (φ n))
  have hWU : EqOn (W []) U (Icc a b) := fun t ht => Eq.symm (hW [] (by simp; omega) t ht)
  have hstep (i : Letter) (w : List Letter) (hw : (i :: w).length < m) (t : ℝ)
      (ht : t ∈ Icc a b) : HasShiftedAcousticTangentialDeriv J i (W w t) (W (i :: w) t) := by
    obtain ⟨y, hy, hd⟩ := hW (i :: w) hw t ht
    rwa [shiftedCloseGraph_word_unique hy
      (hW w (by simp only [List.length_cons] at hw; omega) t ht)] at hd
  refine ⟨R, V, W, hR, (hWU ⟨le_rfl, hab⟩).trans h₀, hWc, hWb, hstep, fun t ht => ⟨?_, ?_⟩⟩
  · exact (hs.hasDerivWithinAt t ht).congr hWU (hWU ht)
  · have hd (j : Letter) : W [j] t = d j t := by
      have h := hstep j [] (by simp; omega) t ht
      rw [hWU ht] at h
      exact HasDerivAt.unique h (hs.tangential t ht j)
    simp only [hd, hWU ht]
    exact hs.equation t ht

end NLW
