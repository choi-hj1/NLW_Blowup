module

public import NLW.Statement
public import Mathlib.Analysis.Normed.Module.Basic
import NLW.Cauchy.Parameter
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Smoothness of a compact-cone fixed-point family -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

/-- The derivative in the fixed-point variable is bounded by the time squared
times the operator norm and the derivative bound for the power. -/
theorem norm_fderiv_cone_map_le {E : Type*} [NormedCommRing E] [NormedAlgebra ℝ E]
    (D : E →L[ℝ] E) (p : ℕ) (t : ℝ) (g u : E) {M : ℝ} (hu : ‖u‖ ≤ M) :
    ‖fderiv ℝ (fun z : E => g - t ^ 2 • D (z ^ p)) u‖ ≤
      t ^ 2 * ‖D‖ * (p : ℝ) * M ^ (p - 1) := by
  have hM : 0 ≤ M := (norm_nonneg u).trans hu
  let L : E →L[ℝ] E := (p • u ^ (p - 1)) • ContinuousLinearMap.id ℝ E
  have hpow : HasFDerivAt (fun z : E => z ^ p) L u := hasFDerivAt_pow p
  have hd : HasFDerivAt (fun z : E => g - t ^ 2 • D (z ^ p)) (-(t ^ 2 • D.comp L)) u :=
    (((D.hasFDerivAt.comp u hpow).const_smul (t ^ 2)).const_sub g)
  rw [hd.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  have hprod : ‖u ^ (p - 1) * z‖ ≤ M ^ (p - 1) * ‖z‖ := by
    by_cases h : p - 1 = 0
    · simp only [h, pow_zero, one_mul, le_refl]
    · have hpos : 0 < p - 1 := Nat.pos_of_ne_zero h
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        ((norm_pow_le' u hpos).trans (pow_le_pow_left₀ (norm_nonneg u) hu _)) (norm_nonneg z))
  have hnsmul : ‖(p • u ^ (p - 1)) * z‖ ≤ (p : ℝ) * (M ^ (p - 1) * ‖z‖) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ p, Algebra.smul_mul_assoc, norm_smul, Real.norm_natCast]
    exact mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg p)
  change ‖-(t ^ 2 • D ((p • u ^ (p - 1)) * z))‖ ≤ _
  rw [norm_neg, norm_smul, Real.norm_of_nonneg (sq_nonneg t)]
  calc
    _ ≤ t ^ 2 * (‖D‖ * ((p : ℝ) * (M ^ (p - 1) * ‖z‖))) :=
      mul_le_mul_of_nonneg_left (D.le_opNorm_of_le hnsmul) (sq_nonneg t)
    _ = _ := by ring

/-- A uniformly bounded continuous branch of the compact-cone equation is jointly
smooth on a smaller open time slab about zero. -/
theorem contDiffOn_cone_fixedPoint {E : Type*}
    [NormedCommRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
    (D : E →L[ℝ] E) (p : ℕ) {g u : ℝ × Space → E} {M b : ℝ}
    (hg : ContDiff ℝ ∞ g) (hu : Continuous u) (hM : 0 ≤ M) (hbound : ∀ q, ‖u q‖ ≤ M)
    (hb : 0 < b) (heq : ∀ q : ℝ × Space, |q.1| < b → u q = g q - q.1 ^ 2 • D (u q ^ p)) :
    ∃ d : ℝ, 0 < d ∧ d ≤ b ∧ ContDiffOn ℝ ∞ u (Ioo (-d) d ×ˢ univ) := by
  let K := ‖D‖ * (p : ℝ) * M ^ (p - 1)
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (norm_nonneg _) (Nat.cast_nonneg p)) (pow_nonneg hM _)
  obtain ⟨ε, hε, hsmall⟩ := exists_pos_mul_lt zero_lt_one K
  let d := min b (min 1 ε)
  have hd : 0 < d := lt_min hb (lt_min zero_lt_one hε)
  have hdb : d ≤ b := min_le_left _ _
  have hd1 : d ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hdε : d ≤ ε := (min_le_right _ _).trans (min_le_right _ _)
  let G := fun q : (ℝ × Space) × E => g q.1 - q.1.1 ^ 2 • D (q.2 ^ p)
  have htime : ContDiff ℝ ∞ (fun q : (ℝ × Space) × E => q.1.1) :=
    contDiff_fst.comp contDiff_fst
  have hpow : ContDiff ℝ ∞ (fun q : (ℝ × Space) × E => q.2 ^ p) := contDiff_snd.pow p
  have hG : ContDiff ℝ ∞ G :=
    (hg.comp contDiff_fst).sub ((htime.pow 2).smul (D.contDiff.comp hpow))
  refine ⟨d, hd, hdb, fun q hq => ?_⟩
  have habs : |q.1| < d := abs_lt.mpr hq.1
  have hsquare : q.1 ^ 2 ≤ ε := calc
    _ = |q.1| ^ 2 := (sq_abs q.1).symm
    _ = |q.1| * |q.1| := pow_two _
    _ ≤ |q.1| * 1 := mul_le_mul_of_nonneg_left (habs.le.trans hd1) (abs_nonneg _)
    _ = |q.1| := mul_one _
    _ ≤ ε := habs.le.trans hdε
  have hnormLe := norm_fderiv_cone_map_le D p q.1 (g q) (u q) (hbound q)
  have hnormSmall : q.1 ^ 2 * ‖D‖ * (p : ℝ) * M ^ (p - 1) < 1 := calc
    _ = K * q.1 ^ 2 := by dsimp only [K]; ring
    _ ≤ K * ε := mul_le_mul_of_nonneg_left hsquare hK
    _ < 1 := hsmall
  have hnorm : ‖fderiv ℝ (fun z => G (q, z)) (u q)‖ < 1 := hnormLe.trans_lt hnormSmall
  have hopen : IsOpen (Ioo (-d) d ×ˢ (univ : Set Space)) := isOpen_Ioo.prod isOpen_univ
  have hfixed : ∀ᶠ y in 𝓝 q, u y = G (y, u y) :=
    mem_of_superset (hopen.mem_nhds hq) fun y hy => heq y ((abs_lt.mpr hy.1).trans_le hdb)
  have hlocal : ContDiffAt ℝ ∞ u q :=
    contDiffAt_fixedPoint_of_norm_fderiv_lt_one hu.continuousAt hG.contDiffAt hfixed hnorm
  exact hlocal.contDiffWithinAt

end NLW

end
