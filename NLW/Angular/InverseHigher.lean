module

public import NLW.Angular.HeatTheorem
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import NLW.Angular.SourceTime
import NLW.Angular.TraceHigher
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Higher mixed derivatives of the inhomogeneous spherical heat inverse -/

public section

open Function Set
open scoped BigOperators ContDiff

namespace NLW

/-- Qualitative source decay is preserved by taking any number of spherical
Laplacians of an ambient scaled angular word. -/
theorem HasScaledSphereSourceDecay.exists_heatSourceDecay_laplaceIterate
    {f : ℝ → Space → ℝ} {J a b c : ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f)) (hdec : HasScaledSphereSourceDecay J a c f)
    (hJ : 0 < J) (ha : 0 ≤ a) (hc : 0 < c) (hcb : c ≤ b)
    (k : ℕ) (w : List (Fin 3 × Fin 3)) :
    ∃ A, 0 ≤ A ∧ HasHeatSourceDecay A a b
      (heatSourceLaplaceIterate k (fun t => scaledAngularWord J w (f t))) := by
  have hword (v : List (Fin 3 × Fin 3)) :
      ∃ A : ℝ, 0 ≤ A ∧ ∀ t ≥ a, ∀ z : UnitSphere,
        |scaledAngularWord J v (f t) (z : Space)| ≤ A * ((1 + t / b) ^ 2)⁻¹ := by
    obtain ⟨A, hA, hv⟩ := hdec.exists_heatSourceDecay hf hJ ha hc hcb v
    exact ⟨A, hA, fun t ht z => (hv t ht z).1⟩
  have hslice (t : ℝ) : ContDiff ℝ ∞ (f t) :=
    hf.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨A, hA, hval⟩ :=
    exists_bound_iterate_sphericalLaplaceAt_scaledAngularWord hslice hJ hword k w
  obtain ⟨B, hB, hlap⟩ :=
    exists_bound_iterate_sphericalLaplaceAt_scaledAngularWord hslice hJ hword (6 + k) w
  refine ⟨max A B, hA.trans (le_max_left _ _), fun t ht z => ⟨?_, ?_⟩⟩
  · exact (hval t ht z).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · simpa only [heatSourceLaplaceIterate, iterate_add_apply] using
      (hlap t ht z).trans (mul_le_mul_of_nonneg_right (le_max_right A B)
        (by positivity : 0 ≤ ((1 + t / b) ^ 2)⁻¹))

private theorem inverse_time_weight_le {b c x : ℝ}
    (hc : 0 < c) (hcb : c ≤ b) (hx : 0 ≤ x) (j : ℕ) :
    ((1 + x / c) ^ (j + 2))⁻¹ ≤ ((1 + x / b) ^ j)⁻¹ := by
  have hb₀ : 0 < 1 + x / b :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hx (hc.le.trans hcb))
  have hbc : 1 + x / b ≤ 1 + x / c :=
    add_le_add_right (div_le_div_of_nonneg_left hx hc hcb) 1
  have hc₁ : 1 ≤ 1 + x / c := le_add_of_nonneg_right (div_nonneg hx hc.le)
  apply inv_anti₀ (pow_pos hb₀ _)
  rw [pow_add]
  exact (pow_le_pow_left₀ hb₀.le hbc j).trans
    (le_mul_of_one_le_right (pow_nonneg (hb₀.le.trans hbc) j) (one_le_pow₀ hc₁))

/-- A time derivative of order `n` of a scaled word of the heat inverse
decays on scale `b`. The only quantitative source bounds involve time orders
at most `n` and word lengths at most `w.length + 2 * n`. The estimate holds
also at the initial time, with derivatives taken within the closed half-line. -/
theorem exists_abs_iteratedDerivWithin_scaledSphereWord_angularHeatInverse_le
    (n j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : ℝ → Space → ℝ} {J a b c x M : ℝ},
      ContDiff ℝ ∞ (uncurry f) → 0 < J → 0 ≤ a → 1 ≤ c → c ≤ b →
      HasScaledSphereSourceDecay J a c f → a ≤ x →
      ∀ w : List (Fin 3 × Fin 3),
        (∀ m ≤ n, ∀ v : List (Fin 3 × Fin 3), v.length ≤ w.length + 2 * n →
          ∀ t ≥ a, ∀ z : UnitSphere,
            |iteratedDerivWithin m
              (fun s => scaledSphereWord J v (fun p => f s (p : Space)) z) (Ici a) t| ≤
              M * ((1 + t / c) ^ (j + 2))⁻¹) →
        ∀ y : UnitSphere,
          |iteratedDerivWithin n
            (fun t => scaledSphereWord J w (angularHeatInverse (1 / (2 * J)) b a f t) y)
            (Ici a) x| ≤ C * M * c * ((1 + x / b) ^ j)⁻¹ := by
  obtain ⟨K, hK, hbound⟩ := exists_abs_iteratedDerivWithin_angularHeatInverse_le j
  refine ⟨(∑ k ∈ Finset.range n, (9 / 8 : ℝ) ^ k) + K * (9 / 8 : ℝ) ^ n,
    add_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (by positivity), ?_⟩
  intro f J a b c x M hf hJ ha hc hcb hdec hx w hsize y
  have hc₀ : 0 < c := zero_lt_one.trans_le hc
  have hb : 1 ≤ b := hc.trans hcb
  have hM : 0 ≤ M :=
    nonneg_of_mul_nonneg_left
      ((abs_nonneg _).trans (hsize 0 (Nat.zero_le n) w (by omega) x hx y))
      (by have hx₀ := ha.trans hx; positivity)
  let r : ℝ := 1 / (2 * J)
  have hr : 0 < r := by dsimp [r]; positivity
  let g : ℝ → Space → ℝ := fun t => scaledAngularWord J w (f t)
  have hg : ContDiff ℝ ∞ (uncurry g) := contDiff_uncurry_scaledAngularWord J w hf
  have hwordDecay := hdec.exists_heatSourceDecay hf hJ ha hc₀ hcb
  have heq : EqOn (fun t => scaledSphereWord J w (angularHeatInverse r b a f t) y)
      (fun t => angularHeatInverse r b a g t y) (Ici a) :=
    fun t ht => congrFun (scaledSphereWord_angularHeatInverse hf hJ ha hb ht hwordDecay w) y
  change |iteratedDerivWithin n
    (fun t => scaledSphereWord J w (angularHeatInverse r b a f t) y) (Ici a) x| ≤ _
  rw [iteratedDerivWithin_congr heq hx]
  have hsmooth (k : ℕ) : ContDiff ℝ ∞ (uncurry (heatSourceLaplaceIterate k g)) :=
    contDiff_uncurry_iterate_sphericalLaplaceAt hg k
  choose A hA hAg using
    fun k => hdec.exists_heatSourceDecay_laplaceIterate hf hJ ha hc₀ hcb k w
  let D (k : ℕ) : ℝ := (J ^ 2) ^ k * (9 / 2 : ℝ) ^ k * M
  have hsizeLap (k m : ℕ) (hk : k ≤ n) (hm : m ≤ n) (t : ℝ) (ht : a ≤ t) (z : UnitSphere) :
      |iteratedDerivWithin m (fun s => heatSourceLaplaceIterate k g s (z : Space))
        (Ici a) t| ≤ D k * ((1 + t / c) ^ (j + 2))⁻¹ := by
    have hcomm (v : List (Fin 3 × Fin 3)) (p : UnitSphere) :
        iteratedDerivWithin m
            (fun s => scaledSphereWord J v (fun q => f s (q : Space)) p) (Ici a) t =
          scaledAngularWord J v (fun q => iteratedDeriv m (fun s => f s q) t) (p : Space) := by
      have heqAmbient : (fun s => scaledSphereWord J v (fun q => f s (q : Space)) p) =
          (fun s => scaledAngularWord J v (f s) (p : Space)) :=
        funext fun s => congrFun (scaledSphereWord_restrict J v
          (show ContDiff ℝ ∞ (f s) from hf.comp (contDiff_const.prodMk contDiff_id))) p
      have hcurve : ContDiff ℝ ∞ (fun s => scaledAngularWord J v (f s) (p : Space)) :=
        (contDiff_uncurry_scaledAngularWord J v hf).comp (contDiff_id.prodMk contDiff_const)
      rw [heqAmbient, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici a)
        (hcurve.contDiffAt.of_le (by simp)) ht, iteratedDeriv_scaledAngularWord hf]
    let F : Space → ℝ := fun q => iteratedDeriv m (fun s => f s q) t
    have hF : ContDiff ℝ ∞ F :=
      (contDiff_uncurry_iteratedDeriv_time hf m).comp (contDiff_const.prodMk contDiff_id)
    have hcurve : ContDiff ℝ ∞ (fun s => heatSourceLaplaceIterate k g s (z : Space)) :=
      (hsmooth k).comp (contDiff_id.prodMk contDiff_const)
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici a)
      (hcurve.contDiffAt.of_le (by simp)) ht]
    change |iteratedDeriv m (fun s => (sphericalLaplaceAt^[k]) (g s) (z : Space)) t| ≤ _
    rw [iteratedDeriv_iterate_sphericalLaplaceAt hg]
    change |(sphericalLaplaceAt^[k]) (fun q => iteratedDeriv m
      (fun s => scaledAngularWord J w (f s) q) t) (z : Space)| ≤ _
    simp_rw [iteratedDeriv_scaledAngularWord hf]
    have hnorm := abs_inv_sq_pow_mul_iterate_sphericalLaplaceAt_scaledAngularWord_le
      hJ hF k w z (fun v hv => by
        rw [← hcomm v z]
        exact hsize m hm v (by omega) t ht z)
    rw [inv_pow, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((J ^ 2) ^ k)⁻¹),
      ← div_eq_inv_mul, div_le_iff₀ (by positivity : 0 < (J ^ 2) ^ k)] at hnorm
    exact hnorm.trans_eq (by dsimp [D]; ring)
  have hjet (k : ℕ) (hk : k < n) :
      |iteratedDerivWithin (n - 1 - k) (fun t => heatSourceLaplaceIterate k g t (y : Space))
        (Ici a) x| ≤ D k * ((1 + x / b) ^ j)⁻¹ :=
    (hsizeLap k _ hk.le (by omega) x hx y).trans
      (mul_le_mul_of_nonneg_left (inverse_time_weight_le hc₀ hcb (ha.trans hx) j)
        (by dsimp [D]; positivity))
  have htop (t : ℝ) (ht : a ≤ t) (z : UnitSphere) :
      |heatSourceLaplaceIterate n g t (z : Space)| ≤ D n * ((1 + t / c) ^ (j + 2))⁻¹ := by
    simpa only [iteratedDerivWithin_zero] using hsizeLap n 0 le_rfl (Nat.zero_le n) t ht z
  have hscale : r ^ 2 * J ^ 2 * (9 / 2) = 9 / 8 := by
    dsimp [r]
    field_simp [hJ.ne']
    ring
  have hcancel (k : ℕ) : (r ^ 2) ^ k * D k = (9 / 8 : ℝ) ^ k * M := by
    calc
      _ = (r ^ 2 * J ^ 2 * (9 / 2)) ^ k * M := by dsimp [D]; rw [mul_pow, mul_pow]; ring
      _ = _ := by rw [hscale]
  refine (hbound (M := D) hr hb hc₀ hcb ha hx hsmooth hA hAg n y hjet htop).trans ?_
  have hsum :
      (∑ k ∈ Finset.range n, (r ^ 2) ^ k * D k) =
        (∑ k ∈ Finset.range n, (9 / 8 : ℝ) ^ k) * M := by
    simp_rw [hcancel, Finset.sum_mul]
  rw [hsum, mul_assoc K ((r ^ 2) ^ n) (D n), hcancel]
  have hS : 0 ≤ ∑ k ∈ Finset.range n, (9 / 8 : ℝ) ^ k :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hx₀ := ha.trans hx
  have hb₀ := zero_lt_one.trans_le hb
  calc
    _ ≤ (((∑ k ∈ Finset.range n, (9 / 8 : ℝ) ^ k) * M) * c +
        K * ((9 / 8 : ℝ) ^ n * M) * c) * ((1 + x / b) ^ j)⁻¹ :=
      mul_le_mul_of_nonneg_right
        (add_le_add (le_mul_of_one_le_right (mul_nonneg hS hM) hc) le_rfl) (by positivity)
    _ = _ := by ring

end NLW
