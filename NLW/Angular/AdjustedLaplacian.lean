module

public import NLW.Angular.AdjustedEquation
public import NLW.Angular.HeatTheorem
public import NLW.Angular.InverseWords

import NLW.Angular.AdjustedDecay
import NLW.Angular.LaplaceWordCommute
import NLW.Angular.MixedLaplacian
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Forward decay of the normalized Laplacian of the adjusted heat solution -/

public section

open Function Set
open scoped BigOperators ContDiff

namespace NLW

/-- On a sphere function with a smooth ambient extension, the intrinsic
Laplacian commutes with every scaled angular word. -/
theorem scaledSphereWord_sphereLaplacian (J : ℝ) (w : List (Fin 3 × Fin 3))
    {u : UnitSphere → ℝ} {U : Space → ℝ} (hU : ContDiff ℝ ∞ U)
    (hext : ∀ z : UnitSphere, U (z : Space) = u z) (y : UnitSphere) :
    scaledSphereWord J w (sphereLaplacian u) y = sphereLaplacian (scaledSphereWord J w u) y := by
  rw [← funext hext, funext (sphereLaplacian_restrict hU),
    scaledSphereWord_restrict J w (contDiff_sphericalLaplaceAt hU),
    scaledSphereWord_restrict J w hU,
    sphereLaplacian_restrict (contDiff_scaledAngularWord J w hU)]
  exact (sphericalLaplaceAt_scaledAngularWord J w hU y).symm

private theorem heatSourceDecay_enlarge {A B a b : ℝ} {f : ℝ → Space → ℝ}
    (h : HasHeatSourceDecay A a b f) (hle : A ≤ B) : HasHeatSourceDecay B a b f := by
  intro t ht z
  have hbound := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ ((1 + t / b) ^ 2)⁻¹)
  exact ⟨(h t ht z).1.trans hbound, (h t ht z).2.trans hbound⟩

private theorem adjustedEquation_of_unscaled_word_decay
    {J D₁ a x : ℝ} {f : ℝ → Space → ℝ} {F : Space → ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f)) (hF : ContDiff ℝ ∞ F)
    (ha : 0 ≤ a) (hb : 1 ≤ D₁ ^ 2) (hx : a ≤ x)
    (hdec : ∀ v, ∃ A, 0 ≤ A ∧ HasHeatSourceDecay A a (D₁ ^ 2)
      (fun t => scaledAngularWord 1 v (f t))) (y : UnitSphere) :
    HasDerivWithinAt (fun t => angularHeatAdjusted J D₁ a f F (fun _ => 0) t y)
      (f x (y : Space) + (1 / (2 * J)) ^ 2 *
        sphereLaplacian (angularHeatAdjusted J D₁ a f F (fun _ => 0) x) y) (Ici a) x := by
  obtain ⟨A, hA, h₀⟩ := hdec []
  choose B hB h₁ using fun ij : Fin 3 × Fin 3 => hdec [ij]
  choose D hD h₂ using fun ij : Fin 3 × Fin 3 => hdec [ij, ij]
  let K := A + (∑ ij, B ij) + ∑ ij, D ij
  have hsumB : 0 ≤ ∑ ij, B ij := Finset.sum_nonneg fun ij _ => hB ij
  have hsumD : 0 ≤ ∑ ij, D ij := Finset.sum_nonneg fun ij _ => hD ij
  have hK : 0 ≤ K := add_nonneg (add_nonneg hA hsumB) hsumD
  have hAK : A ≤ K := (le_add_of_nonneg_right hsumB).trans (le_add_of_nonneg_right hsumD)
  have hBK (ij : Fin 3 × Fin 3) : B ij ≤ K :=
    (Finset.single_le_sum (fun p _ => hB p) (Finset.mem_univ ij)).trans
      ((le_add_of_nonneg_left hA).trans (le_add_of_nonneg_right hsumD))
  have hDK (ij : Fin 3 × Fin 3) : D ij ≤ K :=
    (Finset.single_le_sum (fun p _ => hD p) (Finset.mem_univ ij)).trans
      (le_add_of_nonneg_left (add_nonneg hA hsumB))
  refine hasDerivWithinAt_angularHeatAdjusted_eq_sphereLaplacian hf hF contDiff_const hK ha hb hx
    (heatSourceDecay_enlarge h₀ hAK) (fun i j => ?_) (fun i j => ?_) y
  · simpa only [scaledAngularWord, inv_one, one_mul] using heatSourceDecay_enlarge (h₁ (i, j)) (hBK (i, j))
  · simpa only [scaledAngularWord, inv_one, one_mul] using heatSourceDecay_enlarge (h₂ (i, j)) (hDK (i, j))

/-- Each scaled angular word of the adjusted solution satisfies the forced
heat equation with the intrinsic Laplacian on the closed forward half-line. -/
theorem hasDerivWithinAt_scaledSphereWord_angularHeatAdjusted_eq_sphereLaplacian
    {J D₁ a c x : ℝ} {f : ℝ → Space → ℝ} {F Uₐ : Space → ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f)) (hF : ContDiff ℝ ∞ F) (hUₐ : ContDiff ℝ ∞ Uₐ)
    (hJ : 0 < J) (ha : 0 ≤ a) (hb : 1 ≤ D₁ ^ 2) (hc : 0 < c) (hcb : c ≤ D₁ ^ 2)
    (hdec : HasScaledSphereSourceDecay J a c f) (hx : a ≤ x)
    (w : List (Fin 3 × Fin 3)) (y : UnitSphere) :
    HasDerivWithinAt (fun t => scaledSphereWord J w (angularHeatAdjusted J D₁ a f F Uₐ t) y)
      (scaledAngularWord J w (f x) (y : Space) + (1 / (2 * J)) ^ 2 *
        sphereLaplacian (scaledSphereWord J w (angularHeatAdjusted J D₁ a f F Uₐ x)) y) (Ici a) x := by
  let g := fun t => scaledAngularWord J w (f t)
  let G := fun z => F z - (J ^ 2)⁻¹ * sphericalLaplaceAt Uₐ z
  have hg := contDiff_uncurry_scaledAngularWord J w hf
  have hG : ContDiff ℝ ∞ G := hF.sub (contDiff_const.mul (contDiff_sphericalLaplaceAt hUₐ))
  have hdecg : HasScaledSphereSourceDecay J a c g := by
    intro v j
    obtain ⟨M, hM, hbound⟩ := hdec (v ++ w) j
    refine ⟨M, hM, fun t ht z => ?_⟩
    have hslice : ContDiff ℝ ∞ (f t) := hf.comp (contDiff_const.prodMk contDiff_id)
    rw [scaledSphereWord_restrict J v (contDiff_scaledAngularWord J w hslice)]
    simpa only [scaledSphereWord_restrict J (v ++ w) hslice, scaledAngularWord_append] using hbound t ht z
  have htime := adjustedEquation_of_unscaled_word_decay (J := J) (D₁ := D₁)
    hg (contDiff_scaledAngularWord J w hG) ha hb hx
    (hdecg.exists_heatSourceDecay_one hg hJ ha hc hcb) y
  have hword (t : ℝ) (ht : a ≤ t) :
      scaledSphereWord J w (angularHeatAdjusted J D₁ a f F Uₐ t) =
        angularHeatAdjusted J D₁ a g (scaledAngularWord J w G) (fun _ => 0) t := by
    have hzero (z : Space) : sphericalLaplaceAt (fun _ => 0) z = 0 := by
      simp [sphericalLaplaceAt]
    calc
      _ = (fun y => angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a g t y +
          angularHeatTraceAdjustment (1 / (2 * J)) (D₁ ^ 2) a (scaledAngularWord J w G) t y) :=
        scaledSphereWord_angularHeatAdjusted hf hF hUₐ hJ ha hb ht
          (hdec.exists_heatSourceDecay hf hJ ha hc hcb) w
      _ = angularHeatAdjusted J D₁ a g (scaledAngularWord J w G) (fun _ => 0) t := by
        change _ = (fun y => angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a g t y +
          angularHeatTraceAdjustment (1 / (2 * J)) (D₁ ^ 2) a
            (fun z => scaledAngularWord J w G z - (J ^ 2)⁻¹ * sphericalLaplaceAt (fun _ => 0) z) t y)
        simp only [hzero, mul_zero, sub_zero]
  rw [hword x hx]
  exact htime.congr (fun t ht => congrFun (hword t ht) y) (congrFun (hword x hx) y)

/-- The normalized Laplacian of each adjusted heat word decays at the cutoff
time scale with a constant independent of the radius, cutoff scale, and word.
A smooth ambient extension is needed only at the time of evaluation. -/
theorem exists_angularHeatAdjusted_word_laplacian_decay (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {J D₁ a M : ℝ} {f : ℝ → Space → ℝ} {F Uₐ : Space → ℝ},
        ContDiff ℝ ∞ (uncurry f) → ContDiff ℝ ∞ F → ContDiff ℝ ∞ Uₐ →
        0 < J → 0 ≤ a → a ≤ 1 → 1 ≤ D₁ ^ 2 → 0 ≤ M →
        HasScaledSphereSourceDecay J a 1 f →
        (∀ z : UnitSphere, Uₐ (z : Space) =
          angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a f a z) →
        ∀ w : List (Fin 3 × Fin 3),
          (∀ z : UnitSphere, |scaledAngularWord J w F (z : Space)| ≤ M) →
          (∀ v : List (Fin 3 × Fin 3), v.length ≤ w.length + 2 → ∀ t ≥ a, ∀ z : UnitSphere,
            |scaledAngularWord J v (f t) (z : Space)| ≤ M * ((1 + t) ^ (j + 2))⁻¹) →
          ∀ x ≥ a,
            (∃ U : Space → ℝ, ContDiff ℝ ∞ U ∧
              ∀ z : UnitSphere, U (z : Space) = angularHeatAdjusted J D₁ a f F Uₐ x z) →
            ∀ y : UnitSphere, |scaledSphereWord J w (fun z =>
              (J ^ 2)⁻¹ * sphereLaplacian (angularHeatAdjusted J D₁ a f F Uₐ x) z) y| ≤
                C * M * ((1 + x / (D₁ ^ 2)) ^ j)⁻¹ := by
  obtain ⟨C, hC, hdecay⟩ := exists_angularHeatAdjusted_word_decay j
  refine ⟨4 * (C + 1), by positivity, ?_⟩
  intro J D₁ a M f F Uₐ hf hF hUₐ hJ ha ha₁ hb hM hdec hext w hFword hwords x hx hExtend y
  obtain ⟨U, hU, hrestrict⟩ := hExtend
  obtain ⟨d, hd, hdbound⟩ :=
    (hdecay hf hF hUₐ hJ ha ha₁ hb hM hdec hext w hFword hwords x hx y).2
  have hpde := hasDerivWithinAt_scaledSphereWord_angularHeatAdjusted_eq_sphereLaplacian
    hf hF hUₐ hJ ha hb zero_lt_one hb hdec hx w y
  have hUnique := uniqueDiffOn_Ici a x hx
  have heq := (hd.derivWithin hUnique).symm.trans (hpde.derivWithin hUnique)
  have hcoef : (J ^ 2)⁻¹ = 4 * (1 / (2 * J)) ^ 2 := by ring
  have hLap : (J ^ 2)⁻¹ * sphereLaplacian
      (scaledSphereWord J w (angularHeatAdjusted J D₁ a f F Uₐ x)) y =
        4 * (d - scaledAngularWord J w (f x) (y : Space)) := by
    rw [heq, hcoef]
    ring
  have hbase : 1 ≤ 1 + x / (D₁ ^ 2) :=
    le_add_of_nonneg_right (div_nonneg (ha.trans hx) (zero_le_one.trans hb))
  have hbase' : 1 + x / (D₁ ^ 2) ≤ 1 + x :=
    add_le_add_right (div_le_self (ha.trans hx) hb) 1
  have hsource : |scaledAngularWord J w (f x) (y : Space)| ≤
      M * ((1 + x / (D₁ ^ 2)) ^ j)⁻¹ := by
    apply (hwords w (Nat.le_add_right _ _) x hx y).trans
    refine mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos (zero_lt_one.trans_le hbase) _) ?_) hM
    exact (pow_le_pow_left₀ (zero_le_one.trans hbase) hbase' j).trans
      (pow_le_pow_right₀ (hbase.trans hbase') (Nat.le_add_right _ _))
  simp only [scaledSphereWord_const_mul, scaledSphereWord_sphereLaplacian J w hU hrestrict y,
    hLap, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 4 by positivity)]
  calc
    _ ≤ 4 * (|d| + |scaledAngularWord J w (f x) (y : Space)|) :=
      mul_le_mul_of_nonneg_left (by
        simpa only [sub_zero, zero_sub, abs_neg] using
          abs_sub_le d 0 (scaledAngularWord J w (f x) (y : Space))) (by positivity)
    _ ≤ 4 * (C * M * ((1 + x / (D₁ ^ 2)) ^ j)⁻¹ + M * ((1 + x / (D₁ ^ 2)) ^ j)⁻¹) :=
      mul_le_mul_of_nonneg_left (add_le_add hdbound hsource) (by positivity)
    _ = _ := by ring

end NLW
