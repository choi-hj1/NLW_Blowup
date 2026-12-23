module

public import NLW.Angular.AdjustedEquation
public import NLW.Angular.HeatTheorem
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import NLW.Angular.HeatExtensionBounds
import NLW.Angular.InverseHigher
import NLW.Angular.MixedLaplacian
import NLW.Angular.TraceHigher
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Positive time derivatives of the adjusted spherical heat solution -/

public section

open Function Set
open scoped ContDiff

namespace NLW

private theorem contDiffOn_time_scaledSphereWord_inverse
    {f : ℝ → Space → ℝ} {J a b : ℝ} (hf : ContDiff ℝ ∞ (uncurry f))
    (hJ : 0 < J) (ha : 0 ≤ a) (hb : 1 ≤ b) (hdec : HasScaledSphereSourceDecay J a 1 f)
    (w : List (Fin 3 × Fin 3)) (y : UnitSphere) :
    ContDiffOn ℝ ∞
      (fun t => scaledSphereWord J w (angularHeatInverse (1 / (2 * J)) b a f t) y) (Ici a) := by
  have hy : (y : Space) ≠ 0 :=
    norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp y.property).trans_ne one_ne_zero)
  have h := (contDiffOn_normalizedHeatWord hf hJ ha hb zero_lt_one hb hdec w).comp
    (contDiff_id.prodMk (contDiff_const (c := (y : Space)))).contDiffOn
    (show MapsTo (fun t : ℝ => (t, (y : Space))) (Ici a) (normalizedHeatDomain a) from
      fun t ht => ⟨ht, hy⟩)
  simpa only [comp_def, id_eq, uncurry_apply_pair, normalizedHeatWord, normalizedSphereWord,
    sphereNormalize_coe] using h

private theorem contDiffOn_time_scaledSphereWord_trace
    {G : Space → ℝ} {J r a b : ℝ} (hG : ContDiff ℝ ∞ G) (hb : 0 < b)
    (w : List (Fin 3 × Fin 3)) (y : UnitSphere) :
    ContDiffOn ℝ ∞
      (fun t => scaledSphereWord J w (angularHeatTraceAdjustment r b a G t) y) (Ici a) := by
  obtain ⟨V, hV, hVeq⟩ :=
    exists_contDiffOn_angularHeatTraceAdjustment_joint_extension (r := r) (a := a)
      (contDiff_scaledAngularWord J w hG) hb
  refine (hV.comp (contDiff_id.prodMk (contDiff_const (c := (y : Space)))).contDiffOn
    (fun t ht => ⟨ht, mem_univ (y : Space)⟩)).congr ?_
  intro t ht
  exact (congrFun (scaledSphereWord_angularHeatTraceAdjustment hG J hb ht w) y).trans
    (hVeq t ht y).symm

/-- Every positive time derivative of an adjusted heat word decays on scale
`D₁²` with a constant depending only on the time order and decay exponent.
The initial inverse representative enters only through its smoothness and
agreement on the sphere. Derivatives are taken within the closed half-line,
so the estimate includes the right-hand derivatives at the initial time. -/
theorem exists_abs_iteratedDerivWithin_succ_scaledSphereWord_angularHeatAdjusted_le
    (n j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {J D₁ a M : ℝ} {f : ℝ → Space → ℝ} {F Uₐ : Space → ℝ},
        ContDiff ℝ ∞ (uncurry f) → ContDiff ℝ ∞ F → ContDiff ℝ ∞ Uₐ →
        0 < J → 0 ≤ a → a ≤ 1 → 1 ≤ D₁ ^ 2 →
        HasScaledSphereSourceDecay J a 1 f →
        (∀ z : UnitSphere, Uₐ (z : Space) =
          angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a f a z) →
        ∀ w : List (Fin 3 × Fin 3),
          (∀ v : List (Fin 3 × Fin 3), v.length ≤ w.length + 2 * n → ∀ z : UnitSphere,
            |scaledAngularWord J v F (z : Space)| ≤ M) →
          (∀ m ≤ n + 1, ∀ v : List (Fin 3 × Fin 3), v.length ≤ w.length + 2 * (n + 1) →
            ∀ t ≥ a, ∀ z : UnitSphere,
              |iteratedDerivWithin m
                (fun s => scaledSphereWord J v (fun p => f s (p : Space)) z) (Ici a) t| ≤
                M * ((1 + t) ^ (j + 2))⁻¹) →
          ∀ x ≥ a, ∀ y : UnitSphere,
            |iteratedDerivWithin (n + 1)
              (fun t => scaledSphereWord J w (angularHeatAdjusted J D₁ a f F Uₐ t) y)
              (Ici a) x| ≤ C * M * ((1 + x / (D₁ ^ 2)) ^ j)⁻¹ := by
  obtain ⟨C₀, hC₀, hinitial⟩ := exists_abs_scaledSphereWord_heat_solution_le 0
  obtain ⟨C₁, hC₁, hinverse⟩ :=
    exists_abs_iteratedDerivWithin_scaledSphereWord_angularHeatInverse_le (n + 1) j
  obtain ⟨C₂, hC₂, htrace⟩ :=
    exists_abs_iteratedDerivWithin_succ_scaledSphereWord_angularHeatTraceAdjustment_le n j
  let B : ℝ := 1 + (9 / 2) * C₀
  refine ⟨C₁ + C₂ * B, by dsimp [B]; positivity, ?_⟩
  intro J D₁ a M f F Uₐ hf hF hUₐ hJ ha ha₁ hb hdec hbase w htarget hsource x hx y
  let r : ℝ := 1 / (2 * J)
  let b : ℝ := D₁ ^ 2
  let G : Space → ℝ := fun z => F z - (J ^ 2)⁻¹ * sphericalLaplaceAt Uₐ z
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hM : 0 ≤ M := (abs_nonneg _).trans (htarget w (Nat.le_add_right _ _) y)
  have hG : ContDiff ℝ ∞ G := hF.sub (contDiff_const.mul (contDiff_sphericalLaplaceAt hUₐ))
  have hUword (v : List (Fin 3 × Fin 3)) (hv : v.length ≤ w.length + 2 * (n + 1))
      (z : UnitSphere) : |scaledAngularWord J v Uₐ (z : Space)| ≤ C₀ * M := by
    have hs (t : ℝ) (ht : a ≤ t) (p : UnitSphere) :
        |scaledSphereWord J v (fun q => f t (q : Space)) p| ≤ M * ((1 + t / 1) ^ (0 + 2))⁻¹ := by
      rw [div_one, Nat.zero_add]
      have ht₁ : 1 ≤ 1 + t := le_add_of_nonneg_right (ha.trans ht)
      have hdecay := inv_anti₀ (pow_pos (zero_lt_one.trans_le ht₁) 2)
        (pow_le_pow_right₀ ht₁ (Nat.le_add_left 2 j))
      have hval : |scaledSphereWord J v (fun q => f t (q : Space)) p| ≤
          M * ((1 + t) ^ (j + 2))⁻¹ := by
        simpa only [iteratedDerivWithin_zero] using hsource 0 (Nat.zero_le _) v hv t ht p
      exact hval.trans (mul_le_mul_of_nonneg_left hdecay hM)
    have h := hinitial hf hJ ha hb zero_lt_one hb hdec le_rfl v hs z
    rw [← funext hbase, scaledSphereWord_restrict J v hUₐ] at h
    simpa only [pow_zero, inv_one, mul_one] using h
  have hGword (v : List (Fin 3 × Fin 3)) (hv : v.length ≤ w.length + 2 * n)
      (z : UnitSphere) : |scaledAngularWord J v G (z : Space)| ≤ B * M := by
    have hpair (ij : Fin 3 × Fin 3) :
        |scaledAngularWord J (v ++ [ij, ij]) Uₐ (z : Space)| ≤ C₀ * M := by
      apply hUword
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    refine (abs_scaledAngularWord_sub_inv_sq_mul_sphericalLaplaceAt_le hJ hF hUₐ v z hpair).trans ?_
    calc
      _ ≤ M + (9 / 2) * (C₀ * M) := add_le_add (htarget v hv z) le_rfl
      _ = B * M := by dsimp [B]; ring
  let U (t : ℝ) := scaledSphereWord J w (angularHeatInverse r b a f t) y
  let V (t : ℝ) := scaledSphereWord J w (angularHeatTraceAdjustment r b a G t) y
  have hsplit :
      EqOn (fun t => scaledSphereWord J w (angularHeatAdjusted J D₁ a f F Uₐ t) y)
        (U + V) (Ici a) := by
    intro t ht
    have hqual := hdec.exists_heatSourceDecay hf hJ ha zero_lt_one hb
    change scaledSphereWord J w (angularHeatAdjusted J D₁ a f F Uₐ t) y = U t + V t
    rw [scaledSphereWord_angularHeatAdjusted hf hF hUₐ hJ ha hb ht hqual w]
    simp only [U, V, scaledSphereWord_angularHeatInverse (r := r) (b := b) hf hJ ha hb ht hqual w,
      scaledSphereWord_angularHeatTraceAdjustment (r := r) hG J hb₀ ht w]
    rfl
  have hU : ContDiffOn ℝ ∞ U (Ici a) :=
    contDiffOn_time_scaledSphereWord_inverse hf hJ ha hb hdec w y
  have hV : ContDiffOn ℝ ∞ V (Ici a) :=
    contDiffOn_time_scaledSphereWord_trace hG hb₀ w y
  have hUbound : |iteratedDerivWithin (n + 1) U (Ici a) x| ≤
      C₁ * M * ((1 + x / b) ^ j)⁻¹ := by
    simpa only [div_one, mul_one] using
      hinverse hf hJ ha (le_refl (1 : ℝ)) hb hdec hx w
        (fun m hm v hv t ht z => by simpa only [div_one] using hsource m hm v hv t ht z) y
  have hVbound : |iteratedDerivWithin (n + 1) V (Ici a) x| ≤
      C₂ * (B * M) * ((1 + x / b) ^ j)⁻¹ :=
    htrace hJ ha ha₁ hb hx hG w hGword y
  rw [iteratedDerivWithin_congr hsplit hx, iteratedDerivWithin_add hx (uniqueDiffOn_Ici a)
    ((hU x hx).of_le (by simp)) ((hV x hx).of_le (by simp))]
  calc
    _ ≤ C₁ * M * ((1 + x / b) ^ j)⁻¹ + C₂ * (B * M) * ((1 + x / b) ^ j)⁻¹ :=
      (abs_add_le _ _).trans (add_le_add hUbound hVbound)
    _ = _ := by
      change _ = (C₁ + C₂ * B) * M * ((1 + x / b) ^ j)⁻¹
      ring

/-- A single smooth initial representative gives the positive time derivative
estimates simultaneously for every decay exponent, time order, and angular word. -/
theorem exists_angularHeatAdjusted_initial_extension_with_higher_decay :
    ∃ C : ℕ → ℕ → ℝ, (∀ n j, 0 ≤ C n j) ∧
      ∀ {J D₁ a : ℝ} {f : ℝ → Space → ℝ} {F : Space → ℝ},
        ContDiff ℝ ∞ (uncurry f) → ContDiff ℝ ∞ F →
        0 < J → 0 ≤ a → a ≤ 1 → 1 ≤ D₁ ^ 2 → HasScaledSphereSourceDecay J a 1 f →
        ∃ Uₐ : Space → ℝ, ContDiff ℝ ∞ Uₐ ∧
          (∀ z : UnitSphere, Uₐ (z : Space) =
            angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a f a z) ∧
          ∀ (n j : ℕ) (w : List (Fin 3 × Fin 3)) {M : ℝ},
            (∀ v : List (Fin 3 × Fin 3), v.length ≤ w.length + 2 * n → ∀ z : UnitSphere,
              |scaledAngularWord J v F (z : Space)| ≤ M) →
            (∀ m ≤ n + 1, ∀ v : List (Fin 3 × Fin 3), v.length ≤ w.length + 2 * (n + 1) →
              ∀ t ≥ a, ∀ z : UnitSphere,
                |iteratedDerivWithin m
                  (fun s => scaledSphereWord J v (fun p => f s (p : Space)) z) (Ici a) t| ≤
                  M * ((1 + t) ^ (j + 2))⁻¹) →
            ∀ x ≥ a, ∀ y : UnitSphere,
              |iteratedDerivWithin (n + 1)
                (fun t => scaledSphereWord J w (angularHeatAdjusted J D₁ a f F Uₐ t) y)
                (Ici a) x| ≤ C n j * M * ((1 + x / (D₁ ^ 2)) ^ j)⁻¹ := by
  choose C hC hbound using
    exists_abs_iteratedDerivWithin_succ_scaledSphereWord_angularHeatAdjusted_le
  refine ⟨C, hC, ?_⟩
  intro J D₁ a f F hf hF hJ ha ha₁ hb hdec
  obtain ⟨Uₐ, hUₐ, hbase⟩ := exists_contDiff_angularHeatInverse_initial_extension hf hJ ha hb hdec
  exact ⟨Uₐ, hUₐ, hbase, fun n j w _ =>
    hbound n j hf hF hUₐ hJ ha ha₁ hb hdec hbase w⟩

end NLW
