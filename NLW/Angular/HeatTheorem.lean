module

public import NLW.Angular.InverseExtension
public import NLW.Angular.InverseTime
public import NLW.Angular.WordBounds
public import NLW.Angular.WordDecay

import Mathlib.Tactic.Positivity

/-! # The unadjusted spherical heat solution and its angular estimates -/

public section

open Set
open scoped BigOperators ContDiff

namespace NLW

/-- Each intrinsic angular word of the source restricted to the unit sphere
decays to every polynomial order at time scale `c`. The angular derivatives
are scaled for the physical sphere of radius `J`. -/
@[expose] def HasScaledSphereSourceDecay (J a c : ℝ) (f : ℝ → Space → ℝ) : Prop :=
  ∀ (w : List (Fin 3 × Fin 3)) (j : ℕ), ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ a, ∀ y : UnitSphere,
    |scaledSphereWord J w (fun z => f t (z : Space)) y| ≤ M * ((1 + t / c) ^ j)⁻¹

private theorem HasScaledSphereSourceDecay.bound_scaledAngularWord
    {f : ℝ → Space → ℝ} {J a c : ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (h : HasScaledSphereSourceDecay J a c f) (w : List (Fin 3 × Fin 3)) (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ a, ∀ y : UnitSphere,
      |scaledAngularWord J w (f t) (y : Space)| ≤ M * ((1 + t / c) ^ j)⁻¹ := by
  obtain ⟨M, hM, hbound⟩ := h w j
  refine ⟨M, hM, fun t ht y => ?_⟩
  have hslice : ContDiff ℝ ∞ (f t) := hf.comp (contDiff_const.prodMk contDiff_id)
  simpa only [scaledSphereWord_restrict J w hslice] using hbound t ht y

private theorem HasScaledSphereSourceDecay.bound_scaledAngularWord_at_cutoff_scale
    {f : ℝ → Space → ℝ} {J a b c : ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (h : HasScaledSphereSourceDecay J a c f) (ha : 0 ≤ a) (hc : 0 < c) (hcb : c ≤ b)
    (w : List (Fin 3 × Fin 3)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ a, ∀ y : UnitSphere,
      |scaledAngularWord J w (f t) (y : Space)| ≤ M * ((1 + t / b) ^ 2)⁻¹ := by
  obtain ⟨M, hM, hbound⟩ := h.bound_scaledAngularWord hf w 2
  refine ⟨M, hM, fun t ht y => (hbound t ht y).trans ?_⟩
  have ht₀ := ha.trans ht
  have hpos : 0 < 1 + t / b := add_pos_of_pos_of_nonneg zero_lt_one
    (div_nonneg ht₀ (hc.le.trans hcb))
  have hratio : 1 + t / b ≤ 1 + t / c :=
    add_le_add_right (div_le_div_of_nonneg_left ht₀ hc hcb) 1
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hpos _) (pow_le_pow_left₀ hpos.le hratio _)) hM

/-- Intrinsic source word decay suffices for the spectral inverse's source
decay condition, including the spherical Laplacian term. -/
theorem HasScaledSphereSourceDecay.exists_heatSourceDecay
    {f : ℝ → Space → ℝ} {J a b c : ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (h : HasScaledSphereSourceDecay J a c f) (hJ : 0 < J) (ha : 0 ≤ a)
    (hc : 0 < c) (hcb : c ≤ b) (w : List (Fin 3 × Fin 3)) :
    ∃ A : ℝ, 0 ≤ A ∧ HasHeatSourceDecay A a b (fun t => scaledAngularWord J w (f t)) :=
  exists_heatSourceDecay_scaledAngularWord hf hJ
    (h.bound_scaledAngularWord_at_cutoff_scale hf ha hc hcb) w

/-- The same data also give the scale-one source decay used to construct the
ambient extension of the heat inverse. -/
theorem HasScaledSphereSourceDecay.exists_heatSourceDecay_one
    {f : ℝ → Space → ℝ} {J a b c : ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (h : HasScaledSphereSourceDecay J a c f) (hJ : 0 < J) (ha : 0 ≤ a)
    (hc : 0 < c) (hcb : c ≤ b) (w : List (Fin 3 × Fin 3)) :
    ∃ A : ℝ, 0 ≤ A ∧ HasHeatSourceDecay A a b (fun t => scaledAngularWord 1 w (f t)) :=
  exists_heatSourceDecay_scaledAngularWord_one hf hJ
    (h.bound_scaledAngularWord_at_cutoff_scale hf ha hc hcb) w

private theorem scaledAngularWord_append (J : ℝ) (w v : List (Fin 3 × Fin 3))
    (F : Space → ℝ) :
    scaledAngularWord J (w ++ v) F = scaledAngularWord J w (scaledAngularWord J v F) := by
  induction w with
  | nil => rfl
  | cons ij w ih => simp only [List.cons_append, scaledAngularWord, ih]

private theorem HasHeatSourceDecay.le_const {f : ℝ → Space → ℝ} {A B a b : ℝ}
    (h : HasHeatSourceDecay A a b f) (hAB : A ≤ B) : HasHeatSourceDecay B a b f := by
  intro t ht y
  have hle := mul_le_mul_of_nonneg_right hAB (by positivity : 0 ≤ ((1 + t / b) ^ 2)⁻¹)
  exact ⟨(h t ht y).1.trans hle, (h t ht y).2.trans hle⟩

private theorem hasDerivWithinAt_angularHeatInverse_of_word_decay
    {f : ℝ → Space → ℝ} {r a b x : ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (ha : 0 ≤ a) (hb : 1 ≤ b) (hx : a ≤ x)
    (hdec : ∀ w, ∃ A, 0 ≤ A ∧ HasHeatSourceDecay A a b (fun t => scaledAngularWord 1 w (f t)))
    (y : UnitSphere) :
    HasDerivWithinAt (fun t => angularHeatInverse r b a f t y)
      (f x (y : Space) + r ^ 2 * sphereLaplacian (angularHeatInverse r b a f x) y) (Ici a) x := by
  obtain ⟨A, hA, h₀⟩ := hdec []
  choose B hB h₁ using fun ij : Fin 3 × Fin 3 => hdec [ij]
  choose D hD h₂ using fun ij : Fin 3 × Fin 3 => hdec [ij, ij]
  let K := A + (∑ ij, B ij) + ∑ ij, D ij
  have hsumB : 0 ≤ ∑ ij, B ij := Finset.sum_nonneg fun ij _ => hB ij
  have hsumD : 0 ≤ ∑ ij, D ij := Finset.sum_nonneg fun ij _ => hD ij
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hAK : A ≤ K := (le_add_of_nonneg_right hsumB).trans (le_add_of_nonneg_right hsumD)
  have hBK (ij : Fin 3 × Fin 3) : B ij ≤ K := by
    have hle : B ij ≤ ∑ p, B p := Finset.single_le_sum (fun p _ => hB p) (Finset.mem_univ _)
    exact hle.trans ((le_add_of_nonneg_left hA).trans (le_add_of_nonneg_right hsumD))
  have hDK (ij : Fin 3 × Fin 3) : D ij ≤ K := by
    have hle : D ij ≤ ∑ p, D p := Finset.single_le_sum (fun p _ => hD p) (Finset.mem_univ _)
    exact hle.trans (le_add_of_nonneg_left (add_nonneg hA hsumB))
  apply hasDerivWithinAt_angularHeatInverse_eq_sphereLaplacian hf r hK ha hb hx
  · exact h₀.le_const hAK
  · intro i j
    simpa only [scaledAngularWord, inv_one, one_mul] using (h₁ (i, j)).le_const (hBK (i, j))
  · intro i j
    simpa only [scaledAngularWord, inv_one, one_mul] using (h₂ (i, j)).le_const (hDK (i, j))

/-- The inverse at the physical spectral scale solves the forced heat equation
on the closed time half-line. Each intrinsic word has its actual time and
rotation derivatives, and every spatial slice has a smooth ambient extension. -/
theorem angularHeatInverse_spec_of_scaledSphereSourceDecay
    {f : ℝ → Space → ℝ} {J a b c : ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hJ : 0 < J) (ha : 0 ≤ a)
    (hb : 1 ≤ b) (hc : 0 < c) (hcb : c ≤ b) (h : HasScaledSphereSourceDecay J a c f) :
    let r := 1 / (2 * J)
    let U := angularHeatInverse r b a f
    (∀ x ≥ a, ∀ y : UnitSphere, HasDerivWithinAt (fun t => U t y)
      (f x (y : Space) + r ^ 2 * sphereLaplacian (U x) y) (Ici a) x) ∧
    (∀ x ≥ a, ∃ G : Space → ℝ, ContDiff ℝ ∞ G ∧ ∀ y : UnitSphere, G (y : Space) = U x y) ∧
    (∀ x ≥ a, ∀ (w : List (Fin 3 × Fin 3)) (y : UnitSphere),
      HasDerivWithinAt (fun t => scaledSphereWord J w (U t) y)
        (scaledSphereWord J w (fun z => f x (z : Space)) y +
          r ^ 2 * sphereLaplacian (scaledSphereWord J w (U x)) y) (Ici a) x) ∧
    (∀ x ≥ a, ∀ (w : List (Fin 3 × Fin 3)) (i j : Fin 3) (hij : i ≠ j) (y : UnitSphere) (s : ℝ),
      HasDerivAt (fun z => scaledSphereWord J w (U x) (sphereMap (rotPlane i j hij z) y))
        (J * scaledSphereWord J ((i, j) :: w) (U x) (sphereMap (rotPlane i j hij s) y)) s) := by
  dsimp only
  have hdec := h.exists_heatSourceDecay hf hJ ha hc hcb
  have hdec₁ := h.exists_heatSourceDecay_one hf hJ ha hc hcb
  refine ⟨fun _ hx y => hasDerivWithinAt_angularHeatInverse_of_word_decay hf ha hb hx hdec₁ y,
    fun _ hx => exists_contDiff_angularHeatInverse_extension hf _ ha hb hx hdec₁, ?_,
    fun _ hx => hasDerivAt_scaledSphereWord_angularHeatInverse_rotPlane hf hJ ha hb hx hdec⟩
  intro x hx w y
  let g := fun t => scaledAngularWord J w (f t)
  have hg := contDiff_uncurry_scaledAngularWord J w hf
  have hword_g (v : List (Fin 3 × Fin 3)) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ a, ∀ z : UnitSphere,
        |scaledAngularWord J v (g t) (z : Space)| ≤ M * ((1 + t / b) ^ 2)⁻¹ := by
    obtain ⟨M, hM, hbound⟩ := h.bound_scaledAngularWord_at_cutoff_scale hf ha hc hcb (v ++ w)
    refine ⟨M, hM, fun t ht z => ?_⟩
    simpa only [scaledAngularWord_append, g] using hbound t ht z
  have htime := hasDerivWithinAt_angularHeatInverse_of_word_decay hg ha hb hx
    (exists_heatSourceDecay_scaledAngularWord_one hg hJ hword_g) (r := 1 / (2 * J)) y
  have hcurve := htime.congr
    (fun t ht => congrFun (scaledSphereWord_angularHeatInverse hf hJ ha hb ht hdec w) y)
    (congrFun (scaledSphereWord_angularHeatInverse hf hJ ha hb hx hdec w) y)
  have hslice : ContDiff ℝ ∞ (f x) := hf.comp (contDiff_const.prodMk contDiff_id)
  rw [scaledSphereWord_restrict J w hslice,
    scaledSphereWord_angularHeatInverse hf hJ ha hb hx hdec w]
  exact hcurve

/-- The inverse estimate is uniform at the radius `J`. The factor `c`
is the source time scale, so the same statement includes the unit-scale and
cutoff-scale estimates. -/
theorem exists_abs_scaledSphereWord_heat_solution_le (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : ℝ → Space → ℝ} {J a b c x M : ℝ},
      ContDiff ℝ ∞ (Function.uncurry f) → 0 < J → 0 ≤ a → 1 ≤ b → 0 < c → c ≤ b →
      HasScaledSphereSourceDecay J a c f → a ≤ x →
      ∀ (w : List (Fin 3 × Fin 3)),
        (∀ t ≥ a, ∀ z : UnitSphere,
          |scaledSphereWord J w (fun y => f t (y : Space)) z| ≤ M * ((1 + t / c) ^ (j + 2))⁻¹) →
        ∀ y : UnitSphere,
          |scaledSphereWord J w (angularHeatInverse (1 / (2 * J)) b a f x) y| ≤
            C * c * M * ((1 + x / b) ^ j)⁻¹ := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_scaledSphereWord_angularHeatInverse_le_of_time_decay j
  refine ⟨C, hC, ?_⟩
  intro f J a b c x M hf hJ ha hb hc hcb h hx w hsize y
  have hsize' (t : ℝ) (ht : a ≤ t) (z : UnitSphere) :
      |scaledAngularWord J w (f t) (z : Space)| ≤ M * ((1 + t / c) ^ (j + 2))⁻¹ := by
    have hslice : ContDiff ℝ ∞ (f t) := hf.comp (contDiff_const.prodMk contDiff_id)
    simpa only [scaledSphereWord_restrict J w hslice] using hsize t ht z
  simpa only [mul_right_comm C M c] using hbound hJ (by positivity : 0 < 1 / (2 * J))
    hb hc hcb ha hx hf (h.exists_heatSourceDecay hf hJ ha hc hcb) w hsize' y

end NLW
