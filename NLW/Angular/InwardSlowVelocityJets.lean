module

public import NLW.Angular.InwardSlowLogRemainder
public import NLW.Radial.Field

import NLW.Angular.InwardRadialExact
import all NLW.Angular.InwardSpherePatch
import NLW.Angular.MixedLaplacian
import NLW.Angular.TracePropagation
import NLW.Radial.Center
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mixed jets of the inward slow logarithm argument -/

public section

open Set Filter
open scoped ContDiff Topology

namespace NLW

noncomputable section

/-- A radial derivative of a scaled rotation word on the closed inward slab. -/
@[expose] def inwardSlowMixedJet (a J : ℝ) (l : ℕ) (w : List (Fin 3 × Fin 3))
    (F : ℝ → UnitSphere → ℝ) (t : ℝ) (y : UnitSphere) : ℝ :=
  iteratedDerivWithin l (fun s ↦ scaledSphereWord J w (F s) y) (Ici a) t

private theorem slowJet_congr {a J t : ℝ} {F G : ℝ → UnitSphere → ℝ}
    (he : EqOn F G (Ici a)) (ht : a ≤ t) (l : ℕ) (w : List (Fin 3 × Fin 3)) (y : UnitSphere) :
    inwardSlowMixedJet a J l w F t y = inwardSlowMixedJet a J l w G t y :=
  iteratedDerivWithin_congr (fun _ hs ↦ congrArg (fun f ↦ scaledSphereWord J w f y) (he hs)) ht

private theorem slowJet_sum {ι : Type*} {a J t : ℝ} (s : Finset ι)
    {F : ι → ℝ × Space → ℝ} (hF : ∀ j ∈ s, ContDiffOn ℝ ∞ (F j) (Ici a ×ˢ univ))
    (ht : a ≤ t) (l : ℕ) (w : List (Fin 3 × Fin 3)) (y : UnitSphere) :
    inwardSlowMixedJet a J l w (fun k x ↦ ∑ j ∈ s, F j (k, (x : Space))) t y =
      ∑ j ∈ s, inwardSlowMixedJet a J l w (fun k x ↦ F j (k, (x : Space))) t y := by
  have he : EqOn (fun k ↦ scaledSphereWord J w
      (fun x ↦ ∑ j ∈ s, F j (k, (x : Space))) y)
      (fun k ↦ ∑ j ∈ s, scaledSphereWord J w (fun x ↦ F j (k, (x : Space))) y) (Ici a) := by
    intro k hk
    have hslice (j) (hj : j ∈ s) : ContDiff ℝ ∞ (fun x : Space ↦ F j (k, x)) :=
      (hF j hj).comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x ↦ ⟨hk, mem_univ x⟩)
    dsimp only
    rw [scaledSphereWord_restrict J w (ContDiff.sum hslice),
      scaledAngularWord_finset_sum s J w hslice]
    exact Finset.sum_congr rfl fun j hj ↦ (congrFun (scaledSphereWord_restrict J w (hslice j hj)) y).symm
  unfold inwardSlowMixedJet
  rw [iteratedDerivWithin_congr he ht, iteratedDerivWithin_fun_sum ht (uniqueDiffOn_Ici a)]
  exact fun j hj ↦ ((contDiffOn_inward_scaledSphereWord (hF j hj) w y) t ht).of_le (by simp)

private theorem slowJet_add {a J t : ℝ} {F G : ℝ × Space → ℝ}
    (hF : ContDiffOn ℝ ∞ F (Ici a ×ˢ univ)) (hG : ContDiffOn ℝ ∞ G (Ici a ×ˢ univ))
    (ht : a ≤ t) (l : ℕ) (w : List (Fin 3 × Fin 3)) (y : UnitSphere) :
    inwardSlowMixedJet a J l w (fun k x ↦ F (k, x) + G (k, x)) t y =
      inwardSlowMixedJet a J l w (fun k x ↦ F (k, x)) t y +
      inwardSlowMixedJet a J l w (fun k x ↦ G (k, x)) t y := by
  have he : EqOn (fun k ↦ scaledSphereWord J w
      (fun x ↦ F (k, (x : Space)) + G (k, (x : Space))) y)
      (fun k ↦ scaledSphereWord J w (fun x ↦ F (k, (x : Space))) y +
        scaledSphereWord J w (fun x ↦ G (k, (x : Space))) y) (Ici a) := by
    intro k hk
    have hslice (A : ℝ × Space → ℝ) (hA : ContDiffOn ℝ ∞ A (Ici a ×ˢ univ)) :
        ContDiff ℝ ∞ (fun x : Space ↦ A (k, x)) :=
      hA.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x ↦ ⟨hk, mem_univ x⟩)
    have hf := hslice F hF
    have hg := hslice G hG
    dsimp only
    rw [scaledSphereWord_restrict J w (hf.add hg), scaledSphereWord_restrict J w hf,
      scaledSphereWord_restrict J w hg]
    simpa only [one_mul] using
      congrFun (scaledAngularWord_add_const_mul J 1 w hf hg) (y : Space)
  unfold inwardSlowMixedJet
  rw [iteratedDerivWithin_congr he ht, iteratedDerivWithin_fun_add ht (uniqueDiffOn_Ici a)
    (((contDiffOn_inward_scaledSphereWord hF w y) t ht).of_le (by simp))
    (((contDiffOn_inward_scaledSphereWord hG w y) t ht).of_le (by simp))]

private theorem slowJet_const_mul {a J t : ℝ} (b : ℝ) (F : ℝ → UnitSphere → ℝ)
    (l : ℕ) (w : List (Fin 3 × Fin 3)) (y : UnitSphere) :
    inwardSlowMixedJet a J l w (fun k x ↦ b * F k x) t y =
      b * inwardSlowMixedJet a J l w F t y := by
  unfold inwardSlowMixedJet
  simp only [scaledSphereWord_const_mul, iteratedDerivWithin_const_mul_field]

private theorem slowJet_radial {a J t : ℝ} (f : ℝ → ℝ) (l : ℕ)
    (w : List (Fin 3 × Fin 3)) (y : UnitSphere) :
    inwardSlowMixedJet a J l w (fun k _ ↦ f k) t y =
      if w.isEmpty then iteratedDerivWithin l f (Ici a) t else 0 := by
  have hconst (b : ℝ) (v : List (Fin 3 × Fin 3)) :
      scaledSphereWord J v (fun _ ↦ b) = fun _ ↦ if v.isEmpty then b else 0 := by
    induction v with
    | nil => rfl
    | cons ij v ih =>
      funext x
      by_cases hij : ij.1 = ij.2
      · simp [scaledSphereWord, sphereAngularDerivative, hij]
      · simp [scaledSphereWord, ih, sphereAngularDerivative, hij]
  cases w <;> simp [inwardSlowMixedJet, hconst]

private theorem slowJet_mul_radial_bound {a J t X B : ℝ} {F : ℝ → UnitSphere → ℝ}
    (l : ℕ) (w : List (Fin 3 × Fin 3)) (y : UnitSphere)
    (ht : a ≤ t) (ht₀ : 0 ≤ t) (htX : t ≤ X) (hX : 1 ≤ X)
    (hF : ContDiffOn ℝ ∞ (fun k ↦ scaledSphereWord J w (F k) y) (Ici a))
    (hb : ∀ i ≤ l, |inwardSlowMixedJet a J i w F t y| ≤ B) :
    |inwardSlowMixedJet a J l w (fun k x ↦ k * F k x) t y| ≤
      2 ^ l * X * B := by
  let f : ℝ → ℝ := fun k ↦ scaledSphereWord J w (F k) y
  have he : (fun k ↦ scaledSphereWord J w (fun x ↦ k * F k x) y) = id * f :=
    funext fun k ↦ congrFun (scaledSphereWord_const_mul J w k (F k)) y
  unfold inwardSlowMixedJet
  rw [he, iteratedDerivWithin_mul ht (uniqueDiffOn_Ici a)
    (contDiff_id.contDiffWithinAt (n := l)) ((hF t ht).of_le (by simp))]
  have hchoose : (∑ i ∈ Finset.range (l + 1), (l.choose i : ℝ)) = 2 ^ l := by
    exact_mod_cast Nat.sum_range_choose l
  rw [← hchoose, mul_assoc, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hId : |iteratedDerivWithin i (id : ℝ → ℝ) (Ici a) t| ≤ X := by
    rw [iteratedDerivWithin_id ht (uniqueDiffOn_Ici a)]
    split_ifs with hi hi'
    · rwa [abs_of_nonneg ht₀]
    · simpa only [abs_one] using hX
    · simpa only [abs_zero] using zero_le_one.trans hX
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hId (Nat.cast_nonneg _))
    (hb _ (Nat.sub_le _ _)) (abs_nonneg _) (by positivity)

private theorem contDiffOn_inwardGraphRadial {a : ℝ} {F : ℝ × Space → ℝ}
    (hF : ContDiffOn ℝ ∞ F (Ici a ×ˢ univ)) :
    ContDiffOn ℝ ∞ (inwardGraphRadial a F) (Ici a ×ˢ univ) :=
  contDiffOn_const.mul ((hF.fderivWithin ((uniqueDiffOn_Ici a).prod uniqueDiffOn_univ)
    (m := ∞) (by simp)).clm_apply contDiffOn_const)

private theorem slowJet_graphRadial {a J t : ℝ} {F : ℝ × Space → ℝ}
    (hF : ContDiffOn ℝ ∞ F (Ici a ×ˢ univ))
    (ht : a ≤ t) (l : ℕ) (w : List (Fin 3 × Fin 3)) (y : UnitSphere) :
    inwardSlowMixedJet a J l w (fun k x ↦ inwardGraphRadial a F (k, x)) t y =
      2 * scaledSphereWord J w (fun x ↦ iteratedDerivWithin (l + 1)
        (fun k ↦ F (k, (x : Space))) (Ici a) t) y := by
  rw [scaledSphereWord_iteratedDerivWithin_comm hF (fun _ _ _ ↦ rfl) (l + 1) w ht y]
  unfold inwardSlowMixedJet
  have he : EqOn (fun k ↦ scaledSphereWord J w
      (fun x ↦ inwardGraphRadial a F (k, (x : Space))) y)
      (fun k ↦ 2 * derivWithin (fun s ↦ scaledSphereWord J w
        (fun x ↦ F (s, (x : Space))) y) (Ici a) k) (Ici a) := by
    intro k hk
    simp_rw [inwardGraphRadial_eq_derivWithin hF hk]
    rw [scaledSphereWord_const_mul]
    dsimp only
    simp only [← iteratedDerivWithin_one]
    rw [
      scaledSphereWord_iteratedDerivWithin_comm hF (fun _ _ _ ↦ rfl) 1 w hk y,
      iteratedDerivWithin_one]
  rw [iteratedDerivWithin_congr he ht, iteratedDerivWithin_const_mul_field,
    ← iteratedDerivWithin_succ']

private theorem radialCut_eq (ε : ℝ) : radialCut ε = ε ^ (-1 / 32 : ℝ) := rfl

private theorem radialCut_one_le {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    1 ≤ radialCut ε :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε₁ (by norm_num)

private theorem exists_slowJet_radialProfileVelocity_le (c : ℕ → ℝ) (ℓ : ℝ)
    (i n : ℕ) (hi : 2 ≤ i) :
    ∃ C ≥ (0 : ℝ), ∀ {a J ε t : ℝ}, 0 < ε → ε ≤ 1 → 0 ≤ a →
      t ∈ Icc a (2 * radialCut ε) → ∀ l ≤ n, ∀ w y,
      |inwardSlowMixedJet a J l w (fun k _ ↦ radialProfileVelocity c ℓ k i) t y| ≤
        C * ε ^ (-(i : ℝ) / 8) := by
  by_cases hpar : i % 2 = 0
  · let m := i / 2
    have him : i = 2 * m := by omega
    have hm : 0 < m := by omega
    let C := |c m * ℓ ^ m| * (m : ℝ) ^ n * (2 : ℝ) ^ m
    refine ⟨C, by positivity, ?_⟩
    intro a J ε t hε hε₁ ha ht l hl w y
    have ht₀ := ha.trans ht.1
    have hK := radialCut_one_le hε hε₁
    have hX : 1 ≤ 2 * radialCut ε := by linarith only [hK]
    have hpow : t ^ (m - 1 - l) ≤ (2 * radialCut ε) ^ m :=
      (pow_le_pow_left₀ ht₀ ht.2 _).trans (pow_le_pow_right₀ hX (by omega))
    rw [slowJet_radial]
    split
    · simp_rw [show ∀ k, radialProfileVelocity c ℓ k i = c m * ℓ ^ m * k ^ (m - 1) by
        intro k
        conv_lhs => rw [him]
        exact radialProfileVelocity_even c ℓ k hm]
      rw [iteratedDerivWithin_const_mul_field,
        iteratedDerivWithin_pow ht.1 (uniqueDiffOn_Ici a),
        abs_mul, abs_of_nonneg (by positivity : 0 ≤
          ((m - 1).descFactorial l : ℝ) * t ^ (m - 1 - l))]
      have hdesc : ((m - 1).descFactorial l : ℝ) ≤ (m : ℝ) ^ n := by
        calc
          _ ≤ (m : ℝ) ^ l := by
            exact_mod_cast ((m - 1).descFactorial_le_pow l).trans
              (Nat.pow_le_pow_left (Nat.sub_le m 1) l)
          _ ≤ _ := pow_le_pow_right₀ (by exact_mod_cast hm) hl
      have hscale : (radialCut ε) ^ m ≤ ε ^ (-(i : ℝ) / 8) := by
        rw [radialCut_eq, ← Real.rpow_natCast, ← Real.rpow_mul hε.le]
        apply Real.rpow_le_rpow_of_exponent_ge hε hε₁
        rw [him, Nat.cast_mul, Nat.cast_ofNat]
        linarith only [Nat.cast_nonneg (α := ℝ) m]
      calc
        _ ≤ |c m * ℓ ^ m| * ((m : ℝ) ^ n * (2 * radialCut ε) ^ m) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hdesc hpow (by positivity) (by positivity))
            (abs_nonneg _)
        _ = C * (radialCut ε) ^ m := by dsimp [C]; rw [mul_pow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hscale (by positivity)
    · simpa only [abs_zero] using (by positivity : 0 ≤ C * ε ^ (-(i : ℝ) / 8))
  · have him : i = 2 * (i / 2) + 1 := by omega
    refine ⟨0, le_rfl, ?_⟩
    intro a J ε t _ _ _ _ l _ w y
    have he (k : ℝ) : radialProfileVelocity c ℓ k i = 0 := by
      conv_lhs => rw [him]
      exact radialProfileVelocity_odd c ℓ k (i / 2)
    simp only [he, slowJet_radial, iteratedDerivWithin_const, ite_self, abs_zero, zero_mul, le_refl]

private theorem inwardRealSlowVelocity_eq_radial_add_graphRadial
    {a : ℝ} (c : ℕ → ℝ) (ℓ : ℝ) (H : ℕ → ℝ × Space → ℝ) {i : ℕ} (hi : 2 ≤ i)
    (hH : ContDiffOn ℝ ∞ (H (i - 2)) (Ici a ×ˢ univ)) :
    EqOn (fun k (x : UnitSphere) ↦ inwardRealSlowVelocity a c ℓ H i k (x : Space))
      (fun k x ↦ radialProfileVelocity c ℓ k i + inwardGraphRadial a (H (i - 2)) (k, x)) (Ici a) := by
  intro k hk
  funext x
  simp only [inwardRealSlowVelocity, ite_eq_left hi, inwardGraphRadial_eq_derivWithin hH hk]

private theorem slowVelocitySmooth {a ℓ : ℝ} (c : ℕ → ℝ) {H : ℕ → ℝ × Space → ℝ} {i : ℕ}
    (hH : ContDiffOn ℝ ∞ (H (i - 2)) (Ici a ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space ↦
      radialProfileVelocity c ℓ p.1 i + inwardGraphRadial a (H (i - 2)) p) (Ici a ×ˢ univ) :=
  ((contDiff_radialProfileVelocity c ℓ i).comp contDiff_fst).contDiffOn.add
    (contDiffOn_inwardGraphRadial hH)

/-- The degree-i coefficient of the logarithm argument, including its factor of radius,
has the physical-scale bound through mixed order n. The input is the zero-weight
slow-history bound at order n + 1. -/
theorem exists_inwardRealSlowVelocity_mixedJet_bound (c : ℕ → ℝ) (ℓ : ℝ)
    (i n : ℕ) (hi : 2 ≤ i) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C ≥ (0 : ℝ), ∀ {a J ε : ℝ}, 0 < ε → ε ≤ 1 → 0 ≤ a →
      ∀ (H : ℕ → ℝ × Space → ℝ), ContDiffOn ℝ ∞ (H (i - 2)) (Ici a ×ˢ univ) →
      (∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n + 1 → ∀ t ≥ a, ∀ y : UnitSphere,
        |scaledSphereWord J w (fun x ↦ iteratedDerivWithin l
          (fun k ↦ H (i - 2) (k, x)) (Ici a) t) y| ≤ B * (ε ^ (-1 / 128 : ℝ)) ^ (8 * (i - 2) + 2)) →
      ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n →
      ∀ t ∈ Icc a (2 * radialCut ε), ∀ y,
        |inwardSlowMixedJet a J l w (fun k x ↦ k * inwardRealSlowVelocity a c ℓ H i k x) t y| ≤
          C * ε ^ (-(i : ℝ) / 4) := by
  obtain ⟨A, hA, hrad⟩ := exists_slowJet_radialProfileVelocity_le c ℓ i n hi
  refine ⟨2 ^ n * 2 * (A + 2 * B), by positivity, ?_⟩
  intro a J ε hε hε₁ ha H hH hb l w hl t ht y
  let F : ℝ × Space → ℝ := fun p ↦ radialProfileVelocity c ℓ p.1 i +
    inwardGraphRadial a (H (i - 2)) p
  have hF : ContDiffOn ℝ ∞ F (Ici a ×ˢ univ) := slowVelocitySmooth c hH
  have he := inwardRealSlowVelocity_eq_radial_add_graphRadial c ℓ H hi hH
  have huv (k : ℕ) (hk : k ≤ l) :
      |inwardSlowMixedJet a J k w (fun s x ↦ F (s, x)) t y| ≤
        (A + 2 * B) * ε ^ (-(i : ℝ) / 8) := by
    change |inwardSlowMixedJet a J k w (fun s x ↦ radialProfileVelocity c ℓ s i +
      inwardGraphRadial a (H (i - 2)) (s, x)) t y| ≤ _
    rw [slowJet_add (F := fun p ↦ radialProfileVelocity c ℓ p.1 i) (((contDiff_radialProfileVelocity c ℓ i).comp contDiff_fst).contDiffOn)
      (contDiffOn_inwardGraphRadial hH) ht.1, slowJet_graphRadial hH ht.1, add_mul]
    apply (abs_add_le _ _).trans (add_le_add (hrad hε hε₁ ha ht k (by omega) w y) ?_)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (hb (k + 1) w (by omega) t ht.1 y).trans ?_
    apply mul_le_mul_of_nonneg_left _ hB
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]
    apply Real.rpow_le_rpow_of_exponent_ge hε hε₁
    have hi' : (i : ℝ) = (↑(i - 2) : ℝ) + 2 := by
      rw [Nat.cast_sub hi, Nat.cast_ofNat]; ring
    push_cast
    linarith only [hi', Nat.cast_nonneg (α := ℝ) (i - 2)]
  have hK := radialCut_one_le hε hε₁
  have hX : 1 ≤ 2 * radialCut ε := by linarith only [hK]
  rw [slowJet_congr (fun s hs ↦ funext fun x ↦ congrArg (s * ·) (congrFun (he hs) x)) ht.1]
  refine (slowJet_mul_radial_bound l w y ht.1 (ha.trans ht.1) ht.2 hX
    (contDiffOn_inward_scaledSphereWord hF w y) huv).trans ?_
  have hscale : radialCut ε * ε ^ (-(i : ℝ) / 8) ≤ ε ^ (-(i : ℝ) / 4) := by
    rw [radialCut_eq, ← Real.rpow_add hε]
    apply Real.rpow_le_rpow_of_exponent_ge hε hε₁
    linarith only [show (2 : ℝ) ≤ i by exact_mod_cast hi]
  calc
    _ = (2 ^ l * 2 * (A + 2 * B)) * (radialCut ε * ε ^ (-(i : ℝ) / 8)) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : l ≤ n)) (by norm_num))
      (by positivity)) hscale (by positivity) (by positivity)


/-- The evaluated slow velocity series, multiplied by radius, has mixed jets of
size epsilon to the three-halves power uniformly through the retained degree. -/
theorem exists_inwardRealSlowVelocity_sum_mixedJet_bound (c : ℕ → ℝ) (ℓ : ℝ)
    (r n : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C ≥ (0 : ℝ), ∀ {a J ε : ℝ}, 0 < ε → ε ≤ 1 → 0 ≤ a →
      ∀ (H : ℕ → ℝ × Space → ℝ),
      (∀ j, ContDiffOn ℝ ∞ (H j) (Ici a ×ˢ univ)) →
      (∀ j ≤ r, ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n + 1 →
        ∀ t ≥ a, ∀ y : UnitSphere, |scaledSphereWord J w (fun x ↦ iteratedDerivWithin l
          (fun k ↦ H j (k, x)) (Ici a) t) y| ≤ B * (ε ^ (-1 / 128 : ℝ)) ^ (8 * j + 2)) →
      ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n →
      ∀ t ∈ Icc a (2 * radialCut ε), ∀ y,
        |inwardSlowMixedJet a J l w (fun k x ↦
          ∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) *
            (k * inwardRealSlowVelocity a c ℓ H (j + 2) k x)) t y| ≤ C * ε ^ (3 / 2 : ℝ) := by
  choose A hA hcoeff using fun j : ℕ ↦
    exists_inwardRealSlowVelocity_mixedJet_bound c ℓ (j + 2) n (by omega) hB
  refine ⟨∑ j ∈ Finset.range (r + 1), A j, Finset.sum_nonneg fun j _ ↦ hA j, ?_⟩
  intro a J ε hε hε₁ ha H hH hb l w hl t ht y
  let F (j : ℕ) (p : ℝ × Space) :=
    radialProfileVelocity c ℓ p.1 (j + 2) + inwardGraphRadial a (H j) p
  have he (j : ℕ) : EqOn
      (fun k (x : UnitSphere) ↦ inwardRealSlowVelocity a c ℓ H (j + 2) k (x : Space))
      (fun k x ↦ F j (k, x)) (Ici a) := by
    simpa only [F, Nat.add_sub_cancel] using
      inwardRealSlowVelocity_eq_radial_add_graphRadial c ℓ H (i := j + 2) (by omega)
        (by simpa only [Nat.add_sub_cancel] using hH j)
  have hF (j : ℕ) : ContDiffOn ℝ ∞ (F j) (Ici a ×ˢ univ) :=
    ((contDiff_radialProfileVelocity c ℓ (j + 2)).comp contDiff_fst).contDiffOn.add
      (contDiffOn_inwardGraphRadial (hH j))
  have hEq : EqOn
      (fun k (x : UnitSphere) ↦ ∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) *
        (k * inwardRealSlowVelocity a c ℓ H (j + 2) k (x : Space)))
      (fun k x ↦ ∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) * (k * F j (k, x))) (Ici a) := by
    intro k hk
    funext x
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (fun z ↦ ε ^ (j + 2) * (k * z))
      (congrFun (he j hk) x)
  rw [slowJet_congr hEq ht.1, slowJet_sum (F := fun j p ↦ ε ^ (j + 2) * (p.1 * F j p))
    _ (fun j _ ↦ contDiffOn_const.mul (contDiff_fst.contDiffOn.mul (hF j))) ht.1,
    Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hjr := Finset.mem_range_succ_iff.mp hj
  have hEqj : EqOn (fun k (x : UnitSphere) ↦ k * F j (k, x))
      (fun k x ↦ k * inwardRealSlowVelocity a c ℓ H (j + 2) k (x : Space)) (Ici a) :=
    fun k hk ↦ funext fun x ↦ congrArg (k * ·) (congrFun (he j hk) x).symm
  rw [slowJet_const_mul, abs_mul, abs_of_nonneg (pow_nonneg hε.le _), slowJet_congr hEqj ht.1]
  have hjbound := hcoeff j (a := a) (J := J) (ε := ε) hε hε₁ ha H
    (by simpa only [Nat.add_sub_cancel] using hH j)
    (by simpa only [Nat.add_sub_cancel] using hb j hjr) l w hl t ht y
  refine (mul_le_mul_of_nonneg_left hjbound (pow_nonneg hε.le _)).trans ?_
  rw [← mul_left_comm, ← Real.rpow_natCast, ← Real.rpow_add hε]
  apply mul_le_mul_of_nonneg_left _ (hA j)
  apply Real.rpow_le_rpow_of_exponent_ge hε hε₁
  push_cast
  linarith only [Nat.cast_nonneg (α := ℝ) j]


/-- The argument of the stationary logarithm for the actual tapered slow graph.
The radial velocity is taken within the closed inward half-slab. -/
@[expose] def inwardTaperedSlowArgument {a aStar J D d : ℝ} {N Λ : ℕ}
    (P : InwardPacketData N Λ aStar J D d)
    (T : InwardSequenceStage a (fun _ : Unit ↦ P.count))
    (r : ℕ) (ε K : ℝ) (Gb : ℝ → ℝ) (t : ℝ) (y : UnitSphere) : ℝ :=
  t * inwardGraphRadial a
    (inwardTaperedGraph K Gb (fun p : ℝ × Space ↦ T.sphereSlow P r ε (p.1, p.2, 0)))
      (t, (y : Space)) - 1

private theorem contDiffOn_slowSlice {a aStar J D d : ℝ} {N Λ : ℕ}
    (P : InwardPacketData N Λ aStar J D d)
    (T : InwardSequenceStage a (fun _ : Unit ↦ P.count)) (r : ℕ) (ε : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space ↦ T.sphereSlow P r ε (p.1, p.2, 0))
      (Ici a ×ˢ univ) :=
  (T.contDiffOn_sphereSlow P r ε).comp
    (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
    (fun _ hq ↦ ⟨hq.1, mem_univ _⟩)

/-- The radial replacement and differentiated taper identity holds for the
within-slab velocity, including the initial endpoint. -/
theorem inwardTaperedSlowArgument_eq_retained_add_errors
    {a aStar J D d : ℝ} {N Λ : ℕ} (P : InwardPacketData N Λ aStar J D d)
    (T : InwardSequenceStage a (fun _ : Unit ↦ P.count))
    {c : ℕ → ℝ} (hc : c 0 = 1) (ℓ ε K : ℝ) {r m : ℕ} (hm : 2 * m = r + 2)
    {Gb : ℝ → ℝ} (hGb : ContDiffOn ℝ ∞ Gb (Ioi 0)) (ha : 0 < a) :
    let U := fun p : ℝ × Space ↦ T.sphereSlow P r ε (p.1, p.2, 0)
    let H := fun j ↦ (T.slow () j).value
    EqOn (inwardTaperedSlowArgument P T r ε K Gb)
      (fun t y ↦ (∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) *
        (t * inwardRealSlowVelocity a c ℓ H (j + 2) t (y : Space))) +
        t * ((2 * deriv Gb t - 2 * deriv (inwardRadialTaylorPotential c ℓ ε m) t) +
          inwardGraphRadial a (fun p ↦ (inwardRadialCutoff (p.1 / K) - 1) * U p) (t, y)))
      (Ici a) := by
  intro U H
  let G := inwardTaperedGraph K Gb U
  let F := fun p : ℝ × Space ↦ (inwardRadialCutoff (p.1 / K) - 1) * U p
  have hU : ContDiffOn ℝ ∞ U (Ici a ×ˢ univ) := contDiffOn_slowSlice P T r ε
  have hGb' : ContDiffOn ℝ ∞ Gb (Ici a) := hGb.mono (fun _ ht ↦ ha.trans_le ht)
  have hG : ContDiffOn ℝ ∞ G (Ici a ×ˢ univ) := contDiffOn_inwardTaperedGraph hGb' hU
  have hF : ContDiffOn ℝ ∞ F (Ici a ×ˢ univ) :=
    ((contDiff_inwardRadialCutoff.comp (contDiff_fst.div_const K)).sub contDiff_const).contDiffOn.mul hU
  let f (y : UnitSphere) (t : ℝ) := inwardTaperedSlowArgument P T r ε K Gb t y
  let g (y : UnitSphere) (t : ℝ) := (∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) *
    (t * inwardRealSlowVelocity a c ℓ H (j + 2) t (y : Space))) +
    t * ((2 * deriv Gb t - 2 * deriv (inwardRadialTaylorPotential c ℓ ε m) t) +
      inwardGraphRadial a F (t, (y : Space)))
  have hline (A : ℝ × Space → ℝ) (hs : ContDiffOn ℝ ∞ A (Ici a ×ˢ univ)) (y : UnitSphere) :
      ContDiffOn ℝ ∞ (fun t ↦ A (t, (y : Space))) (Ici a) :=
    hs.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ ht ↦ ⟨ht, mem_univ _⟩)
  intro t ht
  funext y
  change f y t = g y t
  have hf : ContinuousOn (f y) (Ici a) :=
    ((contDiff_id.contDiffOn.mul (hline _ (contDiffOn_inwardGraphRadial hG) y)).sub
      contDiffOn_const).continuousOn
  have hder (A : ℝ → ℝ) (hs : ContDiffOn ℝ ∞ A (Ioi (0 : ℝ))) :
      ContDiffOn ℝ ∞ (deriv A) (Ici a) :=
    (hs.deriv_of_isOpen isOpen_Ioi (by simp)).mono (fun _ hk ↦ ha.trans_le hk)
  have hTaylor : ContDiffOn ℝ ∞ (inwardRadialTaylorPotential c ℓ ε m) (Ioi 0) :=
    fun k hk ↦ (contDiffAt_inwardRadialTaylorPotential c ℓ ε m hk).contDiffWithinAt
  have hg : ContinuousOn (g y) (Ici a) := by
    apply ContinuousOn.add
    · apply ContDiffOn.continuousOn (𝕜 := ℝ) (n := ∞)
      apply ContDiffOn.sum
      intro j _
      have hH : ContDiffOn ℝ ∞ (H (j + 2 - 2)) (Ici a ×ˢ univ) := (T.slow () _).smooth
      have hs := hline _ (slowVelocitySmooth (ℓ := ℓ) c hH) y
      have he := inwardRealSlowVelocity_eq_radial_add_graphRadial c ℓ H (by omega : 2 ≤ j + 2) hH
      exact (contDiffOn_const.mul (contDiff_id.contDiffOn.mul hs)).congr
        (fun k hk ↦ congrArg (fun z ↦ ε ^ (j + 2) * (k * z)) (congrFun (he hk) y))
    · exact (continuousOn_id.mul (((contDiffOn_const.mul (hder _ hGb)).sub
        (contDiffOn_const.mul (hder _ hTaylor))).add
          (hline _ (contDiffOn_inwardGraphRadial hF) y)).continuousOn)
  have he : EqOn (f y) (g y) (Ioi a) := by
    intro s hs
    let V : ℝ × ℝ × Space → ℝ := fun p ↦ G p.2
    have hn : (Ici a ×ˢ (univ : Set Space)) ∈ 𝓝 (s, (y : Space)) :=
      prod_mem_nhds (Ici_mem_nhds hs) univ_mem
    have hsG : DifferentiableAt ℝ G (s, (y : Space)) :=
      (hG.contDiffAt hn).differentiableAt (by simp)
    have hV : DifferentiableAt ℝ V (0, s, y) :=
      hsG.comp (0, s, (y : Space)) differentiableAt_snd
    have hGb₀ := (hGb s (ha.trans hs)).contDiffAt (Ioi_mem_nhds (ha.trans hs))
    have h := InwardSequenceStage.exteriorSlow_velocity_sub_retained_eq_radial_add_taper P T hc ℓ ε K hm
      hGb' hs.le (ha.trans hs) y hV (hGb₀.differentiableAt (by simp))
    have hslab : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × Space) ↦ V (p.2.1, p.1, p.2.2))
        (Ici a ×ˢ univ) :=
      hG.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).contDiffOn
        (fun _ hz ↦ ⟨hz.1, mem_univ _⟩)
    have hv : phaseGraphRadial V (0, s, y) = inwardGraphRadial a G (s, y) := by
      rw [← inwardGraphRadial_eq_phaseGraphRadial hs.le hV hslab,
        inwardGraphRadial_eq_derivWithin hslab hs.le (0, (y : Space)),
        inwardGraphRadial_eq_derivWithin hG hs.le (y : Space)]
    change phaseGraphRadial V (0, s, y) - s⁻¹ -
      (∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) * inwardRealSlowVelocity a c ℓ H (j + 2) s y) =
      (2 * deriv Gb s - 2 * deriv (inwardRadialTaylorPotential c ℓ ε m) s) +
        inwardGraphRadial a F (s, y) at h
    rw [hv] at h
    change s * inwardGraphRadial a G (s, y) - 1 = _
    have hsum : (∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) *
        (s * inwardRealSlowVelocity a c ℓ H (j + 2) s (y : Space))) =
        s * ∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) * inwardRealSlowVelocity a c ℓ H (j + 2) s y := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    dsimp only [g]
    rw [hsum, ← h, mul_sub, mul_sub, mul_inv_cancel₀ (ha.trans hs).ne']
    ring
  exact he.of_subset_closure hf hg Ioi_subset_Ici_self (by rw [closure_Ioi]) ht

/-- The actual tapered logarithm argument has the same three-halves power
budget as its evaluated series on the closed slab. Mixed order n + 1
includes the additional radial derivative used in the logarithm remainder.
The required weighted bounds on the slow history are supplied by the physical
singleton history theorem at order 2 * (n + 1) + 1. -/
theorem exists_eventually_inwardTaperedSlowArgument_mixedJet_bound
    {c : ℕ → ℝ} (hc : c 0 = 1)
    (hrec : ∀ j : ℕ, 0 < j →
      (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0))
    {ℓ : ℝ} (hℓ : 0 < ℓ) {r m : ℕ} (hm : 2 * m = r + 2) (n : ℕ) :
    ∃ b : ℕ, ∀ B ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let L := ε ^ 2 * ℓ
      ∀ α : ℝ, 0 < α → α < 1 / 2 → |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
      ∀ v : ℝ → ℝ, ContDiff ℝ ∞ v →
        (∀ t : ℝ, 0 < t →
          DifferentiableAt ℝ v t ∧ 0 < v t ∧ v t < 1 - α ∧ 0 < deriv v t ∧
            ((1 - (1 + 2 * α) * (v t) ^ 2) / (1 - (v t) ^ 2)) * deriv v t =
              2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t)) →
        (∀ t : ℝ, 0 < t →
          (1 - α) * radialReference t ≤ v t ∧ v t ≤ radialReference t) →
        ∀ {a aStar J D d : ℝ} {N Λ : ℕ} (P : InwardPacketData N Λ aStar J D d)
          (T : InwardSequenceStage a (fun _ : Unit ↦ P.count)), 1 / 2 ≤ a →
        (∀ j ≤ r, ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ 2 * (n + 1) + 1 →
          ∀ t ≥ a, ∀ y : UnitSphere,
            |scaledSphereWord J w (fun x ↦ iteratedDerivWithin l
              (fun k ↦ (T.slow () j).value (k, x)) (Ici a) t) y| ≤
              B * (ε ^ (-1 / 128 : ℝ)) ^ (8 * j + 2) /
                (1 + t / (ε ^ (-1 / 128 : ℝ)) ^ 2) ^ b) →
        ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n + 1 →
          ∀ t ∈ Icc a (2 * radialCut ε), ∀ y,
            |inwardSlowMixedJet a J l w
              (inwardTaperedSlowArgument P T r ε (radialCut ε) (inwardRadialPotential α L v))
              t y| ≤ C * ε ^ (3 / 2 : ℝ) := by
  obtain ⟨b, A, hA, htaper⟩ := InwardSequenceStage.exists_inwardSlow_radial_taper_error_le r (n + 1) 2
  refine ⟨b, fun B hB ↦ ?_⟩
  obtain ⟨E, hE, hsum⟩ := exists_inwardRealSlowVelocity_sum_mixedJet_bound c ℓ r (n + 1) hB
  obtain ⟨R, hR, hrad⟩ := eventually_inwardRadialVelocityReplacement_le hc hrec hℓ
    (n + 1) (m + 1) (A := 2) (by exact_mod_cast (show 2 ≤ m + 1 by omega))
  obtain ⟨S, hS, hnext⟩ := exists_slowJet_radialProfileVelocity_le c ℓ (2 * (m + 1)) (n + 1)
    (by omega)
  refine ⟨E + 2 ^ (n + 1) * 2 * (R + S + A * B), by positivity, ?_⟩
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε ≤ 1 :=
    nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one)
  filter_upwards [hrad, hsmall, self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ε hrad hε₁ hε
  intro L α hα hαhalf hround v hv hode hcmp a aStar J D d N Λ P T ha hb l w hl t ht y
  have hε₀ : 0 < ε := hε
  have ha₀ : 0 < a := (by norm_num : (0 : ℝ) < 1 / 2).trans_le ha
  let Gb := inwardRadialPotential α L v
  have hGb : ContDiffOn ℝ ∞ Gb (Ioi 0) :=
    contDiffOn_inwardRadialPotential hα (mul_pos (sq_pos_of_pos hε) hℓ) hv
  let H := fun j ↦ (T.slow () j).value
  let U := fun p : ℝ × Space ↦ T.sphereSlow P r ε (p.1, p.2, 0)
  let F := fun p : ℝ × Space ↦ (inwardRadialCutoff (p.1 / radialCut ε) - 1) * U p
  let Q := fun k ↦ 2 * deriv Gb k - 2 * deriv (inwardRadialTaylorPotential c ℓ ε m) k
  have hU : ContDiffOn ℝ ∞ U (Ici a ×ˢ univ) := contDiffOn_slowSlice P T r ε
  have hF : ContDiffOn ℝ ∞ F (Ici a ×ˢ univ) :=
    ((contDiff_inwardRadialCutoff.comp (contDiff_fst.div_const _)).sub contDiff_const).contDiffOn.mul hU
  have hQ : ContDiffOn ℝ ∞ Q (Ici a) := by
    have hT : ContDiffOn ℝ ∞ (inwardRadialTaylorPotential c ℓ ε m) (Ioi 0) :=
      fun k hk ↦ (contDiffAt_inwardRadialTaylorPotential c ℓ ε m hk).contDiffWithinAt
    exact ((contDiffOn_const.mul (hGb.deriv_of_isOpen isOpen_Ioi (by simp))).sub
      (contDiffOn_const.mul (hT.deriv_of_isOpen isOpen_Ioi (by simp)))).mono
        (fun _ hk ↦ ha₀.trans_le hk)
  have hQa : ContDiffOn ℝ ∞ (fun p : ℝ × Space ↦ Q p.1) (Ici a ×ˢ univ) :=
    hQ.comp contDiff_fst.contDiffOn (fun _ hk ↦ hk.1)
  let W := fun p : ℝ × Space ↦ Q p.1 + inwardGraphRadial a F p
  have hW : ContDiffOn ℝ ∞ W (Ici a ×ˢ univ) := hQa.add (contDiffOn_inwardGraphRadial hF)
  have hb₀ (j : ℕ) (hj : j ≤ r) (k : ℕ) (u : List (Fin 3 × Fin 3)) (hk : k + u.length ≤ n + 2)
      (s : ℝ) (hs : a ≤ s) (x : UnitSphere) :
      |scaledSphereWord J u (fun z ↦ iteratedDerivWithin k
        (fun k' ↦ H j (k', z)) (Ici a) s) x| ≤ B * (ε ^ (-1 / 128 : ℝ)) ^ (8 * j + 2) := by
    refine (hb j hj k u (by omega) s hs x).trans (div_le_self (by positivity) ?_)
    have hs₀ := ha₀.le.trans hs
    exact one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  have hret := hsum hε hε₁ ha₀.le H (fun j ↦ (T.slow () j).smooth)
    (fun j hj k u hk ↦ hb₀ j hj k u (by omega)) l w hl t ht y
  have hQb (i : ℕ) (hi : i ≤ n + 1) :
      |iteratedDerivWithin i Q (Ici a) t| ≤ (R + S) * ε ^ (2 : ℝ) := by
    let Q' := fun k ↦ 2 * deriv Gb k - 2 * deriv (inwardRadialTaylorPotential c ℓ ε (m + 1)) k
    let p := fun k ↦ ε ^ (2 * (m + 1)) * radialProfileVelocity c ℓ k (2 * (m + 1))
    have hp : EqOn Q (fun k ↦ Q' k + p k) (Ici a) := by
      intro k hk
      have h0 := ha₀.trans_le hk
      have hd := two_mul_deriv_inwardRadialTaylorPotential_eq_sum hc ℓ ε (m + 1) h0
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, radialProfileVelocity_odd, mul_zero,
        add_zero, show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
        ← add_assoc, ← two_mul_deriv_inwardRadialTaylorPotential_eq_sum hc ℓ ε m h0] at hd
      dsimp [Q, Q', p]
      linarith only [hd]
    have hp' : ContDiffOn ℝ ∞ p (Ici a) :=
      (contDiff_const.mul (contDiff_radialProfileVelocity c ℓ (2 * (m + 1)))).contDiffOn
    have hQ' : ContDiffOn ℝ ∞ Q' (Ici a) := by
      apply (hQ.sub hp').congr
      intro k hk
      have he := hp hk
      dsimp only at he ⊢
      linarith only [he]
    rw [iteratedDerivWithin_congr hp ht.1,
      iteratedDerivWithin_fun_add ht.1 (uniqueDiffOn_Ici a)
        ((hQ' t ht.1).of_le (by simp)) ((hp' t ht.1).of_le (by simp)), add_mul]
    apply (abs_add_le _ _).trans (add_le_add (hrad α hα hαhalf hround v hv hode hcmp a ha t ht i hi) ?_)
    have h := hnext (J := J) hε hε₁ ha₀.le ht i hi [] y
    rw [slowJet_radial] at h
    simp only [List.isEmpty_nil, ↓reduceIte] at h
    dsimp only [p]
    rw [iteratedDerivWithin_const_mul_field, abs_mul, abs_of_nonneg (pow_nonneg hε.le _)]
    refine (mul_le_mul_of_nonneg_left h (pow_nonneg hε.le _)).trans ?_
    rw [← mul_left_comm, ← Real.rpow_natCast, ← Real.rpow_add hε]
    apply mul_le_mul_of_nonneg_left _ hS
    apply Real.rpow_le_rpow_of_exponent_ge hε hε₁
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) m, show (1 : ℝ) ≤ m by exact_mod_cast (show 1 ≤ m by omega)]
  have hWb (i : ℕ) (hi : i ≤ l) :
      |inwardSlowMixedJet a J i w (fun k x ↦ W (k, x)) t y| ≤ (R + S + A * B) * ε ^ (2 : ℝ) := by
    change |inwardSlowMixedJet a J i w (fun k x ↦ Q k + inwardGraphRadial a F (k, x)) t y| ≤ _
    rw [slowJet_add hQa (contDiffOn_inwardGraphRadial hF) ht.1, add_mul]
    apply (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [slowJet_radial]
      split
      · exact hQb i (by omega)
      · simp only [abs_zero]
        positivity
    · simpa only [inwardSlowMixedJet, F, U, radialCut_eq] using (htaper P T hε hε₁ hB ha₀.le hb w i (by omega) t ht.1 y).2
  have hK := radialCut_one_le hε hε₁
  have hX : 1 ≤ 2 * radialCut ε := by linarith only [hK]
  have herror := slowJet_mul_radial_bound l w y ht.1 (ha₀.le.trans ht.1) ht.2 hX
    (contDiffOn_inward_scaledSphereWord hW w y) hWb
  have hscale : radialCut ε * ε ^ (2 : ℝ) ≤ ε ^ (3 / 2 : ℝ) := by
    rw [radialCut_eq, ← Real.rpow_add hε]
    apply Real.rpow_le_rpow_of_exponent_ge hε hε₁
    norm_num
  let V (p : ℝ × Space) := ∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) * (p.1 *
    (radialProfileVelocity c ℓ p.1 (j + 2) + inwardGraphRadial a (H j) p))
  have hV : ContDiffOn ℝ ∞ V (Ici a ×ˢ univ) := by
    apply ContDiffOn.sum
    intro j _
    apply contDiffOn_const.mul (contDiff_fst.contDiffOn.mul _)
    exact ((contDiff_radialProfileVelocity c ℓ (j + 2)).comp contDiff_fst).contDiffOn.add
      (contDiffOn_inwardGraphRadial (T.slow () j).smooth)
  have hVe : EqOn (fun k (x : UnitSphere) ↦ V (k, x))
      (fun k x ↦ ∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) *
        (k * inwardRealSlowVelocity a c ℓ H (j + 2) k (x : Space))) (Ici a) := by
    intro k hk
    funext x
    exact Finset.sum_congr rfl fun j _ ↦ congrArg (fun z ↦ ε ^ (j + 2) * (k * z))
      (congrFun ((inwardRealSlowVelocity_eq_radial_add_graphRadial c ℓ H
        (by omega : 2 ≤ j + 2) (T.slow () (j + 2 - 2)).smooth) hk) x).symm
  have he : EqOn (inwardTaperedSlowArgument P T r ε (radialCut ε) Gb)
      (fun k x ↦ V (k, x) + k * W (k, x)) (Ici a) := by
    intro k hk
    funext x
    exact (congrFun (inwardTaperedSlowArgument_eq_retained_add_errors P T hc ℓ ε (radialCut ε)
      hm hGb ha₀ hk) x).trans (congrArg (· + k * W (k, (x : Space))) (congrFun (hVe hk) x).symm)
  rw [slowJet_congr he ht.1, slowJet_add (G := fun p ↦ p.1 * W p)
    hV (contDiff_fst.contDiffOn.mul hW) ht.1, slowJet_congr hVe ht.1, add_mul]
  apply (abs_add_le _ _).trans (add_le_add hret (herror.trans ?_))
  calc
    _ = (2 ^ l * 2 * (R + S + A * B)) * (radialCut ε * ε ^ (2 : ℝ)) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : l ≤ n + 1)) (by norm_num))
      (by positivity)) hscale (by positivity) (by positivity)


/-- At any positive radial Taylor degree the same physical-scale histories
supply the coefficient budgets and the exact tapered argument budget.
The constants are uniform in the family parameter, on the whole closed slab. -/
theorem exists_physical_scale_inwardSlowVelocity_mixedJet_bounds
    {N Λ : ℕ} (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) {m : ℕ} (hm : 0 < m)
    (d : ℝ) (hd : 1 ≤ d) : (by
  exact
      let hN₀ : 0 < N := (Nat.zero_lt_succ 56033279).trans_le hN
      let r := 2 * m - 2
      ∃ (aStar : ℝ) (c : ℕ → ℝ) (ε₀ : ℝ), 0 < ε₀ ∧
        let ℓ := (aStar / 16) / ((Λ : ℝ) ^ 2 * N)
        0 < ℓ ∧ c 0 = 1 ∧
        let I := Ioo (0 : ℝ) ε₀
        let ε : I → ℝ := Subtype.val
        let a := fun u : I ↦ 1 - ε u ^ (1 / 8 : ℝ)
        let D := fun u : I ↦ ε u ^ (-1 / 256 : ℝ)
        ∃ exponent : I → ℕ,
          let α := fun u : I ↦ 2 / ((exponent u : ℝ) - 1)
          let J := fun u : I ↦ nullSphereRadius (α u * (ε u ^ 2 * ℓ))
          ∃ (P : ∀ u : I, InwardPacketData N Λ aStar (J u) (D u) d)
            (p : ∀ u k, InitialProfile (a u) (incidentLabels hN₀ hΛ) ((P u).envelope k))
            (S : ∀ u : I, ℕ → InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count))
            (v : I → ℝ → ℝ),
            (∀ u : I, InwardSequenceStage.History (fun _ : Unit ↦ P u)
              (fun _ ↦ ε u ^ (-1 / 128 : ℝ)) hN₀ hΛ (fun _ ↦ p u) c ℓ r (S u)) ∧
            (∀ u : I, ContDiff ℝ ∞ (v u) ∧ Function.Odd (v u) ∧ v u 0 = 0 ∧
              deriv (v u) 0 = 2 * (1 - α u) / 3 ∧
              ∀ t : ℝ, 0 < t → HasDerivAt (v u) (radialField (α u) t (v u t)) t) ∧
            (∀ i : ℕ, 2 ≤ i → i ≤ r + 2 → ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ u : I,
              ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n →
              ∀ t ∈ Icc (a u) (2 * radialCut (ε u)), ∀ y : UnitSphere,
              |inwardSlowMixedJet (a u) (J u) l w (fun k x ↦
                k * inwardRealSlowVelocity (a u) c ℓ (fun j ↦ ((S u r).slow () j).value) i k x)
                t y| ≤ C * ε u ^ (-(i : ℝ) / 4)) ∧
            (∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∃ δ > (0 : ℝ), ∀ u : I, ε u < δ →
              ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n + 1 →
              ∀ t ∈ Icc (a u) (2 * radialCut (ε u)), ∀ y : UnitSphere,
              |inwardSlowMixedJet (a u) (J u) l w
                (inwardTaperedSlowArgument (P u) (S u r) r (ε u) (radialCut (ε u))
                  (inwardRadialPotential (α u) (ε u ^ 2 * ℓ) (v u))) t y|
                ≤ C * ε u ^ (3 / 2 : ℝ))) := by
  intro hN₀ r
  have hr : 2 * m = r + 2 := by dsimp [r]; omega
  obtain ⟨aStar, c, ε₀, hε₀, _, _, hℓ, hc, _, hrec, exponent, _, hscales,
    P, p, _, S, _, _, _, _, hist, _, hbounds, _⟩ :=
    exists_uniform_inward_singleton_histories_physical_scale hN hΛ r d hd
  let I := Ioo (0 : ℝ) ε₀
  let ε : I → ℝ := Subtype.val
  let ℓ := (aStar / 16) / ((Λ : ℝ) ^ 2 * N)
  let a := fun u : I ↦ 1 - ε u ^ (1 / 8 : ℝ)
  let α := fun u : I ↦ 2 / ((exponent u : ℝ) - 1)
  let J := fun u : I ↦ nullSphereRadius (α u * (ε u ^ 2 * ℓ))
  have hε (u : I) : 0 < ε u := u.property.1
  have hε₁ (u : I) : ε u ≤ 1 := (hscales u).2.2.2.2.2.1
  have ha (u : I) : 1 / 2 ≤ a u := (hscales u).2.2.2.2.2.2.2.2.2.1.1
  have hα (u : I) : 0 < α u := (hscales u).2.2.2.1
  have hαhalf (u : I) : α u < 1 / 2 := by
    have hfive : (5 : ℝ) < (exponent u : ℝ) := Nat.cast_lt.mpr (hscales u).2.1
    have hden : 0 < (exponent u : ℝ) - 1 := by linarith only [hfive]
    exact (div_lt_iff₀ hden).2 (by linarith only [hfive])
  choose v hv ho hz hd₀ hf hvb using fun u : I ↦
    exists_regular_radial_slope (hα u) ((hαhalf u).trans (by norm_num))
  refine ⟨aStar, c, ε₀, hε₀, hℓ, hc, exponent, P, p, S, v, hist,
    fun u ↦ ⟨hv u, ho u, hz u, hd₀ u, fun t ht ↦ hf u t ht.ne'⟩, ?_, ?_⟩
  · intro i hi hir n
    obtain ⟨B, hB, _, hb⟩ := hbounds (n + 1) 0 0 0
    obtain ⟨C, hC, h⟩ := exists_inwardRealSlowVelocity_mixedJet_bound c ℓ i n hi hB
    refine ⟨C, hC, fun u ↦ h (J := J u) (hε u) (hε₁ u)
      (by linarith only [ha u]) (fun j ↦ ((S u r).slow () j).value)
      ((S u r).slow () (i - 2)).smooth ?_⟩
    intro l w hl t ht y
    simpa only [pow_zero, div_one] using hb r le_rfl u (i - 2) (by omega) l w hl t ht y
  · intro n
    obtain ⟨b, h⟩ := exists_eventually_inwardTaperedSlowArgument_mixedJet_bound hc hrec hℓ hr n
    obtain ⟨B, hB, _, hb⟩ := hbounds (2 * (n + 1) + 1) 0 b 0
    obtain ⟨C, hC, h⟩ := h B hB
    obtain ⟨δ, hδ, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
    refine ⟨C, hC, δ, hδ, fun u hu ↦ ?_⟩
    have hround := (hscales u).2.2.2.2.1
    refine h (show ε u ∈ Ioo 0 δ from ⟨hε u, hu⟩) (α u) (hα u) (hαhalf u)
      hround (v u) (hv u) (fun t ht ↦ ?_) (fun t ht ↦ (hvb u t ht).2.2.2.2.2)
      (P u) (S u r) (ha u) (hb r le_rfl u)
    obtain ⟨hpos, hlt, heq, hder, _, _⟩ := hvb u t ht
    exact ⟨(hv u).differentiable (by simp) t, hpos, hlt, hder, heq⟩

end

end NLW
