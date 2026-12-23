module

public import NLW.Angular.LabelRapidIntegral

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform estimates for fixed-label damped integration

Translating the initial time to zero lets one use a single jet estimate for
the entire family. A source loss that is constant in time and label carries
through the estimate as the same scalar factor.
-/

public section

open Set
open scoped ContDiff Pointwise

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Translating the time argument to start at zero preserves the damping kernel
and leaves the label fixed. -/
theorem labelDampedIntegral_translate_time (b a : ℝ) (g : ℝ × E → ℝ) :
    labelDampedIntegral b 0 (fun p ↦ g (p.1 + a, p.2)) =
      fun p ↦ labelDampedIntegral b a g (p.1 + a, p.2) := by
  funext p
  unfold labelDampedIntegral dampedIntegral
  change (∫ s in (0 : ℝ)..p.1, Real.exp (-b * (p.1 - s)) * g (s + a, p.2)) = _
  simp only [show ∀ s : ℝ, p.1 - s = p.1 + a - (s + a) from fun s ↦ by ring]
  rw [intervalIntegral.integral_comp_add_right (f := fun s ↦
    Real.exp (-b * (p.1 + a - s)) * g (s, p.2)), zero_add]

private theorem iteratedFDerivWithin_translate_time (a : ℝ) (g : ℝ × E → ℝ)
    (n : ℕ) (p : ℝ × E) :
    iteratedFDerivWithin ℝ n (fun q ↦ g (q.1 + a, q.2)) (Ici 0 ×ˢ univ) p =
      iteratedFDerivWithin ℝ n g (Ici a ×ˢ univ) (p.1 + a, p.2) := by
  have hset : (a, (0 : E)) +ᵥ (Ici (0 : ℝ) ×ˢ (univ : Set E)) = Ici a ×ˢ univ := by
    ext q
    simp only [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub,
      mem_prod, mem_Ici, mem_univ, and_true]
    exact sub_nonneg
  have hadd (q : ℝ × E) : q + (a, (0 : E)) = (q.1 + a, q.2) := by
    rcases q with ⟨t, z⟩
    rw [Prod.mk_add_mk, add_zero]
  simpa only [hset, hadd] using
    (iteratedFDerivWithin_comp_add_right (𝕜 := ℝ) (f := g) (s := Ici 0 ×ˢ univ)
      n (a, (0 : E)) p)

/-- A common bound on the weighted source jets through order n controls the
weighted integral jet of order n. For fixed damping, derivative order, and
time weight exponent, one constant works for every initial time in [0, 1],
every nonnegative label weight, and every smooth source. -/
theorem exists_uniform_norm_iteratedFDerivWithin_labelDampedIntegral_le {b : ℝ}
    (hb : 0 < b) (j n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : ℝ} {g : ℝ × E → ℝ} {W : E → ℝ} {M : ℝ},
      a ∈ Icc (0 : ℝ) 1 → ContDiffOn ℝ ∞ g (Ici a ×ˢ univ) →
      (∀ z, 0 ≤ W z) → 0 ≤ M →
      (∀ k ≤ n, ∀ p ∈ Ici a ×ˢ univ,
        (W p.2 * (1 + |p.1|) ^ j) * ‖iteratedFDerivWithin ℝ k g (Ici a ×ˢ univ) p‖ ≤ M) →
      ∀ p ∈ Ici a ×ˢ univ,
        (W p.2 * (1 + |p.1|) ^ j) *
          ‖iteratedFDerivWithin ℝ n (labelDampedIntegral b a g) (Ici a ×ˢ univ) p‖ ≤ C * M := by
  obtain ⟨K, hK, hbound⟩ :=
    exists_norm_iteratedFDerivWithin_labelDampedIntegral_le (E := E) 0 hb j n
  refine ⟨2 ^ j * K, mul_nonneg (pow_nonneg (by norm_num) _) hK, ?_⟩
  intro a g W M ha hg hW hM hsource p hp
  have ha₀ : 0 ≤ a := ha.1
  have ha₁ : a ≤ 1 := ha.2
  let G (q : ℝ × E) := g (q.1 + a, q.2)
  have hG : ContDiffOn ℝ ∞ G (Ici 0 ×ˢ univ) := by
    have hshift : ContDiff ℝ ∞ (fun q : ℝ × E ↦ (q.1 + a, q.2)) :=
      (contDiff_fst.add contDiff_const).prodMk contDiff_snd
    exact hg.comp hshift.contDiffOn (fun q hq ↦
      ⟨le_add_of_nonneg_left (show 0 ≤ q.1 from hq.1), mem_univ _⟩)
  have hsource₀ (k : ℕ) (hk : k ≤ n) (q : ℝ × E) (hq : q ∈ Ici 0 ×ˢ univ) :
      (W q.2 * (1 + |q.1|) ^ j) *
        ‖iteratedFDerivWithin ℝ k G (Ici 0 ×ˢ univ) q‖ ≤ M := by
    have hq₀ : 0 ≤ q.1 := hq.1
    have hqₐ : a ≤ q.1 + a := le_add_of_nonneg_left hq₀
    have hweight : (1 + |q.1|) ^ j ≤ (1 + |q.1 + a|) ^ j := by
      rw [abs_of_nonneg hq₀, abs_of_nonneg (ha₀.trans hqₐ)]
      exact pow_le_pow_left₀ (add_nonneg zero_le_one hq₀)
        (add_le_add le_rfl (le_add_of_nonneg_right ha₀)) j
    dsimp only [G]
    rw [iteratedFDerivWithin_translate_time]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hweight (hW _))
      (norm_nonneg _)).trans (hsource k hk (q.1 + a, q.2) ⟨hqₐ, mem_univ _⟩)
  let q : ℝ × E := (p.1 - a, p.2)
  have hpₐ : a ≤ p.1 := hp.1
  have hq₀ : 0 ≤ q.1 := sub_nonneg.mpr hpₐ
  have hq : q ∈ Ici 0 ×ˢ univ := ⟨hq₀, mem_univ _⟩
  have hjet := hbound hG hW hM hsource₀ q hq
  dsimp only [G] at hjet
  rw [labelDampedIntegral_translate_time, iteratedFDerivWithin_translate_time] at hjet
  have hqp : (q.1 + a, q.2) = p := by
    simp only [q, sub_add_cancel, Prod.eta]
  rw [hqp] at hjet
  have hweight : (1 + |p.1|) ^ j ≤ 2 ^ j * (1 + |q.1|) ^ j := by
    rw [← mul_pow, abs_of_nonneg (ha₀.trans hpₐ), abs_of_nonneg hq₀]
    apply pow_le_pow_left₀ (add_nonneg zero_le_one (ha₀.trans hpₐ))
    change 1 + p.1 ≤ 2 * (1 + (p.1 - a))
    have hdiff : 0 ≤ p.1 - a := hq₀
    linarith only [ha₁, hdiff]
  let D := iteratedFDerivWithin ℝ n (labelDampedIntegral b a g) (Ici a ×ˢ univ) p
  calc
    (W p.2 * (1 + |p.1|) ^ j) * ‖D‖ ≤
        (W p.2 * (2 ^ j * (1 + |q.1|) ^ j)) * ‖D‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hweight (hW _)) (norm_nonneg _)
    _ = 2 ^ j * ((W q.2 * (1 + |q.1|) ^ j) * ‖D‖) := by
      rw [show q.2 = p.2 from rfl]
      ring
    _ ≤ 2 ^ j * (K * M) := mul_le_mul_of_nonneg_left hjet (pow_nonneg (by norm_num) _)
    _ = _ := (mul_assoc _ _ _).symm

/-- Uniform rapid source bounds over a family with initial times in [1/2, 1]
give smooth damped integrals and uniform rapid bounds for every joint within jet,
including at the initial times. Each scalar loss L i carries through as the same
factor, and the label weights may vary across the family. -/
theorem uniform_rapid_labelDampedIntegral {ι : Type*} {a L : ι → ℝ} {b : ℝ}
    {g : ι → ℝ × E → ℝ} {W : ι → E → ℝ} (hb : 0 < b)
    (ha : ∀ i, a i ∈ Icc (1 / 2 : ℝ) 1) (hL : ∀ i, 1 ≤ L i)
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) (Ici (a i) ×ˢ univ))
    (hW : ∀ i z, 0 ≤ W i z)
    (hsource : ∀ n j : ℕ, ∃ M : ℝ, ∀ i, ∀ p ∈ Ici (a i) ×ˢ univ,
      (W i p.2 * (1 + |p.1|) ^ j) *
        ‖iteratedFDerivWithin ℝ n (g i) (Ici (a i) ×ˢ univ) p‖ ≤ M * L i) :
    (∀ i, ContDiffOn ℝ ∞ (labelDampedIntegral b (a i) (g i)) (Ici (a i) ×ˢ univ)) ∧
      ∀ n j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ p ∈ Ici (a i) ×ˢ univ,
        (W i p.2 * (1 + |p.1|) ^ j) *
          ‖iteratedFDerivWithin ℝ n (labelDampedIntegral b (a i) (g i))
            (Ici (a i) ×ˢ univ) p‖ ≤ C * L i := by
  refine ⟨fun i ↦ contDiffOn_labelDampedIntegral (hg i), fun n j ↦ ?_⟩
  have hL₀ (i : ι) : 0 ≤ L i := zero_le_one.trans (hL i)
  have hfinite (m : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ k ≤ m, ∀ i, ∀ p ∈ Ici (a i) ×ˢ univ,
      (W i p.2 * (1 + |p.1|) ^ j) *
        ‖iteratedFDerivWithin ℝ k (g i) (Ici (a i) ×ˢ univ) p‖ ≤ M * L i := by
    induction m with
    | zero =>
      obtain ⟨M, hM⟩ := hsource 0 j
      refine ⟨max 0 M, le_max_left _ _, fun k hk i p hp ↦ ?_⟩
      rw [Nat.eq_zero_of_le_zero hk]
      exact (hM i p hp).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hL₀ i))
    | succ m ih =>
      obtain ⟨B, hB₀, hB⟩ := ih
      obtain ⟨M, hM⟩ := hsource (m + 1) j
      refine ⟨max B M, hB₀.trans (le_max_left _ _), fun k hk i p hp ↦ ?_⟩
      rcases Nat.eq_or_lt_of_le hk with rfl | hk
      · exact (hM i p hp).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hL₀ i))
      · exact (hB k (Nat.le_of_lt_succ hk) i p hp).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (hL₀ i))
  obtain ⟨M, hM, hfinite⟩ := hfinite n
  obtain ⟨K, hK, hbound⟩ :=
    exists_uniform_norm_iteratedFDerivWithin_labelDampedIntegral_le (E := E) hb j n
  refine ⟨K * M, mul_nonneg hK hM, fun i p hp ↦ ?_⟩
  have hai : a i ∈ Icc (0 : ℝ) 1 :=
    ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans (ha i).1, (ha i).2⟩
  exact (hbound hai (hg i) (hW i) (mul_nonneg hM (hL₀ i))
    (fun k hk q hq ↦ hfinite k hk i q hq) p hp).trans_eq (mul_assoc _ _ _).symm

/-- The uniform family estimate with independent polynomial weights in time and
distance to each member's reference support. This applies in particular to the
Jacobian-weighted sources of forced Burgers characteristics. -/
theorem uniform_profile_rapid_labelDampedIntegral {ι : Type*}
    {a L : ι → ℝ} {b : ℝ} {S : ι → Set (ℝ × ℝ)}
    {g : ι → ℝ × (ℝ × ℝ) × ℝ → ℝ} (hb : 0 < b)
    (ha : ∀ i, a i ∈ Icc (1 / 2 : ℝ) 1) (hL : ∀ i, 1 ≤ L i)
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) (Ici (a i) ×ˢ univ))
    (hsource : ∀ n j c : ℕ, ∃ M : ℝ, ∀ i, ∀ p ∈ Ici (a i) ×ˢ univ,
      profileSlowWeight (S i) j c (p.1, p.2.1) *
        ‖iteratedFDerivWithin ℝ n (g i) (Ici (a i) ×ˢ univ) p‖ ≤ M * L i) :
    (∀ i, ContDiffOn ℝ ∞ (labelDampedIntegral b (a i) (g i)) (Ici (a i) ×ˢ univ)) ∧
      ∀ n j c : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ p ∈ Ici (a i) ×ˢ univ,
        profileSlowWeight (S i) j c (p.1, p.2.1) *
          ‖iteratedFDerivWithin ℝ n (labelDampedIntegral b (a i) (g i))
            (Ici (a i) ×ˢ univ) p‖ ≤ C * L i := by
  refine ⟨fun i ↦ contDiffOn_labelDampedIntegral (hg i), fun n j c ↦ ?_⟩
  let W (i : ι) (z : (ℝ × ℝ) × ℝ) := (1 + Metric.infDist z.1 (S i)) ^ c
  have hW (i : ι) (z : (ℝ × ℝ) × ℝ) : 0 ≤ W i z :=
    pow_nonneg (add_nonneg zero_le_one Metric.infDist_nonneg) _
  have hweight (i : ι) (p : ℝ × (ℝ × ℝ) × ℝ) (k : ℕ) :
      W i p.2 * (1 + |p.1|) ^ k = profileSlowWeight (S i) k c (p.1, p.2.1) := by
    unfold W profileSlowWeight
    exact mul_comm _ _
  have hbound (m k : ℕ) : ∃ M : ℝ, ∀ i, ∀ p ∈ Ici (a i) ×ˢ univ,
      (W i p.2 * (1 + |p.1|) ^ k) *
        ‖iteratedFDerivWithin ℝ m (g i) (Ici (a i) ×ˢ univ) p‖ ≤ M * L i := by
    obtain ⟨M, hM⟩ := hsource m k c
    exact ⟨M, fun i p hp ↦ hweight i p k ▸ hM i p hp⟩
  obtain ⟨C, hC₀, hC⟩ := (uniform_rapid_labelDampedIntegral hb ha hL hg hW hbound).2 n j
  exact ⟨C, hC₀, fun i p hp ↦ hweight i p j ▸ hC i p hp⟩

end NLW
