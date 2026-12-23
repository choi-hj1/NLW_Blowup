module

public import NLW.Angular.InwardSequence

import NLW.Angular.InwardVaryFast
import NLW.Angular.InwardVaryHeat
import Mathlib.Tactic.Positivity

/-! # Uniform weighted jets for inward histories with varying starts -/

public section

open Set
open scoped BigOperators

namespace NLW.InwardSequenceStage

open SlowProfile

/-- A family of singleton histories, each at its own start, has a common jet budget
throughout the finite history. The inputs bound the three initial fast coefficients and
the initial spherical background. The fast estimate includes the partial top coefficient
of each stage and uses the scale-one time weight and the distance weight for `K`.
Taking `K u k = tsupport ((P u).envelope k)` and time weight zero gives the fast
budget used in the exterior slab estimate. -/
theorem History.exists_uniform_weighted_jets_of_varying_starts
    {ι : Type*} {a J D d D₁ : ι → ℝ} {aStar : ℝ} {N Λ M : ℕ}
    {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ}
    (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
    {p : ∀ u k, InitialProfile (a u) (incidentLabels hN hΛ) ((P u).envelope k)}
    {S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count)}
    (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
      (fun _ ↦ p u) c ℓ M (S u))
    (ha : ∀ u, a u ∈ Icc (1 / 2 : ℝ) 1)
    (hD : ∀ u, 1 ≤ D u) (hJ : ∀ u, 12 * D u ≤ J u) (hD₁ : ∀ u, 1 ≤ D₁ u)
    (B : ℕ → ℝ)
    (hB : ∀ u k n y, ‖iteratedFDeriv ℝ n ((P u).envelope k) y‖ ≤ B n)
    (K : ∀ u, Fin (P u).count → Set (ℝ × ℝ))
    (hfast₀ : ∀ n j b s : ℕ, ∃ C ≥ (0 : ℝ), ∀ u k m, m ≤ 2 →
      ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain (a u),
        profileSlowWeight (K u k) b s z * ((S u 0).fast () k m).jetSeminorm l w z ≤
          C * D₁ u ^ (8 * m))
    (hslow₀ : ∀ n b : ℕ, ∃ C ≥ (0 : ℝ), ∀ u l (w : List (Fin 3 × Fin 3)),
      l + w.length ≤ n → ∀ t ≥ a u, ∀ y : UnitSphere,
        |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin l
          (fun s ↦ ((S u 0).slow () 0).value (s, x)) (Ici (a u)) t) y| ≤
          C * D₁ u ^ 2 / (1 + t / D₁ u ^ 2) ^ b) :
    ∀ n j b s : ℕ, ∃ C ≥ (0 : ℝ),
      (∀ r ≤ M, ∀ u k m, m ≤ r + 2 → ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain (a u),
        profileSlowWeight (K u k) b s z * ((S u r).fast () k m).jetSeminorm l w z ≤
          C * D₁ u ^ (8 * m)) ∧
      (∀ r ≤ M, ∀ u m, m ≤ r → ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n →
        ∀ t ≥ a u, ∀ y : UnitSphere,
          |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin l
            (fun s ↦ ((S u r).slow () m).value (s, x)) (Ici (a u)) t) y| ≤
            C * D₁ u ^ (8 * m + 2) / (1 + t / D₁ u ^ 2) ^ b) := by
  classical
  have ha₀ (u : ι) : 0 ≤ a u := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (ha u).1
  let fast (r n j b s : ℕ) (C : ℝ) : Prop :=
    ∀ u k m, m ≤ r + 2 → ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain (a u),
      profileSlowWeight (K u k) b s z * ((S u r).fast () k m).jetSeminorm l w z ≤
        C * D₁ u ^ (8 * m)
  let slow (r n b : ℕ) (C : ℝ) : Prop :=
    ∀ u m, m ≤ r → ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n →
      ∀ t ≥ a u, ∀ y : UnitSphere,
        |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin l
          (fun s ↦ ((S u r).slow () m).value (s, x)) (Ici (a u)) t) y| ≤
          C * D₁ u ^ (8 * m + 2) / (1 + t / D₁ u ^ 2) ^ b
  have stages (r : ℕ) (hr : r ≤ M) :
      (∀ n j b s, ∃ C ≥ (0 : ℝ), fast r n j b s C) ∧
      (∀ n b, ∃ C ≥ (0 : ℝ), slow r n b C) := by
    induction r with
    | zero =>
      refine ⟨hfast₀, fun n b ↦ ?_⟩
      obtain ⟨C, hC, h₀⟩ := hslow₀ n b
      refine ⟨C, hC, ?_⟩
      intro u m hm l w hl t ht y
      obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
      exact h₀ u l w hl t ht y
    | succ r ih =>
      obtain ⟨hfast, hslow⟩ := ih (Nat.le_of_succ_le hr)
      have step (u : ι) := (hist u).step r (Nat.lt_of_succ_le hr)
      have hscaleOne (n b : ℕ) : ∃ C ≥ (0 : ℝ), ∀ u k m, m ≤ r + 2 →
          ∀ l ≤ n, ∀ w ≤ 1, ∀ z : profileDomain (a u),
            ((S u r).fast () k m).jetSeminorm l w z ≤ C * D₁ u ^ (8 * m) / (1 + z.val.1) ^ b := by
        obtain ⟨C, hC, hweighted⟩ := hfast n 1 b 0
        refine ⟨C, hC, ?_⟩
        intro u k m hm l hl w hw z
        have hz := (ha₀ u).trans z.property.1
        apply (le_div_iff₀ (by positivity)).2
        rw [mul_comm]
        simpa only [profileSlowWeight, abs_of_nonneg hz, pow_zero, mul_one] using
          hweighted u k m hm l hl w hw z
      have hnextSlow : ∀ n b, ∃ C ≥ (0 : ℝ), slow (r + 1) n b C :=
        (exists_uniform_slow_jets_next_of_varying_starts P ha₀ hD hJ hD₁ step hscaleOne hslow).1
      refine ⟨?_, hnextSlow⟩
      exact exists_uniform_weighted_fast_jets_of_varying_step P (p := p) K ha hD hJ hD₁ B hB
        (fun u k ↦ ((hist u).bounds r (Nat.le_of_succ_le hr)).leading () k) step hfast hnextSlow
  intro n j b s
  choose F hF hf using fun r : Fin (M + 1) ↦
    (stages r (Nat.le_of_lt_succ r.isLt)).1 n j b s
  choose H hH hh using fun r : Fin (M + 1) ↦
    (stages r (Nat.le_of_lt_succ r.isLt)).2 n b
  let C := ∑ r : Fin (M + 1), (F r + H r)
  have hC : 0 ≤ C := Finset.sum_nonneg fun r _ ↦ add_nonneg (hF r) (hH r)
  have hsum (r : Fin (M + 1)) : F r + H r ≤ C :=
    Finset.single_le_sum (fun i _ ↦ add_nonneg (hF i) (hH i)) (Finset.mem_univ r)
  refine ⟨C, hC, ?_, ?_⟩
  · intro r hr u k m hm l hl w hw z
    let i : Fin (M + 1) := ⟨r, Nat.lt_succ_of_le hr⟩
    have hle := (le_add_of_nonneg_right (hH i)).trans (hsum i)
    exact (hf i u k m hm l hl w hw z).trans
      (mul_le_mul_of_nonneg_right hle (pow_nonneg (zero_le_one.trans (hD₁ u)) _))
  · intro r hr u m hm l w hl t ht y
    let i : Fin (M + 1) := ⟨r, Nat.lt_succ_of_le hr⟩
    have hle := (le_add_of_nonneg_left (hF i)).trans (hsum i)
    have ht₀ := (ha₀ u).trans ht
    exact (hh i u m hm l w hl t ht y).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hle (pow_nonneg (zero_le_one.trans (hD₁ u)) _)) (by positivity))

end NLW.InwardSequenceStage
