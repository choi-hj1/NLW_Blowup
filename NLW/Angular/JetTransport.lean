module

public import NLW.Angular.CoordinateJets
public import NLW.Angular.LatticeTransport
public import NLW.Angular.ProfileTail

import NLW.Angular.DampedWord
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Quantitative mixed slow jets of lattice damped transport

Spatial differentiation passes through the characteristic integral. The damped
transport equation then trades time derivatives for spatial and source derivatives.
The estimates include the initial slice and preserve the source amplitude.
-/

public section

open Set
open scoped ContDiff

namespace NLW

private theorem lattice_transport_jet_factor_le (Λ : ℕ) (m : WaveLattice) :
    1 + |planarNormSq (latticeVelocity Λ m.1)| + 2 * ‖latticeVelocity Λ m.1‖ ≤
      (1 + (Λ : ℝ) / 2) ^ 2 * latticeWeight m ^ 4 := by
  let v := latticeVelocity Λ m.1
  let W := latticeWeight m
  let d := (Λ : ℝ) / 2
  have hW₂ : 1 ≤ W ^ 2 := one_le_pow₀ (one_le_lattice_weight m)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hv : ‖v‖ ≤ d * W ^ 2 := norm_lattice_velocity_le Λ m.1 m.2
  have hv₂ : |planarNormSq v| ≤ (d * W ^ 2) ^ 2 := by
    have hb : 0 ≤ planarNormSq v := by unfold planarNormSq; positivity
    rw [abs_of_nonneg hb, ← Real.sq_sqrt hb]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (sqrt_planar_norm_sq_lattice_velocity_le Λ m.1 m.2) 2
  have hs : 1 + d * W ^ 2 ≤ (1 + d) * W ^ 2 := by
    rw [add_mul, one_mul]
    exact add_le_add_left hW₂ _
  change 1 + |planarNormSq v| + 2 * ‖v‖ ≤ (1 + d) ^ 2 * W ^ 4
  calc
    _ ≤ 1 + (d * W ^ 2) ^ 2 + 2 * (d * W ^ 2) :=
      add_le_add (add_le_add_right hv₂ _) (mul_le_mul_of_nonneg_left hv (by positivity))
    _ = (1 + d * W ^ 2) ^ 2 := by ring
    _ ≤ ((1 + d) * W ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hs 2
    _ = _ := by rw [mul_pow, ← pow_mul]

private theorem exists_lattice_transport_bound_on_slab (j h : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Λ : ℕ} {a e A : ℝ} {q : ℤ} {ρ : (ℝ × ℝ) → ℝ}
        {g : WaveLattice → ProfilePoint → ℝ},
        0 < Λ → 0 ≤ a → 0 ≤ A → LipschitzWith 1 ρ → (∀ y, 0 ≤ ρ y) →
        (∀ m, m.1 ≠ 0 → ContinuousOn (g m) (profileDomain a)) →
        (∀ m, m.1 ≠ 0 → ∀ z : ProfilePoint, z.1 ∈ Icc a e →
          ((1 + z.1) ^ j * (1 + ρ z.2) ^ h * latticeWeight m ^ (q + 2 * (h : ℤ))) *
            |g m z| ≤ A) →
        ∀ m, m.1 ≠ 0 → ∀ z : ProfilePoint, z.1 ∈ Icc a e →
          ((1 + z.1) ^ j * (1 + ρ z.2) ^ h * latticeWeight m ^ q) *
            |latticeDampedTransport Λ a g m z| ≤ C * (1 + (Λ : ℝ) / 2) ^ h * A := by
  obtain ⟨C, hC, htransport⟩ := exists_nonneg_abs_latticeDampedTransport_mul_weights_le j h
  refine ⟨C, hC, ?_⟩
  intro Λ a e A q ρ g hΛ ha hA hρ hρ₀ hg hsource m hm z hz
  let r (x : ProfilePoint) : ProfilePoint := (max a x.1, x.2)
  have hr : Continuous r := (continuous_const.max continuous_fst).prodMk continuous_snd
  have hmaps : MapsTo r univ (profileDomain a) :=
    fun x _ ↦ ⟨le_max_left a x.1, mem_univ _⟩
  have hr_eq (x : ProfilePoint) (hx : a ≤ x.1) : r x = x :=
    Prod.ext (max_eq_right hx) rfl
  have hg' (u : WaveLattice) (hu : u.1 ≠ 0) : Continuous (g u ∘ r) :=
    continuousOn_univ.mp ((hg u hu).comp hr.continuousOn hmaps)
  have hsource' (u : WaveLattice) (hu : u.1 ≠ 0) (t : ℝ) (ht : t ∈ Icc a e)
      (y : ℝ × ℝ) :
      |(g u ∘ r) (t, y)| * (1 + t) ^ j * (1 + ρ y) ^ h *
        latticeWeight u ^ (q + 2 * (h : ℤ)) ≤ A := by
    rw [Function.comp_apply, hr_eq (t, y) ht.1]
    have htbound := hsource u hu (t, y) ht
    dsimp only at htbound
    exact (le_of_eq (by ac_rfl)).trans htbound
  have heq : latticeDampedTransport Λ a (fun u ↦ g u ∘ r) m z =
      latticeDampedTransport Λ a g m z := by
    unfold latticeDampedTransport dampedTransport dampedIntegral
    apply intervalIntegral.integral_congr
    intro t ht
    have hat : a ≤ t := by simpa only [min_eq_left hz.1] using ht.1
    dsimp only
    rw [Function.comp_apply, hr_eq _ hat]
  have hbound := htransport hΛ ha hA hρ hρ₀ hg' hsource' m hm z.1 hz z.2
  rw [Prod.mk.eta, heq] at hbound
  exact (le_of_eq (by ac_rfl)).trans (hbound.trans_eq (by ac_rfl))

/-- Weighted source jets through order `n` control all mixed derivative orders through
`n` of the zero-data lattice damped transport. The source needs `4 * n + 2 * h`
extra lattice powers. The time weight and the distance weight are preserved. The
constant `C` depends only on the two weight orders, and the explicit factors
give the dependence on frequency scale and jet order. One can take `ρ` to be
the distance to any fixed reference set. -/
theorem exists_mul_norm_iteratedFDerivWithin_latticeDampedTransport_le (j h : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Λ : ℕ} {a e M D₁ b : ℝ} {q : ℤ} {ρ : (ℝ × ℝ) → ℝ}
        {f : WaveLattice → ProfilePoint → ℝ} (n : ℕ),
        0 < Λ → 0 ≤ a → 0 ≤ M → 0 < D₁ → LipschitzWith 1 ρ →
        (∀ y, 0 ≤ ρ y) →
        (∀ m, m.1 ≠ 0 → ContDiffOn ℝ ∞ (f m) (profileDomain a)) →
        (∀ k ≤ n, ∀ m, m.1 ≠ 0 → ∀ z : ProfilePoint, z.1 ∈ Icc a e →
          ((1 + z.1) ^ j * (1 + ρ z.2) ^ h *
            latticeWeight m ^ (q + 4 * (n : ℤ) + 2 * (h : ℤ))) *
            ‖iteratedFDerivWithin ℝ k (f m) (profileDomain a) z‖ ≤ M * D₁ ^ b) →
        ∀ k ≤ n, ∀ m, m.1 ≠ 0 → ∀ z : ProfilePoint, z.1 ∈ Icc a e →
          ((1 + z.1) ^ j * (1 + ρ z.2) ^ h * latticeWeight m ^ q) *
            ‖iteratedFDerivWithin ℝ k (latticeDampedTransport Λ a f m) (profileDomain a) z‖ ≤
            (3 : ℝ) ^ n * (1 + C) * (1 + (Λ : ℝ) / 2) ^ (2 * n + h) * (M * D₁ ^ b) := by
  obtain ⟨C, hC, htransport⟩ := exists_lattice_transport_bound_on_slab j h
  refine ⟨C, hC, ?_⟩
  intro Λ a e M D₁ b q ρ f n hΛ ha hM hD₁ hρ hρ₀ hf hsource k hk m hm z hz
  let A := M * D₁ ^ b
  let L := 1 + (Λ : ℝ) / 2
  let K := (1 + C) * L ^ h * A
  let W := latticeWeight m
  let T := (1 + z.1) ^ j * (1 + ρ z.2) ^ h
  let p : ℤ := q + 4 * (n : ℤ)
  have hA : 0 ≤ A := mul_nonneg hM (Real.rpow_nonneg hD₁.le _)
  have hL : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hW : 1 ≤ W := one_le_lattice_weight m
  have hWp : 0 < W := zero_lt_one.trans_le hW
  have hT : 0 ≤ T := by
    have ht := ha.trans hz.1
    have hy := hρ₀ z.2
    dsimp only [T]
    positivity
  have hz' : z ∈ profileDomain a := ⟨hz.1, mem_univ _⟩
  have hwords (l : ℕ) (hl : l ≤ n) (w : ProfileCoordinateWord l)
      (u : WaveLattice) (hu : u.1 ≠ 0) (x : ProfilePoint) (hx : x.1 ∈ Icc a e) :
      ((1 + x.1) ^ j * (1 + ρ x.2) ^ h * latticeWeight u ^ (p + 2 * (h : ℤ))) *
        |coordinateWordWithin (profileDomain a) (f u) w x| ≤ A := by
    have hx' : x ∈ profileDomain a := ⟨hx.1, mem_univ _⟩
    have ht := ha.trans hx.1
    have hy := hρ₀ x.2
    have hU : 0 < latticeWeight u := zero_lt_one.trans_le (one_le_lattice_weight u)
    rw [← Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (norm_coordinate_word_within_le (hf u hu) w hx')
      (by positivity)).trans (hsource l hl u hu x hx)
  have hsp (l : ℕ) (hl : l ≤ k) (w : ProfileCoordinateWord l) :
      (T * W ^ p) * |latticeDampedTransport Λ a
        (fun u ↦ coordinateWordWithin (profileDomain a) (f u) w) m z| ≤ K := by
    have hcont (u : WaveLattice) (hu : u.1 ≠ 0) :
        ContinuousOn (coordinateWordWithin (profileDomain a) (f u) w) (profileDomain a) :=
      (contDiffOn_directionalWordWithin_profile (hf u hu)
        (fun i ↦ profileCoordinateVector (w i))).continuousOn
    exact (htransport hΛ ha hA hρ hρ₀ hcont (hwords l (hl.trans hk) w) m hm z hz).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)) hA)
  have hforcing (l : ℕ) (hl : l < k) (w : ProfileCoordinateWord l) :
      (T * W ^ p) * |coordinateWordWithin (profileDomain a) (f m) w z| ≤ K := by
    have hw : W ^ p ≤ W ^ (p + 2 * (h : ℤ)) :=
      zpow_le_zpow_right₀ hW (le_add_of_nonneg_right (by positivity))
    have hAK : A ≤ K := by
      apply le_mul_of_one_le_left hA
      exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hC) (one_le_pow₀ hL)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hT)
      (abs_nonneg _)).trans ((hwords l (hl.le.trans hk) w m hm z hz).trans hAK)
  let v := latticeVelocity Λ m.1
  have hjet := mul_norm_iteratedFDerivWithin_dampedTransport_le (le_refl a)
    (planarNormSq v) v (hf m hm) hz' (mul_nonneg hT (zpow_nonneg hWp.le _)) hK
    (fun l hl w _ ↦ hsp l hl w) hforcing
  have hcoef : (1 + |planarNormSq v| + 2 * ‖v‖) ^ k ≤ L ^ (2 * n) * W ^ (4 * n) := by
    calc
      _ ≤ (L ^ 2 * W ^ 4) ^ k :=
        pow_le_pow_left₀ (by positivity) (lattice_transport_jet_factor_le Λ m) k
      _ ≤ (L ^ 2 * W ^ 4) ^ n :=
        pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL) (one_le_pow₀ hW)) hk
      _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul]
  have hbound := hjet.trans (mul_le_mul
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hk)
    (mul_le_mul_of_nonneg_right hcoef hK) (by positivity) (by positivity))
  change (T * W ^ p) *
    ‖iteratedFDerivWithin ℝ k (latticeDampedTransport Λ a f m) (profileDomain a) z‖ ≤
    (3 : ℝ) ^ n * ((L ^ (2 * n) * W ^ (4 * n)) * K) at hbound
  have hp : W ^ p = W ^ q * W ^ (4 * n) := by
    rw [← zpow_natCast, ← zpow_add₀ hWp.ne']
    congr 1
  rw [hp] at hbound
  apply le_of_mul_le_mul_right _ (pow_pos hWp (4 * n))
  change ((T * W ^ q) *
    ‖iteratedFDerivWithin ℝ k (latticeDampedTransport Λ a f m) (profileDomain a) z‖) *
      W ^ (4 * n) ≤ ((3 : ℝ) ^ n * (1 + C) * L ^ (2 * n + h) * A) * W ^ (4 * n)
  rw [pow_add]
  exact (le_of_eq (by ac_rfl)).trans (hbound.trans_eq (by dsimp only [K]; ac_rfl))

/-- Eight extra lattice powers give an absolute sum of the mixed slow jets over
any collection of nonzero angular modes. Here the spatial weight is the distance
to `S`. The factor `profileJetLatticeConstant` is universal for the wave lattice. -/
theorem exists_tsum_weighted_iteratedFDerivWithin_latticeDampedTransport_le (j h : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Λ : ℕ} {a e M D₁ b : ℝ} {q : ℤ} {S : Set (ℝ × ℝ)}
        {f : WaveLattice → ProfilePoint → ℝ} (n : ℕ),
        0 < Λ → 0 ≤ a → 0 ≤ M → 0 < D₁ →
        (∀ m, m.1 ≠ 0 → ContDiffOn ℝ ∞ (f m) (profileDomain a)) →
        (∀ k ≤ n, ∀ m, m.1 ≠ 0 → ∀ z : ProfilePoint, z.1 ∈ Icc a e →
          ((1 + z.1) ^ j * (1 + Metric.infDist z.2 S) ^ h *
            latticeWeight m ^ (q + 8 + 4 * (n : ℤ) + 2 * (h : ℤ))) *
            ‖iteratedFDerivWithin ℝ k (f m) (profileDomain a) z‖ ≤ M * D₁ ^ b) →
        ∀ (B : Set WaveLattice), (∀ m ∈ B, m.1 ≠ 0) →
          ∀ k ≤ n, ∀ z : ProfilePoint, z.1 ∈ Icc a e →
            let term (m : B) :=
              ((1 + z.1) ^ j * (1 + Metric.infDist z.2 S) ^ h * latticeWeight m.val ^ q) *
                ‖iteratedFDerivWithin ℝ k (latticeDampedTransport Λ a f m.val)
                  (profileDomain a) z‖
            Summable term ∧ (∑' m, term m) ≤
              (3 : ℝ) ^ n * (1 + C) * (1 + (Λ : ℝ) / 2) ^ (2 * n + h) *
                (M * D₁ ^ b) * profileJetLatticeConstant := by
  obtain ⟨C, hC, htransport⟩ := exists_mul_norm_iteratedFDerivWithin_latticeDampedTransport_le j h
  refine ⟨C, hC, ?_⟩
  intro Λ a e M D₁ b q S f n hΛ ha hM hD₁ hf hsource B hB k hk z hz term
  let A := (3 : ℝ) ^ n * (1 + C) * (1 + (Λ : ℝ) / 2) ^ (2 * n + h) * (M * D₁ ^ b)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  let major (m : WaveLattice) := A * (latticeWeight m)⁻¹ ^ 8
  have hmajor : Summable major := summable_inv_lattice_weight_pow_eight.mul_left A
  have hmajor₀ (m : WaveLattice) : 0 ≤ major m := by
    have hm : 0 < latticeWeight m := zero_lt_one.trans_le (one_le_lattice_weight m)
    dsimp only [major]
    positivity
  have hterm₀ (m : B) : 0 ≤ term m := by
    have hm : 0 < latticeWeight m.val := zero_lt_one.trans_le (one_le_lattice_weight m.val)
    have ht := ha.trans hz.1
    have hy : 0 ≤ Metric.infDist z.2 S := Metric.infDist_nonneg
    dsimp only [term]
    positivity
  have hle (m : B) : term m ≤ major m.val := by
    have hm : 0 < latticeWeight m.val := zero_lt_one.trans_le (one_le_lattice_weight m.val)
    have hpoint := htransport n hΛ ha hM hD₁ (Metric.lipschitz_infDist_pt S)
      (fun _ ↦ Metric.infDist_nonneg) hf hsource k hk m.val (hB m.val m.property) z hz
    simp only [zpow_add₀ hm.ne', zpow_ofNat] at hpoint
    have hweighted : term m * latticeWeight m.val ^ 8 ≤ A := by
      dsimp only [term]
      exact (le_of_eq (by ring)).trans hpoint
    dsimp only [major]
    rw [inv_pow, ← div_eq_mul_inv]
    exact (le_div_iff₀ (pow_pos hm 8)).2 hweighted
  have hs : Summable term := (hmajor.subtype (· ∈ B)).of_nonneg_of_le hterm₀ hle
  refine ⟨hs, (hs.tsum_le_tsum hle (hmajor.subtype (· ∈ B))).trans ?_⟩
  calc
    (∑' m : B, major m.val) ≤ ∑' m : WaveLattice, major m :=
      Summable.tsum_subtype_le major B hmajor₀ hmajor
    _ = _ := by rw [profileJetLatticeConstant, ← summable_inv_lattice_weight_pow_eight.tsum_mul_left]

end NLW
