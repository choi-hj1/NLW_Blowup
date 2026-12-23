module

public import NLW.Angular.LatticeTransport
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Joint slow and lattice moments of off-line damped transport -/

public section

open scoped ContDiff
open Set

namespace NLW

private theorem contDiff_time_slice {g : ℝ × (ℝ × ℝ) → ℝ}
    (hg : ContDiff ℝ ∞ g) (y : ℝ × ℝ) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ g (t, y)) :=
  hg.comp (contDiff_id.prodMk contDiff_const)

private theorem deriv_dampedTransport_time_slice (b a : ℝ) (v y : ℝ × ℝ)
    {g : ℝ × (ℝ × ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) :
    deriv (fun t : ℝ ↦ dampedTransport b a v g (t, y)) =
      fun t ↦ g (t, y) - b * dampedTransport b a v g (t, y) -
        v.1 * spatialDirectionalDeriv (1, 0) (dampedTransport b a v g) (t, y) -
        v.2 * spatialDirectionalDeriv (0, 1) (dampedTransport b a v g) (t, y) := by
  funext t
  let u := dampedTransport b a v g
  let L := fderiv ℝ u (t, y)
  have hs : HasFDerivAt u L (t, y) :=
    ((contDiff_dampedTransport b a v hg).differentiable (by simp)
    (t, y)).hasFDerivAt
  have ht : HasDerivAt (fun s : ℝ ↦ (s, y)) (1, 0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t y)
  have heq : L (1, v) = g (t, y) - b * u (t, y) :=
    fderiv_dampedTransport b a v (hg.of_le (by simp)) (t, y)
  have hsplit : (1, v) = ((1, 0) : ℝ × (ℝ × ℝ)) +
      v.1 • ((0, (1, 0)) : ℝ × (ℝ × ℝ)) + v.2 • ((0, (0, 1)) : ℝ × (ℝ × ℝ)) := by
    ext <;> simp
  rw [hsplit, map_add, map_add, map_smul, map_smul] at heq
  have htime : deriv (fun s : ℝ ↦ u (s, y)) t = L (1, 0) := by
    have hd : HasDerivAt (u ∘ fun s : ℝ ↦ (s, y)) (L (1, 0)) t :=
      hs.comp_hasDerivAt_of_eq t ht rfl
    exact hd.deriv
  rw [htime]
  change L (1, 0) + v.1 * L (0, (1, 0)) + v.2 * L (0, (0, 1)) =
    g (t, y) - b * u (t, y) at heq
  change L (1, 0) = g (t, y) - b * u (t, y) -
    v.1 * L (0, (1, 0)) - v.2 * L (0, (0, 1))
  linarith only [heq]

private theorem iteratedDeriv_succ_dampedTransport_time_slice (b a : ℝ) (v y : ℝ × ℝ)
    {g : ℝ × (ℝ × ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) (n : ℕ) (t : ℝ) :
    iteratedDeriv (n + 1) (fun s ↦ dampedTransport b a v g (s, y)) t =
      iteratedDeriv n (fun s ↦ g (s, y)) t -
        b * iteratedDeriv n (fun s ↦ dampedTransport b a v g (s, y)) t -
        v.1 * iteratedDeriv n
          (fun s ↦ spatialDirectionalDeriv (1, 0) (dampedTransport b a v g) (s, y)) t -
        v.2 * iteratedDeriv n
          (fun s ↦ spatialDirectionalDeriv (0, 1) (dampedTransport b a v g) (s, y)) t := by
  have hu := contDiff_dampedTransport b a v hg
  have hg' : ContDiff ℝ n (fun s : ℝ ↦ g (s, y)) :=
    (contDiff_time_slice hg y).of_le (by simp)
  have hu' : ContDiff ℝ n (fun s : ℝ ↦ dampedTransport b a v g (s, y)) :=
    (contDiff_time_slice hu y).of_le (by simp)
  have hx : ContDiff ℝ n
      (fun s : ℝ ↦ spatialDirectionalDeriv (1, 0) (dampedTransport b a v g) (s, y)) :=
    (contDiff_time_slice (contDiff_spatialDirectionalDeriv (1, 0) hu) y).of_le (by simp)
  have hz : ContDiff ℝ n
      (fun s : ℝ ↦ spatialDirectionalDeriv (0, 1) (dampedTransport b a v g) (s, y)) :=
    (contDiff_time_slice (contDiff_spatialDirectionalDeriv (0, 1) hu) y).of_le (by simp)
  have hb := (contDiff_const (c := b)).mul hu'
  have hvx := (contDiff_const (c := v.1)).mul hx
  have hvz := (contDiff_const (c := v.2)).mul hz
  rw [iteratedDeriv_succ', deriv_dampedTransport_time_slice b a v y hg,
    iteratedDeriv_fun_sub ((hg'.sub hb).sub hvx).contDiffAt hvz.contDiffAt,
    iteratedDeriv_fun_sub (hg'.sub hb).contDiffAt hvx.contDiffAt,
    iteratedDeriv_fun_sub hg'.contDiffAt hb.contDiffAt]
  simp only [iteratedDeriv_const_mul_field]

private theorem abs_damping_and_velocity_le (Λ : ℕ) (m : WaveLattice) :
    |planarNormSq (latticeVelocity Λ m.1)| ≤ 2 * ((Λ : ℝ) / 2) ^ 2 * latticeWeight m ^ 4 ∧
    |(latticeVelocity Λ m.1).1| ≤ (Λ : ℝ) / 2 * latticeWeight m ^ 4 ∧
    |(latticeVelocity Λ m.1).2| ≤ (Λ : ℝ) / 2 * latticeWeight m ^ 4 := by
  let v := latticeVelocity Λ m.1
  let W := latticeWeight m
  let A := (Λ : ℝ) / 2
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hW : 1 ≤ W := one_le_lattice_weight m
  have hnorm : ‖v‖ ≤ A * W ^ 2 := norm_lattice_velocity_le Λ m.1 m.2
  have h₁ : |v.1| ≤ A * W ^ 2 := (Real.norm_eq_abs v.1 ▸ norm_fst_le v).trans hnorm
  have h₂ : |v.2| ≤ A * W ^ 2 := (Real.norm_eq_abs v.2 ▸ norm_snd_le v).trans hnorm
  have hpow : W ^ 2 ≤ W ^ 4 :=
    pow_le_pow_right₀ hW (by decide : 2 ≤ 4)
  have hsum := add_le_add (pow_le_pow_left₀ (abs_nonneg _) h₁ 2)
    (pow_le_pow_left₀ (abs_nonneg _) h₂ 2)
  refine ⟨?_, h₁.trans (mul_le_mul_of_nonneg_left hpow hA),
    h₂.trans (mul_le_mul_of_nonneg_left hpow hA)⟩
  change |v.1 ^ 2 + v.2 ^ 2| ≤ 2 * A ^ 2 * W ^ 4
  rw [abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  rw [sq_abs, sq_abs] at hsum
  exact hsum.trans_eq (by ring)

private theorem abs_mul_weight_le {a x P W B M : ℝ} {q : ℕ}
    (hP : 0 ≤ P) (hW : 0 ≤ W) (hB : 0 ≤ B)
    (ha : |a| ≤ B * W ^ 4) (hx : |x| * P * W ^ (q + 4) ≤ M) :
    |a * x| * P * W ^ q ≤ B * M := by
  rw [abs_mul]
  calc
    _ ≤ ((B * W ^ 4) * |x|) * P * W ^ q :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (abs_nonneg _)) hP)
        (pow_nonneg hW _)
    _ = B * (|x| * P * W ^ (q + 4)) := by rw [pow_add]; ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left hx hB

private theorem abs_sub_sub_sub_mul_le {a b c d P : ℝ} (hP : 0 ≤ P) :
    |a - b - c - d| * P ≤ |a| * P + |b| * P + |c| * P + |d| * P := by
  have h (x y : ℝ) : |x - y| ≤ |x| + |y| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)
  rw [← add_mul, ← add_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_right
    ((h (a - b - c) d).trans (add_le_add
      ((h (a - b) c).trans (add_le_add (h a b) le_rfl)) le_rfl)) hP

/-- Uniform source bounds with joint time, spatial and frequency weights give the same
bounds for zero-data lattice transport, with any number of time derivatives following
any word of constant spatial derivatives. Each use of the differentiated equation costs
at most four powers of the lattice weight. -/
theorem exists_nonneg_abs_iteratedDeriv_latticeDampedTransport_mul_weights_le
    {Λ : ℕ} {κ₀ κ₁ : ℝ} {ρ : (ℝ × ℝ) → ℝ} {T : Set WaveLattice}
    {f : WaveLattice → ℝ × (ℝ × ℝ) → ℝ} (j h : ℕ)
    (hΛ : 0 < Λ) (hκ₀ : 0 ≤ κ₀) (hρ : LipschitzWith 1 ρ) (hρ₀ : ∀ y, 0 ≤ ρ y)
    (hT : ∀ m ∈ T, m.1 ≠ 0) (hf : ∀ m ∈ T, ContDiff ℝ ∞ (f m))
    (hsource : ∀ (n q : ℕ) (directions : List (ℝ × ℝ)), ∃ M : ℝ, 0 ≤ M ∧
      ∀ m ∈ T, ∀ t ∈ Icc κ₀ κ₁, ∀ y,
        |iteratedDeriv n (fun s ↦ iteratedSpatialDirectionalDeriv directions (f m) (s, y)) t| *
          (1 + t) ^ j * (1 + ρ y) ^ h * latticeWeight m ^ q ≤ M) :
    ∀ (n q : ℕ) (directions : List (ℝ × ℝ)), ∃ M : ℝ, 0 ≤ M ∧
      ∀ m ∈ T, ∀ t ∈ Icc κ₀ κ₁, ∀ y,
        |iteratedDeriv n (fun s ↦ iteratedSpatialDirectionalDeriv directions
            (latticeDampedTransport Λ κ₀ f m) (s, y)) t| *
          (1 + t) ^ j * (1 + ρ y) ^ h * latticeWeight m ^ q ≤ M := by
  intro n
  induction n with
  | zero =>
    intro q directions
    obtain ⟨C, hC, htransport⟩ :=
      exists_nonneg_abs_iteratedSpatialDirectionalDeriv_latticeDampedTransport_mul_weights_le j h
    obtain ⟨M, hM, hbound⟩ := hsource 0 (q + 2 * h) directions
    classical
    let F (m : WaveLattice) := if m ∈ T then f m else 0
    have hF (m : WaveLattice) (_ : m.1 ≠ 0) : ContDiff ℝ ∞ (F m) := by
      by_cases hm : m ∈ T
      · simpa only [F, ite_eq_left hm] using hf m hm
      · change ContDiff ℝ ∞ (if m ∈ T then f m else 0)
        rw [ite_eq_right hm]
        change ContDiff ℝ ∞ (fun _ : ℝ × (ℝ × ℝ) ↦ (0 : ℝ))
        exact contDiff_const
    have hcast : ((q + 2 * h : ℕ) : ℤ) = (q : ℤ) + 2 * (h : ℤ) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    have hbound' (m : WaveLattice) (_ : m.1 ≠ 0) (t : ℝ) (ht : t ∈ Icc κ₀ κ₁)
        (y : ℝ × ℝ) :
        |iteratedSpatialDirectionalDeriv directions (F m) (t, y)| * (1 + t) ^ j *
          (1 + ρ y) ^ h * latticeWeight m ^ ((q : ℤ) + 2 * (h : ℤ)) ≤ M := by
      rw [← hcast, zpow_natCast]
      by_cases hm : m ∈ T
      · simpa only [F, ite_eq_left hm, iteratedDeriv_zero] using hbound m hm t ht y
      · have hzero (ds : List (ℝ × ℝ)) :
            iteratedSpatialDirectionalDeriv ds (0 : ℝ × (ℝ × ℝ) → ℝ) = 0 := by
          induction ds with
          | nil => rfl
          | cons w ds ih =>
            change spatialDirectionalDeriv w
              (iteratedSpatialDirectionalDeriv ds (0 : ℝ × (ℝ × ℝ) → ℝ)) = 0
            rw [ih]
            funext p
            rw [spatialDirectionalDeriv, fderiv_zero]
            rfl
        simpa only [F, ite_eq_right hm, hzero, Pi.zero_apply, abs_zero, zero_mul] using hM
    refine ⟨C * M * (1 + (Λ : ℝ) / 2) ^ h, by positivity, ?_⟩
    intro m hm t ht y
    have heq : latticeDampedTransport Λ κ₀ F m = latticeDampedTransport Λ κ₀ f m := by
      simp only [latticeDampedTransport, F, ite_eq_left hm]
    simpa only [iteratedDeriv_zero, zpow_natCast, heq] using
      htransport directions hΛ hκ₀ hM hρ hρ₀ hF hbound' m (hT m hm) t ht y
  | succ n ih =>
    intro q directions
    obtain ⟨M, hM, hsrc⟩ := hsource n q directions
    obtain ⟨B, hB, hb⟩ := ih (q + 4) directions
    obtain ⟨X, hX, hx⟩ := ih (q + 4) ((1, 0) :: directions)
    obtain ⟨Y, hY, hy⟩ := ih (q + 4) ((0, 1) :: directions)
    let A := (Λ : ℝ) / 2
    refine ⟨M + 2 * A ^ 2 * B + A * X + A * Y, by dsimp only [A]; positivity, ?_⟩
    intro m hm t ht y
    let v := latticeVelocity Λ m.1
    let b := planarNormSq v
    let g := iteratedSpatialDirectionalDeriv directions (f m)
    let u := iteratedSpatialDirectionalDeriv directions (latticeDampedTransport Λ κ₀ f m)
    have hgu : u = dampedTransport b κ₀ v g :=
      iteratedSpatialDirectionalDeriv_dampedTransport b κ₀ v directions (hf m hm)
    have hrec :=
      iteratedDeriv_succ_dampedTransport_time_slice b κ₀ v y
        (contDiff_iteratedSpatialDirectionalDeriv directions (hf m hm)) n t
    change _ = iteratedDeriv n (fun s ↦ g (s, y)) t - _ - _ - _ at hrec
    rw [← hgu] at hrec
    change |iteratedDeriv (n + 1) (fun s ↦ u (s, y)) t| * _ * _ * _ ≤ _
    rw [hrec]
    let P := (1 + t) ^ j * (1 + ρ y) ^ h
    let W := latticeWeight m
    have ht₀ := hκ₀.trans ht.1
    have hρy := hρ₀ y
    have hP : 0 ≤ P := by dsimp only [P]; positivity
    have hW : 0 ≤ W := zero_le_one.trans (one_le_lattice_weight m)
    have hA : 0 ≤ A := by dsimp only [A]; positivity
    obtain ⟨hbmode, hxmode, hymode⟩ := abs_damping_and_velocity_le Λ m
    simp only [mul_assoc (|_|) ((1 + t) ^ j) ((1 + ρ y) ^ h)]
    change _ * P * W ^ q ≤ _
    have hsrc' : |iteratedDeriv n (fun s ↦ g (s, y)) t| * P * W ^ q ≤ M := by
      simpa only [g, P, W, ← mul_assoc] using hsrc m hm t ht y
    have hb' := abs_mul_weight_le hP hW (show 0 ≤ 2 * A ^ 2 by positivity) hbmode
      (show |iteratedDeriv n (fun s ↦ u (s, y)) t| * P * W ^ (q + 4) ≤ B by
        simpa only [u, P, W, ← mul_assoc] using hb m hm t ht y)
    have hx' := abs_mul_weight_le hP hW hA hxmode
      (show |iteratedDeriv n (fun s ↦ spatialDirectionalDeriv (1, 0) u (s, y)) t| *
        P * W ^ (q + 4) ≤ X by
        simpa only [u, P, W, iteratedSpatialDirectionalDeriv, List.foldr_cons, ← mul_assoc]
          using hx m hm t ht y)
    have hy' := abs_mul_weight_le hP hW hA hymode
      (show |iteratedDeriv n (fun s ↦ spatialDirectionalDeriv (0, 1) u (s, y)) t| *
        P * W ^ (q + 4) ≤ Y by
        simpa only [u, P, W, iteratedSpatialDirectionalDeriv, List.foldr_cons, ← mul_assoc]
          using hy m hm t ht y)
    rw [mul_assoc]
    refine (abs_sub_sub_sub_mul_le (mul_nonneg hP (pow_nonneg hW q))).trans ?_
    simp only [← mul_assoc]
    exact add_le_add (add_le_add (add_le_add hsrc' hb') hx') hy'

/-- The absolute sum over any family of nonzero angular modes has simultaneous
polynomial decay in time and in distance to the envelope support, with any
prescribed frequency weight and any mixed time and spatial derivative. -/
theorem exists_summable_and_tsum_latticeDampedTransport_mul_envelope_weights_le
    {Λ : ℕ} {κ₀ κ₁ : ℝ} {S : Set (ℝ × ℝ)} {T : Set WaveLattice}
    {f : WaveLattice → ℝ × (ℝ × ℝ) → ℝ} (j h : ℕ)
    (hΛ : 0 < Λ) (hκ₀ : 0 ≤ κ₀)
    (hT : ∀ m ∈ T, m.1 ≠ 0) (hf : ∀ m ∈ T, ContDiff ℝ ∞ (f m))
    (hsource : ∀ (n q : ℕ) (directions : List (ℝ × ℝ)), ∃ M : ℝ, 0 ≤ M ∧
      ∀ m ∈ T, ∀ t ∈ Icc κ₀ κ₁, ∀ y,
        |iteratedDeriv n (fun s ↦ iteratedSpatialDirectionalDeriv directions (f m) (s, y)) t| *
          (1 + t) ^ j * (1 + Metric.infDist y S) ^ h * latticeWeight m ^ q ≤ M)
    (n q : ℕ) (directions : List (ℝ × ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc κ₀ κ₁, ∀ y,
      let a (m : T) :=
        |iteratedDeriv n (fun s ↦ iteratedSpatialDirectionalDeriv directions
            (latticeDampedTransport Λ κ₀ f m) (s, y)) t| *
          (1 + t) ^ j * (1 + Metric.infDist y S) ^ h * latticeWeight m ^ q
      Summable a ∧ (∑' m, a m) ≤ C := by
  obtain ⟨M, hM, hbound⟩ :=
    exists_nonneg_abs_iteratedDeriv_latticeDampedTransport_mul_weights_le j h hΛ hκ₀
      (Metric.lipschitz_infDist_pt S) (fun _ ↦ Metric.infDist_nonneg) hT hf hsource
      n (q + 8) directions
  let major (m : WaveLattice) := M * (latticeWeight m)⁻¹ ^ 8
  have hmajor (m : WaveLattice) : 0 ≤ major m := by
    have hW := zero_le_one.trans (one_le_lattice_weight m)
    dsimp only [major]
    positivity
  have hs : Summable major := summable_inv_lattice_weight_pow_eight.mul_left M
  refine ⟨∑' m, major m, tsum_nonneg hmajor, ?_⟩
  intro t ht y a
  have ht₀ := hκ₀.trans ht.1
  have hρ : 0 ≤ Metric.infDist y S := Metric.infDist_nonneg
  have ha₀ (m : T) : 0 ≤ a m := by
    have hW := zero_le_one.trans (one_le_lattice_weight (m : WaveLattice))
    dsimp only [a]
    positivity
  have ha (m : T) : a m ≤ major m := by
    let W := latticeWeight (m : WaveLattice)
    have hW : 0 < W := zero_lt_one.trans_le (one_le_lattice_weight m)
    have hcancel : W ^ 8 * W⁻¹ ^ 8 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hW.ne', one_pow]
    have hbound' : a m * W ^ 8 ≤ M := by
      simpa only [a, W, pow_add, mul_assoc] using hbound m m.property t ht y
    calc
      a m = (a m * W ^ 8) * W⁻¹ ^ 8 := by rw [mul_assoc, hcancel, mul_one]
      _ ≤ major m := mul_le_mul_of_nonneg_right hbound' (by positivity)
  have hsT : Summable (fun m : T ↦ major m) := hs.subtype (· ∈ T)
  have haS := hsT.of_nonneg_of_le ha₀ ha
  exact ⟨haS, (haS.tsum_le_tsum ha hsT).trans (hs.tsum_subtype_le major T hmajor)⟩

end NLW
