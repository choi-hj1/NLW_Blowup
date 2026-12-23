module

public import NLW.Acoustic.SeedTaperFamily
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The slow coefficients of a history in the class

Section 3.4, (3.30). The slow coefficients, in the scaled variable `x = (κ - 1)/ε` and on the whole
sphere, belong to the class of the slices `|x| < 2` after multiplication by a power of `ε`. The
radial derivative of the first coefficient `H₀` (`Ḡ₀` in Proposition 3.9) belongs to the class
without a power of `ε`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- The slow coefficient of order `m` of the last stage, in the scaled variable. -/
@[expose] def slowPart (m : ℕ) (k : H.family.ChartIndex) (q : Lift) : ℝ :=
  ((H.stage k.1 r).slow () m).value
    (1 + k.1.eps * q.1.1, (H.family.atlas.point k q.1.2 : Space))

/-- The radial derivative of the slow coefficient of order `m`, in the scaled
variable. -/
@[expose] def slowRate (m : ℕ) (k : H.family.ChartIndex) (q : Lift) : ℝ :=
  derivWithin (fun s ↦ ((H.stage k.1 r).slow () m).value
    (s, (H.family.atlas.point k q.1.2 : Space))) (Ici k.1.start) (1 + k.1.eps * q.1.1)

private theorem start_le (k : H.family.ChartIndex) :
    k.1.start ≤ 1 - 2 * H.family.eps k.1 := by
  have h1 := (H.scales k.1).start_le
  have h2 := k.1.eps_pos
  change k.1.start ≤ 1 - 2 * k.1.eps
  linarith only [h1, h2]

private theorem mapsTo_line (a : ℝ) (y : Space) :
    MapsTo (fun s : ℝ ↦ (s, y)) (Ici a) (Ici a ×ˢ (univ : Set Space)) :=
  fun _ hs ↦ ⟨hs, mem_univ _⟩

/-- A slow coefficient times a constant is in the class if its words are bounded. -/
private theorem slow_class_of_words (m : ℕ) (c : H.Index → ℝ) {W : ℕ → ℝ} (hW : ∀ n, 0 ≤ W n)
    (hword : ∀ n (u : H.Index) l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n →
      ∀ t ≥ u.start, ∀ y : UnitSphere, |c u| * |scaledSphereWord u.radius w
        (fun x ↦ iteratedDerivWithin l (fun s ↦ ((H.stage u r).slow () m).value (s, x))
          (Ici u.start) t) y| ≤ W n) :
    H.family.atlas.Good fun k q ↦ c k.1 * H.slowPart m k q := by
  refine ⟨H.family.slow_class H.family_wide (a := fun k ↦ k.1.start) H.start_le
    (G := fun k z ↦ c k.1 * ((H.stage k.1 r).slow () m).value z)
    (fun k ↦ contDiffOn_const.mul ((H.stage k.1 r).slow () m).smooth) hW
    fun n k l w hw t ht y ↦ ?_, fun u x _ v ↦ c u * ((H.stage u r).slow () m).value
      (1 + u.eps * x, (v : Space)), fun _ _ _ ↦ rfl⟩
  have h1 (x : UnitSphere) : iteratedDerivWithin l (fun s ↦ c k.1 *
      ((H.stage k.1 r).slow () m).value (s, (x : Space))) (Ici k.1.start) t =
        c k.1 * iteratedDerivWithin l (fun s ↦
          ((H.stage k.1 r).slow () m).value (s, (x : Space))) (Ici k.1.start) t := by
    refine iteratedDerivWithin_const_mul ht (uniqueDiffOn_Ici _) _ ?_
    have h2 : ContDiffWithinAt ℝ ∞ (fun s : ℝ ↦ ((H.stage k.1 r).slow () m).value
        (s, (x : Space))) (Ici k.1.start) t :=
      (((H.stage k.1 r).slow () m).smooth (t, (x : Space)) ⟨ht, mem_univ _⟩).comp t
        (contDiff_id.prodMk contDiff_const).contDiffWithinAt (mapsTo_line _ _)
    exact h2.of_le (by simp)
  simp only [h1]
  rw [scaledSphereWord_const_mul]
  beta_reduce
  rw [abs_mul]
  exact hword n k.1 l w hw t ht y

theorem slowPart_zero_good : H.family.atlas.Good fun k q ↦ k.1.eps ^ (1 / 64 : ℝ) *
    H.slowPart 0 k q := by
  choose C hC _ hb using fun n ↦ H.weighted n 0 0 0
  refine H.slow_class_of_words 0 (fun u ↦ u.eps ^ (1 / 64 : ℝ)) hC
    fun n u l w hw t ht y ↦ ?_
  have he := u.eps_pos
  have h1 := hb n r le_rfl u 0 (Nat.zero_le _) l w hw t ht y
  rw [pow_zero, div_one] at h1
  rw [abs_of_pos (Real.rpow_pos_of_pos he _)]
  refine (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg he.le _)).trans_eq ?_
  have h2 : u.lossScale ^ (8 * 0 + 2) = u.eps ^ (-(1 / 64) : ℝ) := by
    rw [SeedTaperIndex.lossScale, ← Real.rpow_natCast, ← Real.rpow_mul he.le]
    norm_num
  rw [h2, mul_left_comm, ← Real.rpow_add he, add_neg_cancel, Real.rpow_zero, mul_one]

private theorem weight_mul_le {m : ℕ} (hm : 1 ≤ m) {u : H.Index} {C X t : ℝ} (hC : 0 ≤ C)
    (h : |X| ≤ C * u.lossScale ^ (8 * m + 2) / (1 + t / u.lossScale ^ 2) ^ 0) :
    |u.eps ^ ((m : ℝ) - 1 / 2)| * |X| ≤ C := by
  have he := u.eps_pos
  rw [pow_zero, div_one] at h
  rw [abs_of_pos (Real.rpow_pos_of_pos he _)]
  refine (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg he.le _)).trans ?_
  rw [mul_left_comm]
  refine mul_le_of_le_one_right hC ?_
  rw [SeedTaperIndex.lossScale, ← Real.rpow_natCast, ← Real.rpow_mul he.le, ← Real.rpow_add he]
  refine Real.rpow_le_one he.le (H.scales u).eps_le_one ?_
  have h2 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  push_cast
  linarith only [h2]

theorem slowPart_good {m : ℕ} (hm : 1 ≤ m) (hmr : m ≤ r) : H.family.atlas.Good fun k q ↦
    k.1.eps ^ ((m : ℝ) - 1 / 2) * H.slowPart m k q := by
  choose C hC _ hb using fun n ↦ H.weighted n 0 0 0
  exact H.slow_class_of_words m (fun u ↦ u.eps ^ ((m : ℝ) - 1 / 2)) hC
    fun n u l w hw t ht y ↦ H.weight_mul_le hm (hC _) (hb n r le_rfl u m hmr l w hw t ht y)

/-- The radial derivative of a slow coefficient as a smooth function. -/
private def rateFun (m : ℕ) (u : H.Index) (z : ℝ × Space) : ℝ :=
  fderivWithin ℝ ((H.stage u r).slow () m).value (Ici u.start ×ˢ univ) z (1, 0)

private theorem rateFun_smooth (m : ℕ) (u : H.Index) :
    ContDiffOn ℝ ∞ (H.rateFun m u) (Ici u.start ×ˢ univ) :=
  (((H.stage u r).slow () m).smooth.fderivWithin
    ((uniqueDiffOn_Ici _).prod uniqueDiffOn_univ) (by simp)).clm_apply contDiffOn_const

private theorem rateFun_eq (m : ℕ) (u : H.Index) (y : Space) {t : ℝ} (ht : u.start ≤ t) :
    H.rateFun m u (t, y) = derivWithin (fun s ↦ ((H.stage u r).slow () m).value (s, y))
      (Ici u.start) t := by
  have h1 := (((H.stage u r).slow () m).smooth.differentiableOn (by simp) (t, y)
    ⟨ht, mem_univ _⟩).hasFDerivWithinAt
  have h2 : HasDerivWithinAt (fun s : ℝ ↦ (s, y)) ((1 : ℝ), (0 : Space)) (Ici u.start) t :=
    (hasDerivWithinAt_id t _).prodMk (hasDerivWithinAt_const t _ y)
  exact ((h1.comp_hasDerivWithinAt t h2 (mapsTo_line _ _)).derivWithin
    (uniqueDiffOn_Ici _ t ht)).symm

/-- The radial derivative of a slow coefficient times a constant is in the class if
the words of the coefficient with one more radial derivative are bounded. -/
private theorem rate_class_of_words (m : ℕ) (c : H.Index → ℝ) {W : ℕ → ℝ} (hW : ∀ n, 0 ≤ W n)
    (hword : ∀ n (u : H.Index) l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n →
      ∀ t ≥ u.start, ∀ y : UnitSphere, |c u| * |scaledSphereWord u.radius w
        (fun x ↦ iteratedDerivWithin (l + 1) (fun s ↦ ((H.stage u r).slow () m).value (s, x))
          (Ici u.start) t) y| ≤ W n) :
    H.family.atlas.Good fun k q ↦ c k.1 * H.slowRate m k q := by
  have hclass := H.family.slow_class H.family_wide (a := fun k ↦ k.1.start) H.start_le
    (G := fun k z ↦ c k.1 * H.rateFun m k.1 z)
    (fun k ↦ contDiffOn_const.mul (H.rateFun_smooth m k.1)) hW fun n k l w hw t ht y ↦ by
      have h1 (x : UnitSphere) : iteratedDerivWithin l (fun s ↦ c k.1 *
          H.rateFun m k.1 (s, (x : Space))) (Ici k.1.start) t =
            c k.1 * iteratedDerivWithin (l + 1) (fun s ↦
              ((H.stage k.1 r).slow () m).value (s, (x : Space))) (Ici k.1.start) t := by
        have h2 : ContDiffWithinAt ℝ ∞ (fun s : ℝ ↦ H.rateFun m k.1 (s, (x : Space)))
            (Ici k.1.start) t :=
          (H.rateFun_smooth m k.1 (t, (x : Space)) ⟨ht, mem_univ _⟩).comp t
            (contDiff_id.prodMk contDiff_const).contDiffWithinAt (mapsTo_line _ _)
        rw [iteratedDerivWithin_const_mul ht (uniqueDiffOn_Ici _) _ (h2.of_le (by simp)),
          iteratedDerivWithin_succ']
        refine congrArg (c k.1 * ·) (iteratedDerivWithin_congr (fun s hs ↦ ?_) ht)
        exact H.rateFun_eq m k.1 _ hs
      simp only [h1]
      rw [scaledSphereWord_const_mul]
      beta_reduce
      rw [abs_mul]
      exact hword n k.1 l w hw t ht y
  exact ⟨hclass.congr fun k q hq ↦ congrArg (c k.1 * ·)
      (H.rateFun_eq m k.1 _ (H.slab_mem hq).1.le).symm,
    fun u x _ v ↦ c u * derivWithin (fun s ↦ ((H.stage u r).slow () m).value (s, (v : Space)))
      (Ici u.start) (1 + u.eps * x), fun _ _ _ ↦ rfl⟩

/-- `∂_κ H₀` is bounded near `κ = 1` with all derivatives. -/
theorem slowRate_zero_good : H.family.atlas.Good (H.slowRate 0) := by
  choose C hC hb using H.sharp_slow
  refine (H.rate_class_of_words 0 (fun _ ↦ 1) (W := fun n ↦ C (n + 1)) (fun n ↦ hC (n + 1))
    fun n u l w hw t ht y ↦ ?_).congr fun k q _ ↦ (one_mul _).symm
  rw [abs_one, one_mul, H.slow_zero u r le_rfl]
  exact hb (n + 1) u l (by omega) w (by omega) t ht y

theorem slowRate_good {m : ℕ} (hm : 1 ≤ m) (hmr : m ≤ r) : H.family.atlas.Good fun k q ↦
    k.1.eps ^ ((m : ℝ) - 1 / 2) * H.slowRate m k q := by
  choose C hC _ hb using fun n ↦ H.weighted n 0 0 0
  refine H.rate_class_of_words m (fun u ↦ u.eps ^ ((m : ℝ) - 1 / 2)) (W := fun n ↦ C (n + 1))
    (fun n ↦ hC (n + 1)) fun n u l w hw t ht y ↦ ?_
  exact H.weight_mul_le hm (hC _) (hb (n + 1) r le_rfl u m hmr (l + 1) w (by omega) t ht y)

/-- The derivative of a slow coefficient in the scaled variable. -/
theorem dir_radial_slowPart (m : ℕ) {k : H.family.ChartIndex} {q : Lift}
    (hq : q ∈ H.family.atlas.dom k) :
    seedTaperDir ((1, 0), 0) (H.slowPart m) k q = k.1.eps * H.slowRate m k q := by
  let v : Space := H.family.atlas.point k q.1.2
  let F := ((H.stage k.1 r).slow () m).value
  let t := 1 + k.1.eps * q.1.1
  have ht : k.1.start < t := (H.slab_mem hq).1
  have h1 : HasDerivAt (fun s ↦ F (s, v)) (H.slowRate m k q) t := by
    have h2 : ContDiffAt ℝ ∞ F (t, v) := ((H.stage k.1 r).slow () m).smooth.contDiffAt
      (prod_mem_nhds (Ici_mem_nhds ht) univ_mem)
    have h3 : DifferentiableAt ℝ (fun s ↦ F (s, v)) t :=
      (h2.comp t (f := fun s : ℝ ↦ (s, v)) (by fun_prop)).differentiableAt (by simp)
    have h4 := h3.hasDerivAt.hasDerivWithinAt (s := Ici k.1.start)
    rw [slowRate, h4.derivWithin (uniqueDiffOn_Ici _ t ht.le)]
    exact h3.hasDerivAt
  have hsm : DifferentiableAt ℝ (H.slowPart m k) q := by
    have h2 : ContDiffAt ℝ ∞ F (t, v) := ((H.stage k.1 r).slow () m).smooth.contDiffAt
      (prod_mem_nhds (Ici_mem_nhds ht) univ_mem)
    have h3 : ContDiffAt ℝ ∞ (fun y ↦ (H.family.atlas.point k y : Space)) q.1.2 := by
      have h4 : ContDiffAt ℝ ∞ (fun y ↦ (H.family.atlas.radius (H.family.atlas.base k))⁻¹ •
          frameChart (H.family.atlas.center k) (H.family.atlas.radius (H.family.atlas.base k)) y)
            q.1.2 :=
        (contDiffAt_frameChart (H.family.atlas.center k)
          (H.family.atlas.mem_chartDisk hq.1.2)).const_smul _
      refine h4.congr_of_eventuallyEq ?_
      filter_upwards [(H.family.atlas.disk_open k).mem_nhds hq.1.2] with y hy
      exact H.family.atlas.coe_point hy
    have h5 : ContDiffAt ℝ ∞ (fun p : Lift ↦ ((1 + k.1.eps * p.1.1,
        (H.family.atlas.point k p.1.2 : Space)) : ℝ × Space)) q :=
      (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_fst.fst)).prodMk
        (h3.comp (f := fun p : Lift ↦ p.1.2) q contDiffAt_fst.snd)
    exact (ContDiffAt.comp (f := fun p : Lift ↦ ((1 + k.1.eps * p.1.1,
      (H.family.atlas.point k p.1.2 : Space)) : ℝ × Space)) q h2 h5).differentiableAt (by simp)
  -- The derivative along the line.
  have h2 : HasDerivAt (fun s : ℝ ↦ (((s, q.1.2), q.2) : Lift)) ((1, 0), 0) q.1.1 :=
    ((hasDerivAt_id' q.1.1).prodMk (hasDerivAt_const _ _)).prodMk (hasDerivAt_const _ _)
  have h3 := hsm.hasFDerivAt.comp_hasDerivAt q.1.1 h2
  have h4 : HasDerivAt (fun s : ℝ ↦ 1 + k.1.eps * s) k.1.eps q.1.1 := by
    have h5 := ((hasDerivAt_id' q.1.1).const_mul k.1.eps).const_add 1
    rwa [mul_one] at h5
  have h5 := h1.comp q.1.1 h4
  exact (h3.unique h5).trans (mul_comm _ _)

end SeedTaperHistory

end NLW
