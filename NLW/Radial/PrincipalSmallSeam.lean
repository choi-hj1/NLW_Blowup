module

public import NLW.Radial.PrincipalSmallRotation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Coefficients glued at the interface

(5.29), and step 4 of the proof of Proposition 5.7 (the interface). A coefficient of the joined
multiplier is a function `l` of the radial variable on the outer interval and a function `r` of the
radial and angular variables on the ball side. When the two agree at the interface and are Lipschitz
on each side, the glued coefficient is Lipschitz along all the flows, so the integration by parts
for it has no boundary term. It is continued by its values at the ends of the interval, outside the
support of the small operator.
-/

public section

open MeasureTheory Set
open scoped ContDiff

namespace NLW

/-- Projection of the line to `[a, b]`. -/
@[expose] noncomputable def smallClamp (a b x : ℝ) : ℝ := max a (min x b)

theorem smallClamp_mem {a b : ℝ} (hab : a ≤ b) (x : ℝ) : smallClamp a b x ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩

theorem smallClamp_eq {a b x : ℝ} (hx : x ∈ Icc a b) : smallClamp a b x = x := by
  rw [smallClamp, min_eq_left hx.2, max_eq_right hx.1]

theorem abs_smallClamp_sub_le (a b x y : ℝ) : |smallClamp a b x - smallClamp a b y| ≤ |x - y| := by
  have h : LipschitzWith 1 (smallClamp a b) := (LipschitzWith.id.min_const b).const_max a
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using h.dist_le_mul x y

private theorem continuous_smallClamp (a b : ℝ) : Continuous (smallClamp a b) :=
  continuous_const.max (continuous_id.min continuous_const)

/-- The coefficient equal to `l` left of `s` and to `r` right of `s`, on the
projection of the radial variable to `[a, b]`. -/
@[expose] noncomputable def smallSeam (a s b : ℝ) (l : ℝ → ℝ) (r : ℝ → UnitSphere → ℝ)
    (z : SmallLine) : ℝ :=
  if smallClamp a b z.1 ≤ s then l (smallClamp a b z.1) else r (smallClamp a b z.1) z.2.2

/-- Two one-sided coefficients of size `P` with Lipschitz constant `P` that agree
at the interface `s`. -/
structure SmallSeamBound (S a s b P : ℝ) (l : ℝ → ℝ) (r : ℝ → UnitSphere → ℝ) : Prop where
  /-- The coefficients agree at the interface. -/
  seam : ∀ y, l s = r s y
  /-- The bound on the outer interval. -/
  abs_left : ∀ x ∈ Icc a s, |l x| ≤ P
  /-- The bound on the ball side. -/
  abs_right : ∀ x ∈ Icc s b, ∀ y, |r x y| ≤ P
  /-- The radial Lipschitz bound on the outer interval. -/
  lip_left : ∀ x ∈ Icc a s, ∀ x' ∈ Icc a s, |l x - l x'| ≤ P * |x - x'|
  /-- The radial Lipschitz bound on the ball side. -/
  lip_right : ∀ y, ∀ x ∈ Icc s b, ∀ x' ∈ Icc s b, |r x y - r x' y| ≤ P * |x - x'|
  /-- The Lipschitz bound along the rotations with vectors `t w / S`, `|w| ≤ 1`. -/
  lip_rotation : ∀ x ∈ Icc s b, ∀ (w : SmallVector) t y,
    |r x ((smallExpFlow S w).map t y) - r x y| ≤ P * |t|
  /-- The coefficient on the ball side is continuous. -/
  continuousOn_right : ContinuousOn (Function.uncurry r) (Icc s b ×ˢ univ)

variable {S a s b P : ℝ} {l : ℝ → ℝ} {r : ℝ → UnitSphere → ℝ}

theorem smallSeam_of_le {z : SmallLine} (hz : z.1 ∈ Icc a s) (hsb : s ≤ b) :
    smallSeam a s b l r z = l z.1 := by
  have h : z.1 ∈ Icc a b := ⟨hz.1, hz.2.trans hsb⟩
  rw [smallSeam, smallClamp_eq h, ite_eq_left hz.2]

theorem smallSeam_of_lt (has : a ≤ s) {z : SmallLine} (hz : z.1 ∈ Ioc s b) :
    smallSeam a s b l r z = r z.1 z.2.2 := by
  have h : z.1 ∈ Icc a b := ⟨has.trans hz.1.le, hz.2⟩
  rw [smallSeam, smallClamp_eq h, ite_eq_right hz.1.not_ge]

/-- The glued coefficient is bounded and measurable. -/
theorem SmallSeamBound.smallBounded (h : SmallSeamBound S a s b P l r) (has : a ≤ s)
    (hsb : s ≤ b) : SmallBounded (smallSeam a s b l r) P := by
  have hab := has.trans hsb
  constructor
  · have hl : Continuous fun z : SmallLine => l (smallClamp a s z.1) := by
      have hc : ContinuousOn l (Icc a s) := by
        have h' : LipschitzOnWith (Real.toNNReal P) l (Icc a s) :=
          LipschitzOnWith.of_dist_le_mul fun x hx x' hx' => by
            rw [Real.dist_eq, Real.dist_eq]
            exact (h.lip_left x hx x' hx').trans
              (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal P) (abs_nonneg _))
        exact h'.continuousOn
      exact hc.comp_continuous ((continuous_smallClamp a s).comp continuous_fst)
        fun z => smallClamp_mem has z.1
    have hr : Continuous fun z : SmallLine => r (smallClamp s b z.1) z.2.2 :=
      h.continuousOn_right.comp_continuous (((continuous_smallClamp s b).comp continuous_fst).prodMk
        (continuous_snd.comp continuous_snd)) fun z => ⟨smallClamp_mem hsb z.1, mem_univ _⟩
    have hset : MeasurableSet {z : SmallLine | smallClamp a b z.1 ≤ s} :=
      (isClosed_le ((continuous_smallClamp a b).comp continuous_fst) continuous_const).measurableSet
    suffices he : (fun z : SmallLine => if smallClamp a b z.1 ≤ s then l (smallClamp a s z.1) else
        r (smallClamp s b z.1) z.2.2) = smallSeam a s b l r by
      rw [← he]
      exact Measurable.ite hset hl.measurable hr.measurable
    funext z
    have hm := smallClamp_mem hab z.1
    by_cases hz : smallClamp a b z.1 ≤ s
    · rw [ite_eq_left hz, smallSeam, ite_eq_left hz]
      congr 1
      rcases le_or_gt z.1 s with hzs | hzs
      · rw [smallClamp, smallClamp, min_eq_left hzs, min_eq_left (hzs.trans hsb)]
      · have h₁ : s ≤ smallClamp a b z.1 := (le_min hzs.le hsb).trans (le_max_right _ _)
        rw [le_antisymm hz h₁, smallClamp, min_eq_right hzs.le, max_eq_right has]
    · rw [ite_eq_right hz, smallSeam, ite_eq_right hz]
      have hzs : s < z.1 := lt_of_not_ge fun hzs => hz <| by
        rw [smallClamp, min_eq_left (hzs.trans hsb)]
        exact max_le has hzs
      rw [smallClamp, smallClamp, max_eq_right (le_min hzs.le hsb),
        max_eq_right (has.trans (le_min hzs.le hsb))]
  · intro z
    have hm := smallClamp_mem hab z.1
    unfold smallSeam
    split_ifs with hz
    · exact h.abs_left _ ⟨hm.1, hz⟩
    · exact h.abs_right _ ⟨(lt_of_not_ge hz).le, hm.2⟩ _

private theorem SmallSeamBound.radial_le (h : SmallSeamBound S a s b P l r) (has : a ≤ s)
    (hsb : s ≤ b) (hP : 0 ≤ P) (y : OuterTorus × UnitSphere) {x x' : ℝ} (hxx : x ≤ x') :
    |smallSeam a s b l r (x', y) - smallSeam a s b l r (x, y)| ≤ P * |x' - x| := by
  have hab := has.trans hsb
  have hm := smallClamp_mem hab x
  have hm' := smallClamp_mem hab x'
  have hle : smallClamp a b x ≤ smallClamp a b x' := max_le_max le_rfl (min_le_min_right b hxx)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (abs_smallClamp_sub_le a b x' x) hP)
  change |(if smallClamp a b x' ≤ s then l (smallClamp a b x') else r (smallClamp a b x') y.2) -
    (if smallClamp a b x ≤ s then l (smallClamp a b x) else r (smallClamp a b x) y.2)| ≤ _
  generalize smallClamp a b x = u at *
  generalize smallClamp a b x' = u' at *
  by_cases hu' : u' ≤ s
  · rw [ite_eq_left hu', ite_eq_left (hle.trans hu')]
    exact h.lip_left _ ⟨hm'.1, hu'⟩ _ ⟨hm.1, hle.trans hu'⟩
  · have hs' : s ≤ u' := (lt_of_not_ge hu').le
    rw [ite_eq_right hu']
    by_cases hu : u ≤ s
    · rw [ite_eq_left hu]
      have h₁ := h.lip_right y.2 u' ⟨hs', hm'.2⟩ s ⟨le_rfl, hsb⟩
      have h₂ := h.lip_left s ⟨has, le_rfl⟩ u ⟨hm.1, hu⟩
      rw [← h.seam y.2] at h₁
      rw [abs_of_nonneg (sub_nonneg.2 hs')] at h₁
      rw [abs_of_nonneg (sub_nonneg.2 hu)] at h₂
      rw [abs_of_nonneg (sub_nonneg.2 hle)]
      calc
        _ = |(r u' y.2 - l s) + (l s - l u)| := by rw [sub_add_sub_cancel]
        _ ≤ P * (u' - s) + P * (s - u) := (abs_add_le _ _).trans (add_le_add h₁ h₂)
        _ = _ := by ring
    · rw [ite_eq_right hu]
      exact h.lip_right y.2 _ ⟨hs', hm'.2⟩ _ ⟨(lt_of_not_ge hu).le, hm.2⟩

/-- The glued coefficient is Lipschitz along the additional flows of the averages. -/
theorem SmallSeamBound.lip_aux (h : SmallSeamBound S a s b P l r) (has : a ≤ s) (hsb : s ≤ b)
    (hP : 0 ≤ P) (Ω' : ℝ × ℝ) (j : Option SmallVector) (t : ℝ) (z : SmallLine) :
    |smallSeam a s b l r ((smallAuxFlow S Ω' j).map t z) - smallSeam a s b l r z| ≤ P * |t| := by
  rcases j with _ | w
  · change |smallSeam a s b l r z - smallSeam a s b l r z| ≤ _
    rw [sub_self, abs_zero]
    positivity
  · have hm := smallClamp_mem (has.trans hsb) z.1
    change |(if smallClamp a b z.1 ≤ s then l (smallClamp a b z.1) else
        r (smallClamp a b z.1) ((smallExpFlow S w).map t z.2.2)) -
      (if smallClamp a b z.1 ≤ s then l (smallClamp a b z.1) else
        r (smallClamp a b z.1) z.2.2)| ≤ _
    split_ifs with hz
    · rw [sub_self, abs_zero]
      positivity
    · exact h.lip_rotation _ ⟨(lt_of_not_ge hz).le, hm.2⟩ w t z.2.2

/-- The glued coefficient is Lipschitz along the flows of `∂ₓ`, `∂_Ω` and the scaled rotations. The
Lipschitz bound along `∂ₓ` holds across the interface. -/
theorem SmallSeamBound.lip (h : SmallSeamBound S a s b P l r) (has : a ≤ s) (hsb : s ≤ b)
    (hP : 0 ≤ P) (Ω : ℝ × ℝ) (i : SmallDirection) (t : ℝ) (z : SmallLine) :
    |smallSeam a s b l r ((smallOuterFlow S Ω i).map t z) - smallSeam a s b l r z| ≤ P * |t| := by
  rcases i with _ | _ | k
  · change |smallSeam a s b l r (z.1 + t, z.2) - smallSeam a s b l r (z.1, z.2)| ≤ _
    rcases le_total 0 t with ht | ht
    · simpa only [add_sub_cancel_left] using
        h.radial_le has hsb hP z.2 (le_add_of_nonneg_right ht : z.1 ≤ z.1 + t)
    · have h' := h.radial_le has hsb hP z.2 (add_le_of_nonpos_right ht : z.1 + t ≤ z.1)
      rwa [abs_sub_comm, sub_add_cancel_left, abs_neg] at h'
  · change |smallSeam a s b l r z - smallSeam a s b l r z| ≤ _
    rw [sub_self, abs_zero]
    positivity
  · let w : SmallVector := ⟨EuclideanSpace.basisFun (Fin 3) ℝ (k + 2),
      mem_closedBall_zero_iff.2 ((EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one _).le⟩
    have he : (smallOuterFlow S Ω (some (some k))).map t z =
        (smallAuxFlow S 0 (some w)).map t z :=
      Prod.ext rfl (Prod.ext rfl (smallRotationFlow_map S k t z.2.2))
    rw [he]
    exact h.lip_aux has hsb hP 0 (some w) t z

end NLW
