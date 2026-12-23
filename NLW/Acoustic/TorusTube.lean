module

public import NLW.Angular.IncidentLabels
public import NLW.Angular.Potential
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Instances.AddCircle.Defs

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Short transverse tubes along the acoustic time direction

The tube on the torus which is used for Theorem 3(ii) has the incident angular direction `Ω` as its
axis and lies in the product of two circles of period `2 * Real.pi`. Its Cartesian lift gives the
Jacobian and the conjugacy of real-time differentiation with differentiation along the torus flow.
-/

public section

namespace NLW

/-- The Cartesian lift of the tube, with columns given by the time and transverse velocities. -/
@[expose] noncomputable def torusTubeLift (v e : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight e

/-- The tube lift in Cartesian coordinates. -/
theorem torus_tube_lift_apply (v e x : ℝ × ℝ) :
    torusTubeLift v e x = x.1 • v + x.2 • e := rfl

/-- The tube on the actual angular torus, expressed via its two circle coordinates. -/
@[expose] noncomputable def torusTube (v e : ℝ × ℝ) (x : ℝ × ℝ) :
    AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) :=
  (↑(torusTubeLift v e x).1, ↑(torusTubeLift v e x).2)

/-- The angular time direction uses the common denominator of the incident labels. -/
theorem IncidentLabels.angular_time_eq {N Λ : ℕ} (labels : IncidentLabels N Λ) :
    angularTime N = (1 / (labels.P : ℝ), Real.sqrt 2 / (labels.P : ℝ)) := by
  rw [labels.P_eq]
  simp only [angularTime, Nat.cast_mul, Nat.cast_ofNat]

/-- The second-to-first component ratio of the incident angular direction is irrational. -/
theorem irrational_angular_time_ratio {N : ℕ} (hN : 0 < N) :
    Irrational ((angularTime N).2 / (angularTime N).1) := by
  have hP : (10 * (N : ℝ)) ≠ 0 := mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hN.ne')
  have hr : (angularTime N).2 / (angularTime N).1 = Real.sqrt 2 := by
    change (Real.sqrt 2 / (10 * (N : ℝ))) / (1 / (10 * (N : ℝ))) = _
    rw [div_div_div_cancel_right₀ hP, div_one]
  rw [hr]
  exact irrational_sqrt_two

private theorem circle_sub_eq_int_mul {p x y : ℝ}
    (h : (x : AddCircle p) = (y : AddCircle p)) :
    ∃ n : ℤ, (n : ℝ) * p = x - y := by
  have hz : ((x - y : ℝ) : AddCircle p) = 0 := by
    rw [AddCircle.coe_sub, h, sub_self]
  simpa only [zsmul_eq_mul] using (AddCircle.coe_eq_zero_iff p).mp hz

private theorem exists_pos_le_on_finite {α : Type*} {s : Set α} (hs : s.Finite)
    {f : α → ℝ} (hf : ∀ x ∈ s, 0 < f x) : ∃ δ > (0 : ℝ), ∀ x ∈ s, δ ≤ f x := by
  classical
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1, zero_lt_one, fun _ hx => hx.elim⟩
  | @insert a s _ _ ih =>
      have ha := hf a (Set.mem_insert a s)
      obtain ⟨δ, hδ, hle⟩ := ih (fun x hx => hf x (Set.mem_insert_of_mem a hx))
      refine ⟨min (f a) δ, lt_min ha hδ, ?_⟩
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hle x hx)

private theorem abs_int_le_of_lift_difference {p A B a b η ξ u w : ℝ}
    {K n : ℤ} (hp : 0 < p) (ha : |a - b| ≤ A) (hη : |η - ξ| ≤ B)
    (hK : A * |u| + B * |w| < (K : ℝ) * p)
    (h : (n : ℝ) * p = a * u + η * w - (b * u + ξ * w)) :
    n ∈ Set.Icc (-K) K := by
  have he : (n : ℝ) * p = (a - b) * u + (η - ξ) * w := by
    rw [h]
    ring
  have hn : |(n : ℝ)| * p ≤ A * |u| + B * |w| := calc
    _ = |(a - b) * u + (η - ξ) * w| := by rw [← abs_of_pos hp, ← abs_mul, he]
    _ ≤ _ := (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hη (abs_nonneg _)))
  have hn' : |(n : ℝ)| ≤ (K : ℝ) :=
    le_of_mul_le_mul_right (hn.trans hK.le) hp
  obtain ⟨hl, hu⟩ := abs_le.mp hn'
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

private theorem planar_det_int_pair_ne_zero {v : ℝ × ℝ} (hv : v.1 ≠ 0)
    (hirr : Irrational (v.2 / v.1)) (z : ℤ × ℤ) (hz : z ≠ 0) :
    planarDet v ((z.1 : ℝ), (z.2 : ℝ)) ≠ 0 := by
  intro h
  change v.1 * (z.2 : ℝ) - v.2 * (z.1 : ℝ) = 0 at h
  by_cases h₁ : z.1 = 0
  · rw [h₁, Int.cast_zero, mul_zero, sub_zero] at h
    have h₂ : z.2 = 0 := Int.cast_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hv)
    exact hz (Prod.ext h₁ h₂)
  · apply hirr.ne_rational z.2 z.1
    exact (div_eq_div_iff hv (Int.cast_ne_zero.mpr h₁)).mpr (by linarith)

/-- A time direction of irrational slope has an injective torus tube on any bounded
longitudinal interval, provided its transverse direction is linearly independent. -/
theorem exists_torus_tube_injOn {v e : ℝ × ℝ} (hv : v.1 ≠ 0)
    (hirr : Irrational (v.2 / v.1)) (he : planarDet v e ≠ 0) (T : ℝ) :
    ∃ r > (0 : ℝ), Set.InjOn (torusTube v e) {x | |x.1| < 2 * T ∧ |x.2| < r} := by
  let p := 2 * Real.pi
  have hp : 0 < p := mul_pos zero_lt_two Real.pi_pos
  obtain ⟨K, hK⟩ := exists_int_gt
    (max (4 * T * |v.1| + 2 * |e.1|) (4 * T * |v.2| + 2 * |e.2|) / p)
  have hK' := (div_lt_iff₀ hp).mp hK
  let s : Set (ℤ × ℤ) := (Set.Icc (-K) K ×ˢ Set.Icc (-K) K) \ {0}
  have hs : s.Finite := ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).sdiff
  obtain ⟨δ, hδ, hsep⟩ := exists_pos_le_on_finite hs
    (f := fun z => |planarDet v ((z.1 : ℝ), (z.2 : ℝ)) * p|) (fun z hz =>
      abs_pos.mpr (mul_ne_zero (planar_det_int_pair_ne_zero hv hirr z hz.2) hp.ne'))
  let r := min 1 (δ / (2 * (|planarDet v e| + 1)))
  have hden : 0 < 2 * (|planarDet v e| + 1) := by positivity
  have hr : 0 < r := lt_min zero_lt_one (div_pos hδ hden)
  refine ⟨r, hr, ?_⟩
  intro x hx y hy hxy
  have ha : |x.1 - y.1| ≤ 4 * T := by
    have h := abs_sub_le x.1 (0 : ℝ) y.1
    rw [sub_zero, zero_sub, abs_neg] at h
    exact h.trans (by linarith [hx.1, hy.1])
  have hη : |x.2 - y.2| < 2 * r := by
    have h := abs_sub_le x.2 (0 : ℝ) y.2
    rw [sub_zero, zero_sub, abs_neg] at h
    exact h.trans_lt (by linarith [hx.2, hy.2])
  have hη' : |x.2 - y.2| ≤ 2 := hη.le.trans (by
    linarith [show r ≤ 1 from min_le_left _ _])
  obtain ⟨m, hm⟩ := circle_sub_eq_int_mul (congrArg Prod.fst hxy)
  obtain ⟨n, hn⟩ := circle_sub_eq_int_mul (congrArg Prod.snd hxy)
  change (m : ℝ) * p = x.1 * v.1 + x.2 * e.1 - (y.1 * v.1 + y.2 * e.1) at hm
  change (n : ℝ) * p = x.1 * v.2 + x.2 * e.2 - (y.1 * v.2 + y.2 * e.2) at hn
  have hmK := abs_int_le_of_lift_difference hp ha hη' ((le_max_left _ _).trans_lt hK') hm
  have hnK := abs_int_le_of_lift_difference hp ha hη' ((le_max_right _ _).trans_lt hK') hn
  have hdet : planarDet v ((m : ℝ), (n : ℝ)) * p = (x.2 - y.2) * planarDet v e := by
    simp only [planarDet]
    linear_combination v.1 * hn - v.2 * hm
  have hz : (m, n) = (0 : ℤ × ℤ) := by
    by_contra hz
    have hδle := hsep (m, n) ⟨⟨hmK, hnK⟩, hz⟩
    rw [hdet, abs_mul] at hδle
    have hlt : |x.2 - y.2| * |planarDet v e| < δ := calc
      _ ≤ |x.2 - y.2| * (|planarDet v e| + 1) := by gcongr; linarith
      _ < (2 * r) * (|planarDet v e| + 1) :=
        mul_lt_mul_of_pos_right hη (by positivity)
      _ = r * (2 * (|planarDet v e| + 1)) := by ring
      _ ≤ δ := (le_div_iff₀ hden).mp (min_le_right _ _)
    exact (not_lt_of_ge hδle) hlt
  have hm₀ : m = 0 := congrArg Prod.fst hz
  have hn₀ : n = 0 := congrArg Prod.snd hz
  have hy₂ : x.2 = y.2 := by
    simp only [hm₀, hn₀, Int.cast_zero, planarDet, mul_zero, sub_zero, zero_mul] at hdet
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdet.symm).resolve_right he)
  have hy₁ : x.1 = y.1 := by
    rw [hm₀, Int.cast_zero, zero_mul, hy₂] at hm
    have h : (x.1 - y.1) * v.1 = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hv)
  exact Prod.ext hy₁ hy₂

/-- The absolute Jacobian of the tube lift is the Euclidean speed when the transverse vector
is a perpendicular unit vector. -/
theorem abs_planar_det_of_perpendicular_unit {v e : ℝ × ℝ}
    (horth : planarDot v e = 0) (hunit : planarNormSq e = 1) :
    |planarDet v e| = Real.sqrt (planarNormSq v) := by
  have hs : planarDet v e ^ 2 + planarDot v e ^ 2 = planarNormSq v * planarNormSq e := by
    unfold planarDet planarDot planarNormSq
    ring
  rw [horth, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, hunit, mul_one] at hs
  rw [← hs, Real.sqrt_sq_eq_abs]

/-- The incident time direction gives an injective tube on every segment required for Theorem 3(ii),
with transverse direction perpendicular to the incident flow. -/
theorem exists_angular_time_torus_tube_injOn {N : ℕ} (hN : 0 < N) {ε T : ℝ}
    (hε : 0 < ε) {e : ℝ × ℝ}
    (horth : planarDot (angularTime N) e = 0) (hunit : planarNormSq e = 1) :
    ∃ r > (0 : ℝ), Set.InjOn (torusTube (ε⁻¹ • angularTime N) e)
      {x | |x.1| < 2 * T ∧ |x.2| < r} := by
  let v := ε⁻¹ • angularTime N
  have hv : v.1 ≠ 0 := by
    change ε⁻¹ * (1 / (10 * (N : ℝ))) ≠ 0
    exact mul_ne_zero (inv_ne_zero hε.ne')
      (div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hN.ne')))
  have hirr : Irrational (v.2 / v.1) := by
    change Irrational ((ε⁻¹ * (angularTime N).2) / (ε⁻¹ * (angularTime N).1))
    rw [mul_div_mul_left _ _ (inv_ne_zero hε.ne')]
    exact irrational_angular_time_ratio hN
  have hve : planarDot v e = 0 := by
    change ε⁻¹ * (angularTime N).1 * e.1 + ε⁻¹ * (angularTime N).2 * e.2 = 0
    rw [mul_assoc, mul_assoc, ← mul_add]
    exact mul_eq_zero_of_right _ horth
  have hn : 0 < planarNormSq v :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hv) (sq_nonneg _)
  have he : planarDet v e ≠ 0 :=
    abs_pos.mp (by rw [abs_planar_det_of_perpendicular_unit hve hunit]; exact Real.sqrt_pos.2 hn)
  exact exists_torus_tube_injOn hv hirr he T

/-- The Jacobian columns of the Cartesian lift at every point are exactly `v` and `e`. -/
theorem fderiv_torus_tube_lift_columns (v e x : ℝ × ℝ) :
    fderiv ℝ (torusTubeLift v e) x (1, 0) = v ∧
      fderiv ℝ (torusTubeLift v e) x (0, 1) = e := by
  rw [(torusTubeLift v e).hasFDerivAt.fderiv]
  simp only [torus_tube_lift_apply, one_smul, zero_smul, add_zero, zero_add, and_self]

/-- The signed Cartesian Jacobian is constant throughout the tube. -/
theorem planar_det_fderiv_torus_tube_lift (v e x : ℝ × ℝ) :
    planarDet (fderiv ℝ (torusTubeLift v e) x (1, 0))
      (fderiv ℝ (torusTubeLift v e) x (0, 1)) = planarDet v e := by
  rw [(fderiv_torus_tube_lift_columns v e x).1, (fderiv_torus_tube_lift_columns v e x).2]

/-- The volume Jacobian of the tube lift is the same positive speed at every point
when the longitudinal direction is nonzero and the transverse vector is a perpendicular unit. -/
theorem abs_planar_det_fderiv_torus_tube_lift {v e : ℝ × ℝ} (x : ℝ × ℝ)
    (horth : planarDot v e = 0) (hunit : planarNormSq e = 1) :
    |planarDet (fderiv ℝ (torusTubeLift v e) x (1, 0))
      (fderiv ℝ (torusTubeLift v e) x (0, 1))| = Real.sqrt (planarNormSq v) := by
  rw [planar_det_fderiv_torus_tube_lift, abs_planar_det_of_perpendicular_unit horth hunit]

/-- Differentiation in the longitudinal coordinate is differentiation along the time flow.
For torus fields this applies to the lift of the field to the covering plane. -/
theorem hasDerivAt_torus_tube_lift {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : (ℝ × ℝ) → E} {f' : (ℝ × ℝ) →L[ℝ] E}
    {v e : ℝ × ℝ} {a η : ℝ} (hf : HasFDerivAt f f' (torusTubeLift v e (a, η))) :
    HasDerivAt (fun b : ℝ => f (torusTubeLift v e (b, η))) (f' v) a := by
  have hl : HasDerivAt (fun b : ℝ => torusTubeLift v e (b, η)) v a := by
    simpa only [torus_tube_lift_apply, id_eq, one_smul] using
      (((hasDerivAt_id a).smul_const v).add_const (η • e))
  exact hf.comp_hasDerivAt a hl

/-- The real-time derivative of the pulled-back field is `∂_τ = ε⁻¹ Ω · ∂_Θ` on its lift. -/
theorem deriv_angular_time_torus_tube_lift {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : (ℝ × ℝ) → E} {N : ℕ} {ε a η : ℝ} {e : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f (torusTubeLift (ε⁻¹ • angularTime N) e (a, η))) :
    deriv (fun b : ℝ => f (torusTubeLift (ε⁻¹ • angularTime N) e (b, η))) a =
      ε⁻¹ • fderiv ℝ f (torusTubeLift (ε⁻¹ • angularTime N) e (a, η)) (angularTime N) := by
  rw [← map_smul]
  exact (hasDerivAt_torus_tube_lift hf.hasFDerivAt).deriv

/-- Conjugacy on the torus itself: the derivative of a field along the tube equals the
derivative along angular translation at the corresponding torus point. -/
theorem deriv_torus_tube_eq_deriv_translate {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) → E)
    (v e : ℝ × ℝ) (a η : ℝ) :
    deriv (fun b : ℝ => F (torusTube v e (b, η))) a =
      deriv (fun t : ℝ => F (torusTube v e (a, η) +
        ((↑(t * v.1) : AddCircle (2 * Real.pi)), (↑(t * v.2) : AddCircle (2 * Real.pi))))) 0 := by
  let g : ℝ → E := fun t => F (torusTube v e (a, η) +
    ((↑(t * v.1) : AddCircle (2 * Real.pi)), (↑(t * v.2) : AddCircle (2 * Real.pi))))
  have hg : (fun b : ℝ => F (torusTube v e (b, η))) = fun b => g (b - a) := by
    funext b
    apply congrArg F
    have hl : torusTubeLift v e (b, η) =
        torusTubeLift v e (a, η) + ((b - a) • v) := by
      rw [torus_tube_lift_apply, torus_tube_lift_apply, sub_smul]
      abel
    change torusTube v e (b, η) =
      torusTube v e (a, η) + ((↑((b - a) * v.1) : AddCircle (2 * Real.pi)),
        (↑((b - a) * v.2) : AddCircle (2 * Real.pi)))
    unfold torusTube
    rw [hl]
    exact Prod.ext (AddCircle.coe_add _ _ _) (AddCircle.coe_add _ _ _)
  rw [hg, deriv_comp_sub_const, sub_self]

end NLW
