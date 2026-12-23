module

public import NLW.Cauchy.ConeOperator
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import NLW.Cauchy.ConeFree
import NLW.Cauchy.WeightedCone

/-! # Domain of dependence and uniqueness for mild waves on finite time slabs -/

public section

open Function MeasureTheory Set
open scoped BoundedContinuousFunction

namespace NLW

/-- A bounded continuous field satisfies the rescaled Duhamel equation with
nonlinearity `N` and free term `g` on the closed time slab `[0,b]`. -/
@[expose] def IsMildOn (N : ℝ → ℝ) (g : ℝ → Space → ℝ) (b : ℝ)
    (u : (ℝ × Space) →ᵇ ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) b, ∀ x : Space,
    u (t, x) = g t x - t ^ 2 * ∫ s in Ioc (0 : ℝ) 1, (1 - s) *
      ∫ η : UnitSphere, N (u (s * t, x + ((1 - s) * t) • (η : Space))) ∂sphereProb

/-- Pull back a continuous free term along the space and time dilation with tip `q`. -/
@[expose] def coneFreeTerm (g : ℝ → Space → ℝ) (hg : Continuous (uncurry g))
    (q : ℝ × Space) : C(UnitCone, ℝ) :=
  ⟨fun z => g (q.1 * z.val.1) (q.2 + q.1 • z.val.2),
    hg.comp ((continuous_const.mul (continuous_fst.comp continuous_subtypeVal)).prodMk
      (continuous_const.add ((continuous_const_smul q.1).comp
        (continuous_snd.comp continuous_subtypeVal))))⟩

/-- Pointwise evaluation of a free term pulled back to the unit cone. -/
@[simp] theorem coneFreeTerm_apply (g : ℝ → Space → ℝ) (hg : Continuous (uncurry g))
    (q : ℝ × Space) (z : UnitCone) :
    coneFreeTerm g hg q z = g (q.1 * z.val.1) (q.2 + q.1 • z.val.2) := rfl

/-- Apply a continuous nonlinearity pointwise to a continuous field on the unit cone. -/
@[expose] def coneNonlinearity (N : ℝ → ℝ) (hN : Continuous N)
    (f : C(UnitCone, ℝ)) : C(UnitCone, ℝ) :=
  ⟨N ∘ f, hN.comp f.continuous⟩

/-- Pointwise evaluation of the nonlinearity on the unit cone. -/
@[simp] theorem coneNonlinearity_apply (N : ℝ → ℝ) (hN : Continuous N)
    (f : C(UnitCone, ℝ)) (z : UnitCone) :
    coneNonlinearity N hN f z = N (f z) := rfl

/-- Pulling a mild solution back to the unit cone gives its fixed-point equation
on that cone, including when the tip lies at a time endpoint. -/
theorem cone_pull_eq_of_isMildOn {N : ℝ → ℝ} {g : ℝ → Space → ℝ} {b : ℝ}
    {u : (ℝ × Space) →ᵇ ℝ} (hu : IsMildOn N g b u) (hN : Continuous N)
    (hg : Continuous (uncurry g)) {q : ℝ × Space} (hq : q.1 ∈ Icc 0 b) :
    conePull u q = coneFreeTerm g hg q -
      q.1 ^ 2 • coneDuhamel (coneNonlinearity N hN (conePull u q)) := by
  ext z
  have hscaled : q.1 * z.val.1 ∈ Icc 0 b :=
    ⟨mul_nonneg hq.1 z.property.1,
      (mul_le_of_le_one_right hq.1 z.property.2.1).trans hq.2⟩
  have hI :
      (∫ s in Ioc (0 : ℝ) 1, (1 - s) *
        ∫ η : UnitSphere, N (u (s * (q.1 * z.val.1),
          q.2 + q.1 • z.val.2 + ((1 - s) * (q.1 * z.val.1)) • (η : Space))) ∂sphereProb) =
      ∫ s in Ioc (0 : ℝ) 1, (1 - s) * ∫ η : UnitSphere,
        coneNonlinearity N hN (conePull u q) (coneSample z (projIcc 0 1 zero_le_one s) η)
          ∂sphereProb := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    refine congrArg ((1 - s) * ·) ?_
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun η => ?_
    have hs' : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs
    have htime : s * (q.1 * z.val.1) = q.1 * (s * z.val.1) := by ring
    have hcoef : (1 - s) * (q.1 * z.val.1) = q.1 * ((1 - s) * z.val.1) := by ring
    simp only [coneNonlinearity_apply, conePull_apply, projIcc_of_mem _ hs',
      coneSample_fst, coneSample_snd]
    rw [htime, hcoef, smul_add, smul_smul, add_assoc]
  simp only [sub_apply, smul_apply, smul_eq_mul, conePull_apply, coneFreeTerm_apply,
    coneDuhamel_apply, hu _ hscaled, hI, mul_pow, mul_assoc]

/-- Two mild waves with the same globally Lipschitz nonlinearity agree on an
entire backward cone if their free terms agree there. -/
theorem cone_pull_eq_of_isMildOn_of_eq_free {N : ℝ → ℝ} {g h : ℝ → Space → ℝ}
    {b L : ℝ} {u v : (ℝ × Space) →ᵇ ℝ}
    (hu : IsMildOn N g b u) (hv : IsMildOn N h b v) (hN : Continuous N)
    (hg : Continuous (uncurry g)) (hh : Continuous (uncurry h))
    (hLip : ∀ r s : ℝ, |N r - N s| ≤ L * |r - s|)
    {q : ℝ × Space} (hq : q.1 ∈ Icc 0 b)
    (hfree : ∀ z : UnitCone,
      g (q.1 * z.val.1) (q.2 + q.1 • z.val.2) =
        h (q.1 * z.val.1) (q.2 + q.1 • z.val.2)) :
    conePull u q = conePull v q := by
  let U := conePull u q
  let V := conePull v q
  let NU := coneNonlinearity N hN U
  let NV := coneNonlinearity N hN V
  have hL : 0 ≤ L := by
    have h := hLip 1 0
    rw [sub_zero, abs_one, mul_one] at h
    exact (abs_nonneg _).trans h
  let c := q.1 ^ 2 * L + 1
  have hc : 0 < c := add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hL) zero_lt_one
  have hsmall : q.1 ^ 2 * L / c < 1 :=
    (div_lt_one hc).mpr (lt_add_of_pos_right _ zero_lt_one)
  let d := coneExp (-c) * (U - V)
  let δ := coneExp (-c) * (NU - NV)
  have hG : coneFreeTerm g hg q = coneFreeTerm h hh q :=
    ContinuousMap.ext hfree
  have hdiff : U - V = -(q.1 ^ 2 • coneDuhamel (NU - NV)) := by
    calc
      U - V = (coneFreeTerm g hg q - q.1 ^ 2 • coneDuhamel NU) -
          (coneFreeTerm h hh q - q.1 ^ 2 • coneDuhamel NV) :=
        congrArg₂ (· - ·) (cone_pull_eq_of_isMildOn hu hN hg hq)
          (cone_pull_eq_of_isMildOn hv hN hh hq)
      _ = _ := by
        rw [hG, map_sub, smul_sub]
        abel
  have hweight : d = -(q.1 ^ 2 • weightedCone c δ) := by
    change coneExp (-c) * (U - V) = -(q.1 ^ 2 • weightedCone c δ)
    rw [hdiff, mul_neg, mul_smul_comm, coneExp_mul_coneDuhamel]
  have hδ : ‖δ‖ ≤ L * ‖d‖ := by
    refine (ContinuousMap.norm_le _ (mul_nonneg hL (norm_nonneg d))).2 fun z => ?_
    calc
      ‖δ z‖ = ‖coneExp (-c) z‖ * |N (U z) - N (V z)| := by
        simp only [δ, NU, NV, mul_apply, sub_apply, coneNonlinearity_apply, norm_mul, Real.norm_eq_abs]
      _ ≤ ‖coneExp (-c) z‖ * (L * |U z - V z|) :=
        mul_le_mul_of_nonneg_left (hLip (U z) (V z)) (norm_nonneg _)
      _ = L * ‖d z‖ := by
        change _ = L * ‖(coneExp (-c) * (U - V)) z‖
        rw [mul_apply, norm_mul, sub_apply, Real.norm_eq_abs (U z - V z), mul_left_comm]
      _ ≤ L * ‖d‖ := mul_le_mul_of_nonneg_left (d.norm_coe_le_norm z) hL
  have hnorm : ‖d‖ ≤ (q.1 ^ 2 * L / c) * ‖d‖ := by
    calc
      ‖d‖ = q.1 ^ 2 * ‖weightedCone c δ‖ := by
        rw [hweight, norm_neg, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
      _ ≤ q.1 ^ 2 * ((1 / c) * ‖δ‖) :=
        mul_le_mul_of_nonneg_left
          (((weightedCone c).le_opNorm δ).trans
            (mul_le_mul_of_nonneg_right (norm_weightedCone_le hc) (norm_nonneg δ)))
          (sq_nonneg _)
      _ ≤ q.1 ^ 2 * ((1 / c) * (L * ‖d‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ (one_div_nonneg.mpr hc.le))
          (sq_nonneg _)
      _ = _ := by ring
  have hd : d = 0 := by
    apply norm_eq_zero.mp
    by_contra hne
    have hpos : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    have hlt := mul_lt_mul_of_pos_right hsmall hpos
    rw [one_mul] at hlt
    exact (not_lt_of_ge hnorm) hlt
  apply sub_eq_zero.mp
  have hcancel := congrArg (coneExp c * ·) hd
  simpa only [d, coneExp_mul_coneExp_neg_mul, mul_zero] using hcancel

/-- A mild wave at a given tip is determined by its free term on the backward
cone, for any finite time with a globally Lipschitz nonlinearity. -/
theorem mild_eq_at_tip_of_eq_free_on_cone {N : ℝ → ℝ} {g h : ℝ → Space → ℝ}
    {b L : ℝ} {u v : (ℝ × Space) →ᵇ ℝ}
    (hu : IsMildOn N g b u) (hv : IsMildOn N h b v) (hN : Continuous N)
    (hg : Continuous (uncurry g)) (hh : Continuous (uncurry h))
    (hLip : ∀ r s : ℝ, |N r - N s| ≤ L * |r - s|)
    {q : ℝ × Space} (hq : q.1 ∈ Icc 0 b)
    (hfree : ∀ z : UnitCone,
      g (q.1 * z.val.1) (q.2 + q.1 • z.val.2) =
        h (q.1 * z.val.1) (q.2 + q.1 • z.val.2)) : u q = v q := by
  simpa only [conePull_apply_coneTip] using congrArg (fun f : C(UnitCone, ℝ) => f coneTip)
    (cone_pull_eq_of_isMildOn_of_eq_free hu hv hN hg hh hLip hq hfree)

end NLW
