module

public import NLW.Angular.RoundSlowAllTimeWords
public import NLW.Angular.RoundSlowLocalCommutation
import all NLW.Angular.RoundSlowProjectedLifespan
import NLW.Angular.RoundSlowTameMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Nonlinear rotation words of the actual slow comparison -/

public section

open Filter MeasureTheory Set intervalIntegral
open scoped ContDiff InnerProductSpace Topology

namespace NLW

private theorem actualWord_split_length {ι : Type*} {w u v : List ι}
    (h : (u, v) ∈ slowWordProductRemainder w) :
    0 < u.length ∧ u.length + v.length = w.length := by
  induction w generalizing u v with
  | nil => simp [slowWordProductRemainder] at h
  | cons i w ih =>
    simp only [slowWordProductRemainder, List.mem_append, List.mem_map, List.mem_cons] at h
    rcases h with ⟨⟨a, b⟩, hm, he⟩ | ⟨⟨a, b⟩, hm, he⟩
    · cases he
      obtain ⟨ha, hs⟩ := ih hm
      exact ⟨ha, by simp only [List.length_cons]; omega⟩
    · cases he
      rcases hm with he | hm
      · cases he
        simp [Nat.add_comm]
      · obtain ⟨_, hs⟩ := ih hm
        simp only [List.length_cons]
        omega

/-- Solve an ordered finite spatial word division by recursion over the
shorter quotient words. -/
@[expose] noncomputable def roundSlowSpatialQuotient {ι : Type*} (f g : List ι → ℝ)
    (w : List ι) : ℝ :=
  (g w - ((slowWordProductRemainder w).attach.map (fun uv =>
    f uv.val.1 * roundSlowSpatialQuotient f g uv.val.2)).sum) / f []
termination_by w.length
decreasing_by
  have h := actualWord_split_length uv.property
  have hv : uv.val.2.length < w.length := by
    change 0 < uv.val.1.length ∧ uv.val.1.length + uv.val.2.length = w.length at h
    omega
  exact hv

/-- The spatial quotient recursion in terms of the ordered splits. -/
theorem roundSlowSpatialQuotient_eq {ι : Type*} (f g : List ι → ℝ) (w : List ι) :
    roundSlowSpatialQuotient f g w =
      (g w - ((slowWordProductRemainder w).map (fun (u, v) =>
        f u * roundSlowSpatialQuotient f g v)).sum) / f [] := by
  rw [roundSlowSpatialQuotient]
  congr 2
  let L := slowWordProductRemainder w
  let F (uv : List ι × List ι) := f uv.1 * roundSlowSpatialQuotient f g uv.2
  change (L.attach.map (F ∘ Subtype.val)).sum = (L.map F).sum
  rw [← List.map_map, List.attach_map_subtype_val]

/-- The quotient words satisfy the spatial Leibniz identity. -/
theorem roundSlowSpatialQuotient_product {ι : Type*} {f : List ι → ℝ}
    (hf : f [] ≠ 0) (g : List ι → ℝ) (w : List ι) :
    g w = f [] * roundSlowSpatialQuotient f g w +
      ((slowWordProductRemainder w).map (fun (u, v) =>
        f u * roundSlowSpatialQuotient f g v)).sum := by
  rw [roundSlowSpatialQuotient_eq]
  field_simp [hf]
  ring

/-- Continuity of finite quotient words in joint time and space follows
from continuity of the numerator and denominator words. -/
theorem continuousOn_roundSlowSpatialQuotient {ι X : Type*} [TopologicalSpace X]
    {U : Set X} {f g : List ι → X → ℝ} {N : ℕ}
    (h₀ : ∀ x ∈ U, f [] x ≠ 0)
    (hf : ∀ w : List ι, w.length ≤ N → ContinuousOn (f w) U)
    (hg : ∀ w : List ι, w.length ≤ N → ContinuousOn (g w) U) :
    ∀ w : List ι, w.length ≤ N → ContinuousOn
      (fun x => roundSlowSpatialQuotient (fun v => f v x) (fun v => g v x) w) U := by
  intro w
  induction w using WellFounded.induction (measure List.length).wf with
  | h w ih =>
    intro hw
    let L := slowWordProductRemainder w
    have hsum : ∀ (P : List (List ι × List ι)), (∀ uv ∈ P, uv ∈ L) →
        ContinuousOn (fun x => (P.map (fun (u, v) =>
          f u x * roundSlowSpatialQuotient (fun a => f a x) (fun a => g a x) v)).sum) U := by
      intro P hP
      induction P with
      | nil => exact continuousOn_const
      | cons uv P ihP =>
        obtain ⟨u, v⟩ := uv
        obtain ⟨hu, hs⟩ := actualWord_split_length (hP (u, v) List.mem_cons_self)
        exact ((hf u (by omega)).mul (ih v (show v.length < w.length by omega) (by omega))).add
          (ihP (fun uv huv => hP uv (List.mem_cons_of_mem _ huv)))
    exact (((hg w hw).sub (hsum L (fun _ h => h))).div (hf [] (Nat.zero_le _)) h₀).congr
      (fun x _ => roundSlowSpatialQuotient_eq _ _ w)

private theorem hasDerivAt_actualWord_list_sum {ι : Type*} (L : List ι)
    {f : ι → ℝ → ℝ} {g : ι → ℝ} {s : ℝ}
    (h : ∀ i ∈ L, HasDerivAt (f i) (g i) s) :
    HasDerivAt (fun t => (L.map (fun i => f i t)).sum) (L.map g).sum s := by
  induction L with
  | nil => exact hasDerivAt_const s 0
  | cons i L ih =>
    exact (h i List.mem_cons_self).add (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

/-- The spatial quotient recursion gives true rotation derivatives on a
neighborhood where the scalar denominator is nonzero. -/
theorem hasDerivAt_roundSlowSpatialQuotient {ι X : Type*}
    (γ : ι → X → ℝ → X) {J : ℝ} {f g : List ι → X → ℝ}
    {N : ℕ} {x : X} (i : ι) (hγ : γ i x 0 = x)
    (h₀ : ∀ᶠ s : ℝ in 𝓝 0, f [] (γ i x s) ≠ 0)
    (hf : ∀ w : List ι, w.length < N →
      HasDerivAt (fun s => f w (γ i x s)) (J * f (i :: w) x) 0)
    (hg : ∀ w : List ι, w.length < N →
      HasDerivAt (fun s => g w (γ i x s)) (J * g (i :: w) x) 0) :
    ∀ w : List ι, w.length < N →
      HasDerivAt (fun s => roundSlowSpatialQuotient
        (fun v => f v (γ i x s)) (fun v => g v (γ i x s)) w)
        (J * roundSlowSpatialQuotient (fun v => f v x) (fun v => g v x) (i :: w)) 0 := by
  let q (w : List ι) (y : X) := roundSlowSpatialQuotient (fun v => f v y) (fun v => g v y) w
  have hne : f [] x ≠ 0 := by simpa only [hγ] using h₀.self_of_nhds
  intro w
  induction w using WellFounded.induction (measure List.length).wf with
  | h w ih =>
    intro hw
    let L := slowWordProductRemainder w
    let R (y : X) := (L.map (fun (u, v) => f u y * q v y)).sum
    let T := (L.map (fun (u, v) => J * f (i :: u) x * q v x + f u x * (J * q (i :: v) x))).sum
    have hdR : HasDerivAt (fun s => R (γ i x s)) T 0 := by
      apply hasDerivAt_actualWord_list_sum L
      rintro ⟨u, v⟩ huv
      obtain ⟨hu, hs⟩ := actualWord_split_length huv
      have hd := (hf u (by omega)).mul (ih v (show v.length < w.length by omega) (by omega))
      change HasDerivAt (fun s => f u (γ i x s) * q v (γ i x s))
        (J * f (i :: u) x * q v (γ i x 0) + f u (γ i x 0) * (J * q (i :: v) x)) 0 at hd
      simpa only [hγ] using hd
    have hdF := hf [] (show ([] : List ι).length < N from
      (Nat.zero_le w.length).trans_lt hw)
    have hq₀ (s : ℝ) : q w (γ i x s) = (g w (γ i x s) - R (γ i x s)) / f [] (γ i x s) :=
      roundSlowSpatialQuotient_eq _ _ w
    have hd := ((hg w hw).sub hdR).div hdF (by simpa only [hγ] using hne)
    have hdq := hd.congr_of_eventuallyEq (Eventually.of_forall hq₀)
    have hsum (P : List (List ι × List ι)) :
        (P.map (fun (u, v) => J * f (i :: u) x * q v x + f u x * (J * q (i :: v) x))).sum =
          J * ((P.map (fun (u, v) => f (i :: u) x * q v x)).sum +
            (P.map (fun (u, v) => f u x * q (i :: v) x)).sum) := by
      induction P with
      | nil => simp
      | cons uv P ihP =>
        obtain ⟨u, v⟩ := uv
        simp only [List.map_cons, List.sum_cons, ihP]
        ring
    have hprod : g (i :: w) x = f [] x * q (i :: w) x + f [i] x * q w x +
        (L.map (fun (u, v) => f (i :: u) x * q v x)).sum +
        (L.map (fun (u, v) => f u x * q (i :: v) x)).sum := by
      have hh := roundSlowSpatialQuotient_product (f := fun v => f v x) hne (fun v => g v x) (i :: w)
      change g (i :: w) x = f [] x * q (i :: w) x +
        ((slowWordProductRemainder (i :: w)).map (fun (u, v) => f u x * q v x)).sum at hh
      rw [hh]
      simp only [slowWordProductRemainder, List.map_append, List.map_map, List.map_cons,
        List.sum_append, List.sum_cons, Function.comp_def, L]
      ring
    have hprod₀ := roundSlowSpatialQuotient_product (f := fun v => f v x) hne (fun v => g v x) w
    change g w x = f [] x * q w x + R x at hprod₀
    convert hdq using 1
    simp only [Pi.sub_apply, hγ, T, hsum, hprod, hprod₀]
    field_simp [hne]
    simp only [q]
    ring_nf
    rw [congrArg R hγ]
    ring

private noncomputable def actualSlowRotation (ij : Fin 3 × Fin 3) (x : UnitSphere) (s : ℝ) :
    UnitSphere :=
  if h : ij.1 ≠ ij.2 then sphereMap (rotPlane ij.1 ij.2 h s) x else x

private theorem actualSlowRotation_zero (ij : Fin 3 × Fin 3) (x : UnitSphere) :
    actualSlowRotation ij x 0 = x := by
  by_cases hij : ij.1 ≠ ij.2
  · rw [actualSlowRotation, dite_eq_left hij]
    exact Subtype.ext (rot_plane_zero_apply _ _ hij x)
  · simp only [actualSlowRotation, dite_eq_right hij]

private theorem continuous_actualSlowRotation (ij : Fin 3 × Fin 3) (x : UnitSphere) :
    Continuous (actualSlowRotation ij x) := by
  by_cases hij : ij.1 ≠ ij.2
  · have h : actualSlowRotation ij x = fun s => sphereMap (rotPlane ij.1 ij.2 hij s) x := by
      funext s
      rw [actualSlowRotation, dite_eq_left hij]
    rw [h]
    exact continuous_roundSlow_rotPlane ij.1 ij.2 hij x
  · have h : actualSlowRotation ij x = fun _ => x := by
      funext s
      rw [actualSlowRotation, dite_eq_right hij]
    rw [h]
    exact continuous_const

private theorem scaledSphereWord_of_actualSlowRotation {J : ℝ} (hJ : J ≠ 0)
    {N : ℕ} {f : List (Fin 3 × Fin 3) → UnitSphere → ℝ}
    (hf : ∀ w : List (Fin 3 × Fin 3), w.length < N →
      ∀ ij x, HasDerivAt (fun s => f w (actualSlowRotation ij x s))
        (J * f (ij :: w) x) 0) :
    ∀ w : List (Fin 3 × Fin 3), w.length ≤ N → scaledSphereWord J w (f []) = f w := by
  intro w
  induction w with
  | nil => exact fun _ => rfl
  | cons ij w ih =>
    intro hw
    have hw' : w.length < N := by simp only [List.length_cons] at hw; omega
    funext x
    have hd := hf w hw' ij x
    simp only [scaledSphereWord, ih hw'.le, sphereAngularDerivative]
    by_cases hij : ij.1 ≠ ij.2
    · rw [dite_eq_left hij]
      simp only [actualSlowRotation, dite_eq_left hij] at hd
      rw [hd.deriv, ← mul_assoc, inv_mul_cancel₀ hJ, one_mul]
    · rw [dite_eq_right hij, mul_zero]
      simp only [actualSlowRotation, dite_eq_right hij] at hd
      have hzero := hd.deriv
      simp only [deriv_const] at hzero
      exact (eq_zero_of_ne_zero_of_mul_left_eq_zero hJ hzero.symm).symm

private theorem roundSlow_actualWords_of_uniform
    {a b J : ℝ} (hJ : J ≠ 0) {N : ℕ}
    {z : (n : ℕ) → ℝ → roundPolynomialTrial n} {φ : ℕ → ℕ}
    {W : ℝ → C(UnitSphere, ℝ)}
    (hz : ∀ n, ContinuousOn (z n) (Icc a b))
    (hconv : ∀ w : List (Fin 3 × Fin 3), w.length ≤ N →
      TendstoUniformly (fun n (q : Icc a b × UnitSphere) =>
        roundPolynomialTrialWord (φ n) J w (z (φ n) q.1) q.2)
        (fun q => scaledSphereWord J w (W q.1) q.2) atTop) :
    (∀ w : List (Fin 3 × Fin 3), w.length ≤ N →
      Continuous (fun q : Icc a b × UnitSphere => scaledSphereWord J w (W q.1) q.2)) ∧
    ∀ w : List (Fin 3 × Fin 3), w.length < N → ∀ (t : Icc a b) ij x,
      HasDerivAt (fun s => scaledSphereWord J w (W t) (actualSlowRotation ij x s))
        (J * scaledSphereWord J (ij :: w) (W t) x) 0 := by
  have hc (w : List (Fin 3 × Fin 3)) (hw : w.length ≤ N) :
      Continuous (fun q : Icc a b × UnitSphere => scaledSphereWord J w (W q.1) q.2) := by
    apply (hconv w hw).continuous
    apply Eventually.frequently
    apply Eventually.of_forall
    intro n
    exact continuous_eval.comp
      ((((roundPolynomialTrialWord (φ n) J w).continuous.comp
        ((hz (φ n)).domRestrict)).comp continuous_fst).prodMk continuous_snd)
  refine ⟨hc, ?_⟩
  intro w hw t ij x
  have hw' : (ij :: w).length ≤ N := by simp only [List.length_cons]; omega
  have hc' : Continuous (fun y : UnitSphere => scaledSphereWord J (ij :: w) (W t) y) :=
    (hc (ij :: w) hw').comp (continuous_const.prodMk continuous_id)
  have hv := (hconv (ij :: w) hw').comp (fun y : UnitSphere => (t, y))
  by_cases hij : ij.1 ≠ ij.2
  · let u (n : ℕ) : Space → ℝ :=
      scaledAngularWord J w (roundPolynomialTrialLift (φ n) (z (φ n) t))
    have hu := (hconv w hw.le).comp (fun y : UnitSphere => (t, y))
    simp only [Function.comp_def, roundPolynomialTrialWord_apply] at hu
    have he (n : ℕ) (y : UnitSphere) :
        angularDerivative ij.1 ij.2 (u n) y =
          J * roundPolynomialTrialWord (φ n) J (ij :: w) (z (φ n) t) y := by
      simp only [roundPolynomialTrialWord_apply, scaledAngularWord, ← mul_assoc, mul_inv_cancel₀ hJ,
        one_mul, u]
    have hv' := (@Real.uniformContinuous_const_mul J).comp_tendstoUniformly hv
    have hv'' : TendstoUniformly (fun n y => angularDerivative ij.1 ij.2 (u n) (y : UnitSphere))
        (fun y => J * scaledSphereWord J (ij :: w) (W t) y) atTop := by
      simpa only [Function.comp_def, he] using hv'
    have hd := hasDerivAt_rotPlane_of_tendstoUniformly
      (fun n => contDiff_scaledAngularWord J w
        (contDiff_of_mem_roundPolynomialSpace (roundPolynomialTrialLift (φ n) (z (φ n) t)).property))
      (hc'.const_mul J) ij.1 ij.2 hij hu hv'' x 0
    simpa only [actualSlowRotation, dite_eq_left hij,
      show sphereMap (rotPlane ij.1 ij.2 hij 0) x = x from
        Subtype.ext (rot_plane_zero_apply _ _ hij x)] using hd
  · have hzero : scaledSphereWord J (ij :: w) (W t) x = 0 := by
      simp only [scaledSphereWord, sphereAngularDerivative, dite_eq_right hij, mul_zero]
    simp only [actualSlowRotation, dite_eq_right hij, hzero, mul_zero]
    exact hasDerivAt_const _ _


private abbrev SlowRotationWord := List (Fin 3 × Fin 3)

private structure ActualSlowWordFamily (a b J : ℝ) (N : ℕ) where
  val : SlowRotationWord → ℝ → UnitSphere → ℝ
  continuous : ∀ w, w.length ≤ N → Continuous (fun q : Icc a b × UnitSphere => val w q.1 q.2)
  rotation : ∀ w, w.length < N → ∀ t ∈ Icc a b, ∀ ij x,
    HasDerivAt (fun s => val w t (actualSlowRotation ij x s)) (J * val (ij :: w) t x) 0

private theorem ActualSlowWordFamily.eq_word {a b J : ℝ} {N : ℕ} (hJ : J ≠ 0)
    (f : ActualSlowWordFamily a b J N) (w : SlowRotationWord) (hw : w.length ≤ N)
    {t : ℝ} (ht : t ∈ Icc a b) :
    scaledSphereWord J w (f.val [] t) = f.val w t :=
  scaledSphereWord_of_actualSlowRotation hJ (fun v hv => f.rotation v hv t ht) w hw

private def ActualSlowWordFamily.restrict {a b J : ℝ} {N M : ℕ}
    (f : ActualSlowWordFamily a b J N) (h : M ≤ N) : ActualSlowWordFamily a b J M :=
  ⟨f.val, fun w hw => f.continuous w (hw.trans h),
    fun w hw => f.rotation w (hw.trans_le h)⟩

private def ActualSlowWordFamily.add {a b J : ℝ} {N : ℕ}
    (f g : ActualSlowWordFamily a b J N) : ActualSlowWordFamily a b J N where
  val w t x := f.val w t x + g.val w t x
  continuous w hw := (f.continuous w hw).add (g.continuous w hw)
  rotation w hw t ht ij x := by
    rw [mul_add]
    exact (f.rotation w hw t ht ij x).add (g.rotation w hw t ht ij x)

private def ActualSlowWordFamily.constMul {a b J : ℝ} {N : ℕ}
    (f : ActualSlowWordFamily a b J N) (c : ℝ) : ActualSlowWordFamily a b J N where
  val w t x := c * f.val w t x
  continuous w hw := (f.continuous w hw).const_mul c
  rotation w hw t ht ij x := by
    rw [mul_left_comm J c]
    exact (f.rotation w hw t ht ij x).const_mul c

private def ActualSlowWordFamily.scalar {a b J : ℝ} (N : ℕ)
    (r : ℝ → ℝ) (hr : ContinuousOn r (Icc a b)) : ActualSlowWordFamily a b J N where
  val w t _ := if w.isEmpty then r t else 0
  continuous w _ := by
    cases w
    · exact hr.domRestrict.comp continuous_fst
    · exact continuous_const
  rotation w _ t _ ij x := by
    change HasDerivAt (fun _ : ℝ => if w.isEmpty then r t else 0)
      (J * (if (ij :: w).isEmpty then r t else 0)) 0
    simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, mul_zero]
    exact hasDerivAt_const _ _

private def ActualSlowWordFamily.append {a b J : ℝ} {N M : ℕ}
    (f : ActualSlowWordFamily a b J N) (v : SlowRotationWord) (h : M + v.length ≤ N) :
    ActualSlowWordFamily a b J M where
  val w := f.val (w ++ v)
  continuous w hw := f.continuous _ (by simp only [List.length_append]; omega)
  rotation w hw := f.rotation (w ++ v) (by simp only [List.length_append]; omega)

private noncomputable def ActualSlowWordFamily.finsetSum {a b J : ℝ} {N : ℕ} {ι : Type*}
    (S : Finset ι) (f : ι → ActualSlowWordFamily a b J N) : ActualSlowWordFamily a b J N where
  val w t x := ∑ i ∈ S, (f i).val w t x
  continuous w hw := continuous_finsetSum _ (fun i _ => (f i).continuous w hw)
  rotation w hw t ht ij x := by
    rw [Finset.mul_sum]
    exact HasDerivAt.fun_sum (fun i _ => (f i).rotation w hw t ht ij x)

private noncomputable def ActualSlowWordFamily.quot {a b J : ℝ} {N : ℕ}
    (f g : ActualSlowWordFamily a b J N)
    (h₀ : ∀ t ∈ Icc a b, ∀ x, f.val [] t x ≠ 0) : ActualSlowWordFamily a b J N where
  val w t x := roundSlowSpatialQuotient (fun v => f.val v t x) (fun v => g.val v t x) w
  continuous w hw := by
    apply continuousOn_univ.mp
    exact continuousOn_roundSlowSpatialQuotient (U := univ)
      (fun q _ => h₀ q.1 q.1.property q.2) (fun v hv => (f.continuous v hv).continuousOn)
      (fun v hv => (g.continuous v hv).continuousOn) w hw
  rotation w hw t ht ij x := hasDerivAt_roundSlowSpatialQuotient actualSlowRotation ij
    (actualSlowRotation_zero ij x) (Eventually.of_forall (fun s => h₀ t ht _))
    (fun v hv => f.rotation v hv t ht ij x) (fun v hv => g.rotation v hv t ht ij x) w hw

private theorem ActualSlowWordFamily.quot_nil {a b J : ℝ} {N : ℕ}
    (f g : ActualSlowWordFamily a b J N)
    (h₀ : ∀ t ∈ Icc a b, ∀ x, f.val [] t x ≠ 0) (t : ℝ) (x : UnitSphere) :
    (f.quot g h₀).val [] t x = g.val [] t x / f.val [] t x := by
  change roundSlowSpatialQuotient _ _ [] = _
  rw [roundSlowSpatialQuotient_eq]
  simp only [slowWordProductRemainder, List.map_nil, List.sum_nil, sub_zero]

private noncomputable def actualSlowFamilyOfTrial
    {a b J : ℝ} (hJ : J ≠ 0) {N : ℕ}
    {z : (n : ℕ) → ℝ → roundPolynomialTrial n} {φ : ℕ → ℕ} {W : ℝ → C(UnitSphere, ℝ)}
    (hz : ∀ n, ContinuousOn (z n) (Icc a b))
    (hconv : ∀ w : SlowRotationWord, w.length ≤ N →
      TendstoUniformly (fun n (q : Icc a b × UnitSphere) =>
        roundPolynomialTrialWord (φ n) J w (z (φ n) q.1) q.2)
        (fun q => scaledSphereWord J w (W q.1) q.2) atTop) : ActualSlowWordFamily a b J N :=
  let h := roundSlow_actualWords_of_uniform hJ hz hconv
  ⟨fun w t => scaledSphereWord J w (W t), h.1, fun w hw t ht => h.2 w hw ⟨t, ht⟩⟩

private noncomputable def actualSlowFamilyOfSource {a b J : ℝ} (hJ : J ≠ 0) (N : ℕ) {S : Space → ℝ}
    (hS : ContDiff ℝ ∞ S) : ActualSlowWordFamily a b J N where
  val w _ x := scaledAngularWord J w S x
  continuous w _ := (contDiff_scaledAngularWord J w hS).continuous.comp
    (continuous_subtypeVal.comp continuous_snd)
  rotation w _ t ht ij x := by
    by_cases hij : ij.1 ≠ ij.2
    · have hd := hasDerivAt_restrict_rotPlane (contDiff_scaledAngularWord J w hS) ij.1 ij.2 hij x 0
      rw [show sphereMap (rotPlane ij.1 ij.2 hij 0) x = x from
        Subtype.ext (rot_plane_zero_apply _ _ hij x)] at hd
      simp only [actualSlowRotation, dite_eq_left hij]
      simpa only [scaledAngularWord, ← mul_assoc, mul_inv_cancel₀ hJ, one_mul] using hd
    · have hz : scaledAngularWord J (ij :: w) S x = 0 := by
        simp only [scaledAngularWord, angularDerivative, not_ne_iff.mp hij, sub_self, map_zero, mul_zero]
      simp only [actualSlowRotation, dite_eq_right hij, hz, mul_zero]
      exact hasDerivAt_const (0 : ℝ) (scaledAngularWord J w S x)


/-- The actual Galerkin limit on a fixed open spatial region where the
pointwise slow equation holds has the whole finite mixed velocity
hierarchy. The nonlinear words and their joint continuity are consequences
of the uniform rotation-word convergence, including the inverse mass.
The region can contain the full family of smaller moving disks. -/
theorem exists_bound_roundSlow_actual_trial_words
    (N : ℕ) {B M Γ : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) :
    ∃ C ≥ (0 : ℝ), ∀ {a b J ε c₀ : ℝ}, a < b → 0 < J → 0 < ε → ε ^ 2 ≤ a → b ≤ 3 / 2 →
      ∀ (r : ℝ → ℝ), ContDiff ℝ ∞ r → ∀ {S : Space → ℝ} (_hS : ContDiff ℝ ∞ S)
      {D : Set UnitSphere}, IsOpen D →
      ∀ {z : (n : ℕ) → ℝ → roundPolynomialTrial n × roundPolynomialTrial n}
        {φ : ℕ → ℕ} {W G : ℝ → C(UnitSphere, ℝ)},
      (∀ n, IsIntervalODESolution (roundSlowTrialField n J (ε ^ 2 * c₀) r
        (fun _ => ⟨fun x => S x, _hS.continuous.comp continuous_subtypeVal⟩)) (z n) a b) →
      (∀ w : List (Fin 3 × Fin 3), w.length ≤ N + 2 →
        TendstoUniformly (fun n (q : Icc a b × UnitSphere) =>
          roundPolynomialTrialWord (φ n) J w (z (φ n) q.1).1 q.2)
          (fun q => scaledSphereWord J w (W q.1) q.2) atTop ∧
        TendstoUniformly (fun n (q : Icc a b × UnitSphere) =>
          roundPolynomialTrialWord (φ n) J w (z (φ n) q.1).2 q.2)
          (fun q => scaledSphereWord J w (G q.1) q.2) atTop) →
      (∀ w : List (Fin 3 × Fin 3), w.length ≤ N + 2 → ∀ t ∈ Icc a b, ∀ x : UnitSphere,
        |scaledSphereWord J w (W t) x| ≤ B * ε ^ 2 ∧
        |scaledSphereWord J w (G t) x| ≤ B * ε ^ 2) →
      (∀ w : List (Fin 3 × Fin 3), w.length ≤ N → ∀ x ∈ D,
        |scaledAngularWord J w S (x : Space)| ≤ M * ε ^ 2) →
      (∀ t ∈ Icc a b, ∀ x : UnitSphere, 1 / 2 ≤ r t + W t x ∧
        t / 2 ≤ outgoingSlowA ε c₀ t (r t + W t x)) →
      (∀ t ∈ Icc a b, ∀ x ∈ D,
        HasDerivWithinAt (fun s => r s + W s x)
          ((S x + ε ^ 2 * Γ - ((J ^ 2)⁻¹ / 2) * sphereLaplacian (G t) x) /
            outgoingSlowA ε c₀ t (r t + W t x)) (Icc a b) t) →
      ∀ j (w : List (Fin 3 × Fin 3)), 0 < j + w.length → j + w.length ≤ N →
        ∀ t ∈ Icc a b, ∀ x ∈ D,
        |iteratedDerivWithin j
          (fun s => scaledSphereWord J w (fun y => r s + W s y) x) (Icc a b) t| ≤
          C * ε ^ 2 / t ^ j := by
  let BM := B + (M + |Γ| + (9 / 4) * B)
  have hBM : 0 ≤ BM := by dsimp only [BM]; positivity
  obtain ⟨C, hC, htime⟩ := exists_bound_iteratedDerivWithin_roundSlow_word_velocity N hBM
    (by norm_num : (0 : ℝ) ≤ 3 / 2) (by norm_num : (0 : ℝ) ≤ 9 / 8)
  refine ⟨C, hC, ?_⟩
  intro a b J ε c₀ hab hJ hε ha hb r hr S hS D hD z φ W G hz hconv hwords hsource hpos hpde
  have ha₀ : 0 < a := (sq_pos_of_pos hε).trans_le ha
  have hzc n := HasDerivWithinAt.continuousOn (hz n)
  let wF := actualSlowFamilyOfTrial hJ.ne' (fun n => (hzc n).fst)
    (fun w hw => (hconv w hw).1)
  let gF := actualSlowFamilyOfTrial hJ.ne' (fun n => (hzc n).snd)
    (fun w hw => (hconv w hw).2)
  let vF := (ActualSlowWordFamily.scalar N r hr.continuous.continuousOn).add
    (wF.restrict (show N ≤ N + 2 by omega))
  have hv0 (t : ℝ) (x : UnitSphere) : vF.val [] t x = r t + W t x := rfl
  have hvN (w : SlowRotationWord) (hw : 0 < w.length) (t : ℝ) (x : UnitSphere) :
      vF.val w t x = scaledSphereWord J w (W t) x := by
    cases w with
    | nil => simp at hw
    | cons ij v =>
      change (0 : ℝ) + scaledSphereWord J (ij :: v) (W t) x = _
      exact zero_add _
  have hvpos (t : ℝ) (ht : t ∈ Icc a b) (x : UnitSphere) :
      vF.val [] t x ≠ 0 := ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hpos t ht x).1)
  let oneF := ActualSlowWordFamily.scalar (a := a) (b := b) (J := J) N (fun _ => 1) continuousOn_const
  let invF := vF.quot oneF hvpos
  let affF := ActualSlowWordFamily.scalar (a := a) (b := b) (J := J) N
    (fun t => t - 1 - ε ^ 2 * c₀) ((continuous_id.sub continuous_const).sub continuous_const).continuousOn
  let massF := invF.add affF
  have hmass0 (t : ℝ) (x : UnitSphere) :
      massF.val [] t x = outgoingSlowA ε c₀ t (r t + W t x) := by
    change invF.val [] t x + (t - 1 - ε ^ 2 * c₀) = _
    rw [ActualSlowWordFamily.quot_nil]
    change 1 / (r t + W t x) + (t - 1 - ε ^ 2 * c₀) = _
    unfold outgoingSlowA
    ring
  have hmasspos (t : ℝ) (ht : t ∈ Icc a b) (x : UnitSphere) :
      massF.val [] t x ≠ 0 := by
    rw [hmass0]
    exact ne_of_gt ((half_pos (ha₀.trans_le ht.1)).trans_le (hpos t ht x).2)
  let L : Finset (Fin 3 × Fin 3) := Finset.univ
  let lapF := ActualSlowWordFamily.finsetSum L (fun ij =>
    gF.append (M := N) [ij, ij] (by simp))
  let sF := (actualSlowFamilyOfSource (a := a) (b := b) hJ.ne' N hS).add
    (ActualSlowWordFamily.scalar N (fun _ => ε ^ 2 * Γ) continuousOn_const)
  let forceF := sF.add (lapF.constMul (-(1 / 4)))
  let qF := massF.quot forceF hmasspos
  have hforce0 (t : ℝ) (x : UnitSphere) :
      forceF.val [] t x = S x + ε ^ 2 * Γ - ((J ^ 2)⁻¹ / 2) * sphereLaplacian (G t) x := by
    change S x + ε ^ 2 * Γ + -(1 / 4 : ℝ) *
      (∑ ij ∈ L, scaledSphereWord J [ij, ij] (G t) x) = _
    have h := congrFun (inv_sq_mul_sphereLaplacian_eq_sum_scaledSphereWord J (G t)) x
    change (J ^ 2)⁻¹ * sphereLaplacian (G t) x = _ at h
    calc
      _ = S x + ε ^ 2 * Γ - (1 / 2 : ℝ) * ((J ^ 2)⁻¹ * sphereLaplacian (G t) x) := by
        rw [h]
        dsimp only [L]
        ring
      _ = _ := by ring
  have hq0 (t : ℝ) (x : UnitSphere) :
      qF.val [] t x =
        (S x + ε ^ 2 * Γ - ((J ^ 2)⁻¹ / 2) * sphereLaplacian (G t) x) /
          outgoingSlowA ε c₀ t (r t + W t x) := by
    rw [ActualSlowWordFamily.quot_nil, hmass0, hforce0]
  have hcont (f : ActualSlowWordFamily a b J N) (w : SlowRotationWord) (hw : w.length ≤ N) :
      ContinuousOn (fun q : ℝ × UnitSphere => f.val w q.1 q.2)
        (Icc a b ×ˢ (univ : Set UnitSphere)) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hmap : Continuous (fun q : ↥(Icc a b ×ˢ (univ : Set UnitSphere)) =>
        ((⟨q.1.1, q.2.1⟩ : Icc a b), q.1.2)) :=
      (continuous_subtypeVal.fst.subtype_mk (fun q => q.2.1)).prodMk continuous_subtypeVal.snd
    exact (f.continuous w hw).comp hmap
  have hrIntegral (u v : ℝ) (x : UnitSphere)
      (hsub : ∀ s ∈ uIcc u v, (s, x) ∈ Icc a b ×ˢ D) :
      vF.val [] v x - vF.val [] u x = ∫ s in u..v, qF.val [] s x := by
    have hx : x ∈ D := (hsub u left_mem_uIcc).2
    have hsub' : uIcc u v ⊆ Icc a b := fun s hs => (hsub s hs).1
    have hc : ContinuousOn (fun s => qF.val [] s x) (Icc a b) := by
      exact (hcont qF [] (Nat.zero_le _)).comp (continuous_id.prodMk continuous_const).continuousOn
        (fun s hs => ⟨hs, mem_univ _⟩)
    symm
    exact intervalIntegral.integral_eq_sub_of_hasDeriv_right
      (fun s hs => ((hpde s (hsub' hs) x hx).congr_deriv (hq0 s x).symm).continuousWithinAt.mono hsub')
      (fun s hs => by
        have hl : a ≤ min u v := (hsub' (show min u v ∈ uIcc u v from
          ⟨le_rfl, min_le_max⟩)).1
        have hr' : max u v ≤ b := (hsub' (show max u v ∈ uIcc u v from
          ⟨min_le_max, le_rfl⟩)).2
        exact (((hpde s (hsub' ⟨hs.1.le, hs.2.le⟩) x hx).congr_deriv
          (hq0 s x).symm).hasDerivAt (Icc_mem_nhds (hl.trans_lt hs.1)
          (hs.2.trans_le hr'))).hasDerivWithinAt)
      ((hc.mono hsub').intervalIntegrable)
  have hRate (w : SlowRotationWord) (hw : w.length ≤ N) (t : ℝ) (ht : t ∈ Icc a b)
      (x : UnitSphere) (hx : x ∈ D) :
      HasDerivWithinAt (fun s => vF.val w s x) (qF.val w t x) (Icc a b) t := by
    have hΩ : Icc a b ×ˢ D ∈ 𝓝[Icc a b ×ˢ (univ : Set UnitSphere)] (t, x) :=
      mem_nhdsWithin_prod_iff.mpr ⟨Icc a b, self_mem_nhdsWithin, D,
        mem_nhdsWithin_of_mem_nhds (hD.mem_nhds hx), Subset.rfl⟩
    have hQcont (u : SlowRotationWord) (hu : u.length ≤ N) :
        ContinuousOn (fun q : ℝ × UnitSphere => scaledSphereWord J u (qF.val [] q.1) q.2)
          (Icc a b ×ˢ D) :=
      ((hcont qF u hu).mono (prod_mono le_rfl (subset_univ _))).congr (fun q hq =>
        congrFun (qF.eq_word hJ.ne' u hu hq.1) q.2)
    have hrot (u : SlowRotationWord) (hu : u.length < N) :
        ∀ s y, (s, y) ∈ Icc a b ×ˢ D → ∀ i j (hij : i ≠ j),
        DifferentiableAt ℝ
          (fun l => scaledSphereWord J u (vF.val [] s) (sphereMap (rotPlane i j hij l) y)) 0 ∧
        DifferentiableAt ℝ
          (fun l => scaledSphereWord J u (qF.val [] s) (sphereMap (rotPlane i j hij l) y)) 0 := by
      intro s y hs i j hij
      rw [vF.eq_word hJ.ne' u hu.le hs.1, qF.eq_word hJ.ne' u hu.le hs.1]
      exact ⟨by simpa only [actualSlowRotation, dite_eq_left hij] using
        (vF.rotation u hu s hs.1 (i, j) y).differentiableAt,
        by simpa only [actualSlowRotation, dite_eq_left hij] using
        (qF.rotation u hu s hs.1 (i, j) y).differentiableAt⟩
    have h := hasDerivWithinAt_scaledSphereWord_of_local_integral ht hΩ hQcont hrot hrIntegral w hw
    rw [qF.eq_word hJ.ne' w hw ht] at h
    exact h.congr_of_mem (fun s hs => congrFun (vF.eq_word hJ.ne' w hw hs).symm x) ht
  intro j w hj hw t ht x hx
  have hc (f : ActualSlowWordFamily a b J N) (u : SlowRotationWord) (hu : u.length ≤ N) :
      ContinuousOn (fun s => f.val u s x) (Icc a b) :=
    (hcont f u hu).comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs => ⟨hs, mem_univ _⟩)
  have hh := htime (I := Icc a b) (uniqueDiffOn_Icc hab)
    (V := fun u s => vF.val u s x) (U := fun u s => invF.val u s x)
    (F := fun u s => forceF.val u s x) (Q := fun u s => qF.val u s x)
    (δ := ε ^ 2) (c := ε ^ 2 * c₀) (sq_nonneg _)
    (fun s hs => ⟨ha₀.trans_le hs.1, ha.trans hs.1, hs.2.trans hb⟩)
    (hc vF) (hc forceF) (fun s hs => (hpos s hs x).1) (fun s hs => by
      change s / 2 ≤ massF.val [] s x
      rw [hmass0]
      exact (hpos s hs x).2)
    (fun u _ s hs => roundSlowSpatialQuotient_product (f := fun v => vF.val v s x)
      (hvpos s hs x) (fun v => oneF.val v s x) u)
    (fun u _ s hs => roundSlowSpatialQuotient_product (f := fun v => massF.val v s x)
      (hmasspos s hs x) (fun v => forceF.val v s x) u)
    (fun u hu s hs => hRate u hu s hs x hx) (L.toList.map (fun ij => (ij, ij))) (fun _ => 1 / 8) ?_ ?_ ?_ ?_ j w hj hw t ht
  · exact (iteratedDerivWithin_congr (fun s hs => congrFun (vF.eq_word hJ.ne' w (by omega) hs) x)
      ht).symm ▸ hh
  · rw [List.map_map, Finset.sum_map_toList]
    norm_num [L, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  · intro u hu s hs
    have hd (ij : Fin 3 × Fin 3) :=
      hasDerivWithinAt_roundSlow_potential_word_of_trials hz (u ++ [ij, ij])
        (hconv _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)).1
        (hconv _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)).2 hs x
    have hs₀ := (hasDerivAt_const s (sF.val u s x)).hasDerivWithinAt (s := Icc a b)
    have hL := HasDerivWithinAt.fun_sum (u := L) (fun ij _ => hd ij)
    have hder := hs₀.add (hL.const_mul (-(1 / 4 : ℝ)))
    rw [List.map_map, Finset.sum_map_toList]
    have he : ∑ ij ∈ L, (1 / 8 : ℝ) * vF.val (u ++ [ij, ij]) s x =
        0 + -(1 / 4 : ℝ) * ∑ ij ∈ L, -(1 / 2 : ℝ) *
          scaledSphereWord J (u ++ [ij, ij]) (W s) x := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, zero_add]
      simp_rw [hvN (_ ++ [_, _]) (by simp)]
      ring
    simp only [Function.comp_apply]
    rw [he]
    exact hder
  · intro u hp hu s hs
    rw [hvN u hp]
    exact ((hwords u (by omega) s hs x).1).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg _))
  · intro u hu s hs
    change |scaledAngularWord J u S x +
      (if u.isEmpty then ε ^ 2 * Γ else 0) + -(1 / 4 : ℝ) *
        (∑ ij ∈ L, scaledSphereWord J (u ++ [ij, ij]) (G s) x)| ≤ BM * ε ^ 2
    have hconstant : |(if u.isEmpty then ε ^ 2 * Γ else 0 : ℝ)| ≤ |Γ| * ε ^ 2 := by
      cases u with
      | nil =>
        simp only [List.isEmpty_nil, ite_true, abs_mul, abs_of_nonneg (sq_nonneg ε), mul_comm]
        exact le_rfl
      | cons i u => simpa using (mul_nonneg (abs_nonneg Γ) (sq_nonneg ε))
    have hlap : |-(1 / 4 : ℝ) * (∑ ij ∈ L, scaledSphereWord J (u ++ [ij, ij]) (G s) x)| ≤
        (9 / 4) * B * ε ^ 2 := by
      rw [abs_mul, show |-(1 / 4 : ℝ)| = 1 / 4 by norm_num]
      calc
        _ ≤ (1 / 4 : ℝ) * ∑ ij ∈ L, |scaledSphereWord J (u ++ [ij, ij]) (G s) x| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
        _ ≤ (1 / 4 : ℝ) * ∑ _ ∈ L, B * ε ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ij _ =>
            (hwords _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
              s hs x).2) (by norm_num)
        _ = _ := by simp [L, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring
    calc
      _ ≤ (M * ε ^ 2 + |Γ| * ε ^ 2) + (9 / 4) * B * ε ^ 2 :=
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add (hsource u (by omega) x hx) hconstant)) hlap)
      _ ≤ _ := by dsimp only [BM]; nlinarith only [mul_nonneg hB (sq_nonneg ε)]


/-- The local slow-data estimates produce the full finite family of mixed
velocity bounds on a fixed positive-radius disk, hence on each smaller
moving disk. The same solution has the prescribed trace and the positive
first velocity derivative. -/
theorem eventually_exists_roundSlow_all_velocity_words_of_local_data
    {m : ℕ} (hm : 8 ≤ m) {R₀ Γ c₀ M Rcap : ℝ}
    (hR₀ : 1 ≤ R₀) (hΓ : 0 < Γ) (hM : 0 ≤ M) (hcap₀ : 0 < Rcap)
    (hlarge : 8 * (|c₀| + Γ * (1 + Real.log R₀)) + 12 * Γ < R₀)
    (hmass : 4 * (4 * (|c₀| + Γ * (1 + Real.log R₀)) + 6 * Γ) *
      (1 + Real.log R₀) ≤ R₀) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {J b : ℝ}, 4 ≤ J →
      Rcap + 2 ≤ J / 2 → (Real.pi / 2) ^ 3 / 24 * (Rcap + 1) ^ 3 ≤ J ^ 2 / 2 →
      ∀ (p : UnitSphere) {U : Set Space}, IsOpen U →
      (∀ y : UnitSphere, J * sphericalArc y p < Rcap + 2 → (y : Space) ∈ U) →
      ∀ (Ri Gi : Space → ℝ) (Astar : ℝ), ContDiffOn ℝ ∞ Ri U → ContDiffOn ℝ ∞ Gi U →
      let a := ε ^ 2 * R₀
      let Rstar := outgoingSlowTrace ε Γ c₀ R₀
      let S (x : UnitSphere) := -(J ^ 2)⁻¹ * sphericalLaplaceAt Gi (x : Space) / 2 - Astar * ε ^ 2
      let D := {x : UnitSphere | J * sphericalArc x p < Rcap}
      a < b → b ≤ 3 / 2 →
      (∀ (x : UnitSphere) (w : List (Fin 3 × Fin 3)), J * sphericalArc x p < Rcap + 2 →
        w.length ≤ m →
        |scaledAngularWord J w (fun y => Ri y - Rstar) (x : Space)| ≤
          M * ε ^ (2 + 1 / 256 : ℝ) ∧
        |scaledAngularWord J w (fun y =>
          -(J ^ 2)⁻¹ * sphericalLaplaceAt Gi y / 2 - Astar * ε ^ 2) (x : Space)| ≤
          M * ε ^ (2 + 1 / 256 : ℝ)) →
      ∃ (r : ℝ → ℝ) (W G : ℝ → C(UnitSphere, ℝ)),
        ContDiff ℝ ∞ r ∧ r a = Rstar ∧ G a = 0 ∧
        EqOn (fun x => r a + W a x) (fun x : UnitSphere => Ri x) D ∧
        (∀ t ∈ Icc a b, ∀ x ∈ D,
          let V (s : ℝ) := r s + W s x
          let P (s : ℝ) := Gi x - (∫ u in a..s, r u) / 2 + G s x
          let Q := (S x + ε ^ 2 * Γ - ((J ^ 2)⁻¹ / 2) * sphereLaplacian (G t) x) /
            outgoingSlowA ε c₀ t (V t)
          HasDerivWithinAt V Q (Icc a b) t ∧
          HasDerivWithinAt P (-(1 / 2 : ℝ) * V t) (Icc a b) t ∧
          P a = Gi x ∧ Γ / 4 * ε ^ 2 / t ≤ Q ∧ Q ≤ (9 * Γ / 4) * ε ^ 2 / t) ∧
        (∀ w : List (Fin 3 × Fin 3), w.length ≤ m - 3 → ∀ t ∈ Icc a b, ∀ x : UnitSphere,
          ‖scaledSphereWord J w (W t) x‖ ≤ 268 * ε ^ (2 + (1 / 256 : ℝ) / 2) ∧
          ‖scaledSphereWord J w (G t) x‖ ≤ 268 * ε ^ (2 + (1 / 256 : ℝ) / 2)) ∧
        ∀ j (w : List (Fin 3 × Fin 3)), 0 < j + w.length → j + w.length ≤ m - 5 →
          ∀ t ∈ Icc a b, ∀ x ∈ D,
          |iteratedDerivWithin j (fun s =>
            scaledSphereWord J w (fun y => r s + W s y) x) (Icc a b) t| ≤ C * ε ^ 2 / t ^ j := by
  let B := |c₀| + Γ * (1 + Real.log R₀)
  let K := 4 * B + 6 * Γ
  have hB : 0 ≤ B := add_nonneg (abs_nonneg _)
    (mul_nonneg hΓ.le (by linarith only [Real.log_nonneg hR₀]))
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  obtain ⟨N, hN, hcut⟩ := exists_round_slow_data_cutoff Rcap hcap₀.le m
  obtain ⟨C, hC, hsolve⟩ := eventually_exists_roundSlow_classical_on_disks
    hm hR₀ (by norm_num : (0 : ℝ) < 1 / 256) hK (show 0 ≤ 2 * Γ by positivity)
    (mul_nonneg hN hM)
  obtain ⟨D₂, hD₂, hwords₂⟩ := exists_bound_roundSlow_actual_trial_words (m - 5)
    (by norm_num : (0 : ℝ) ≤ 268) (show 0 ≤ 134 * (N * M) by positivity) (Γ := Γ)
  refine ⟨D₂, hD₂, ?_⟩
  let ν : ℝ := (1 / 256 : ℝ) / 2
  have hν : 0 < ν := by norm_num [ν]
  have htend : Tendsto (fun ε : ℝ => ε ^ ν) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ => ε ^ ν) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ ν)) :=
      (Real.continuousAt_rpow_const 0 ν (Or.inr hν.le)).continuousWithinAt (s := Ioi 0)
    rwa [Real.zero_rpow hν.ne'] at h
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ^ ν < min (Γ / (4 * C)) ((3 / 32) / 268) :=
    htend.eventually (gt_mem_nhds (lt_min (div_pos hΓ (by positivity)) (by norm_num)))
  filter_upwards [eventually_mem_nhdsWithin, hsolve, hsmall,
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with ε hε hsolve hsmall hε₁
  intro J b hJ harea hscale p U hU hUcollar Ri Gi Astar hRi hGi a Rstar S D hab hb hdata
  have hεpos : 0 < ε := hε
  have hJpos : 0 < J := by linarith only [hJ]
  have haε : ε ^ 2 ≤ a := le_mul_of_one_le_right (sq_nonneg _) hR₀
  have ha : 0 < a := (sq_pos_of_pos hεpos).trans_le haε
  obtain ⟨f, S₀, _, hf, hS₀, _, _, heq, hnorm⟩ :=
    hcut (by linarith only [hJ]) hεpos hM harea hscale p hU hUcollar Ri Gi Rstar Astar hRi hGi hdata
  obtain ⟨r, hr, hra, href⟩ := exists_contDiff_outgoing_slow_reference hεpos hΓ hR₀ hb hab hlarge
  have href' (t : ℝ) (ht : t ∈ Icc a b) :
      3 / 4 ≤ r t ∧ |deriv r t| ≤ (2 * Γ) * ε ^ 2 / t ∧
        |outgoingSlowA ε c₀ t (r t) - t| ≤ K * ε ^ 2 * (1 + Real.log R₀ + Real.log (t / a)) := by
    obtain ⟨hlo, _, hdlo, hdhi, hlog⟩ := href t ht
    have htpos := ha.trans_le ht.1
    have hratio : 1 ≤ t / a := (le_div_iff₀ ha).2 (by simpa only [one_mul] using ht.1)
    have hL := Real.log_nonneg hratio
    have hL₀ := Real.log_nonneg hR₀
    have hderivpos : 0 ≤ deriv r t := (div_nonneg (by positivity) (by positivity)).trans hdlo
    refine ⟨hlo, by rwa [abs_of_nonneg hderivpos], ?_⟩
    calc
      _ ≤ ε ^ 2 * (4 * B + 6 * Γ * Real.log (t / a)) :=
        (le_add_of_nonneg_left (abs_nonneg (r t - 1))).trans hlog
      _ ≤ ε ^ 2 * (K * (1 + Real.log R₀ + Real.log (t / a))) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        calc
          _ ≤ K + K * Real.log (t / a) :=
            add_le_add (le_add_of_nonneg_right (by positivity))
              (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hL)
          _ = K * (1 + Real.log (t / a)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hL₀]) hK
      _ = _ := by ring
  have hquarter (t : ℝ) (ht : t ∈ Icc a b) :=
    outgoingSlow_reference_quarter_of_log_bound hεpos hR₀ hK hmass ht.1 (href' t ht).2.2
  let ρ := J * Real.sin (Rcap / J)
  have hcap : physicalRoundDisk p J ρ = D := by
    have hle : Rcap / J ≤ 1 / 2 := (div_le_iff₀ hJpos).2 (by linarith only [harea])
    rw [physicalRoundDisk_eq_arcBall hJpos (div_nonneg hcap₀.le hJpos.le)
      (hle.trans_lt (by linarith only [Real.one_le_pi_div_two])) p]
    ext x
    change sphericalArc x p < Rcap / J ↔ J * sphericalArc x p < Rcap
    rw [lt_div_iff₀ hJpos, mul_comm J]
  have hDopen : IsOpen D := isOpen_lt
    (continuous_const.mul (Real.continuous_arccos.comp
      (continuous_subtypeVal.inner continuous_const))) continuous_const
  obtain ⟨z, φ, W, G, _, hz, hconv, hinit, hG, hclass, hwords, _⟩ :=
    hsolve hJ hf hS₀ r hr hab hb href' hquarter
      (fun w hw => (hnorm w hw).1) (fun w hw => (hnorm w hw).2) p (fun _ => ρ)
  have hCpow : C * ε ^ (2 + ν) ≤ Γ / 4 * ε ^ 2 := by
    have hh := (lt_div_iff₀ (show 0 < 4 * C by positivity)).1
      (hsmall.trans_le (min_le_left _ _))
    have hc : C * ε ^ ν ≤ Γ / 4 := (le_div_iff₀ (by norm_num)).2
      (show C * ε ^ ν * 4 ≤ Γ from (by calc
        _ = ε ^ ν * (4 * C) := by ring
        _ ≤ Γ := hh.le))
    rw [Real.rpow_add hεpos, Real.rpow_two]
    calc
      _ = (C * ε ^ ν) * ε ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  have hWsmall (t : ℝ) (ht : t ∈ Icc a b) (x : UnitSphere) :
      |W t x| ≤ (3 / 32) * t := by
    have hE : (268 : ℝ) * ε ^ ν ≤ 3 / 32 := by
      have hh := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 268)).1
        (hsmall.trans_le (min_le_right _ _))
      exact (mul_comm (268 : ℝ) (ε ^ ν)).le.trans hh.le
    calc
      _ ≤ 268 * ε ^ (2 + ν) := by
        simpa only [scaledSphereWord, Real.norm_eq_abs] using
          (hwords [] (Nat.zero_le _) t ht x).1
      _ = (268 * ε ^ ν) * ε ^ 2 := by rw [Real.rpow_add hεpos, Real.rpow_two]; ring
      _ ≤ (3 / 32) * ε ^ 2 := mul_le_mul_of_nonneg_right hE (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (haε.trans ht.1) (by norm_num)
  have hpos (t : ℝ) (ht : t ∈ Icc a b) (x : UnitSphere) :
      1 / 2 ≤ r t + W t x ∧ t / 2 ≤ outgoingSlowA ε c₀ t (r t + W t x) := by
    have hr0 := (href t ht).1
    have hW := hWsmall t ht x
    have hV0 : 1 / 2 ≤ r t + W t x := by
      linarith only [(abs_le.mp hW).1, hr0, ht.2.trans hb]
    refine ⟨hV0, ?_⟩
    have hprod : (3 / 8 : ℝ) ≤ (r t + W t x) * r t := by
      calc
        _ = (1 / 2 : ℝ) * (3 / 4) := by norm_num
        _ ≤ _ := mul_le_mul hV0 hr0 (by norm_num) (by linarith only [hV0])
    have hprodpos := (by norm_num : (0 : ℝ) < 3 / 8).trans_le hprod
    have he : outgoingSlowA ε c₀ t (r t + W t x) - outgoingSlowA ε c₀ t (r t) =
        -(W t x) / ((r t + W t x) * r t) := by
      unfold outgoingSlowA
      field_simp [show r t ≠ 0 by linarith only [hr0], show r t + W t x ≠ 0 by linarith only [hV0]]
      ring
    have hA : |outgoingSlowA ε c₀ t (r t + W t x) - outgoingSlowA ε c₀ t (r t)| ≤ t / 4 := by
      rw [he, abs_div, abs_neg, abs_of_pos hprodpos]
      calc
        _ ≤ ((3 / 32) * t) / (3 / 8) :=
          div_le_div₀ (mul_nonneg (by norm_num) (ha.trans_le ht.1).le) hW (by norm_num) hprod
        _ = _ := by ring
    linarith only [(abs_le.mp hA).1, (abs_le.mp (hquarter t ht)).1]
  have hpde (t : ℝ) (ht : t ∈ Icc a b) (x : UnitSphere) (hx : x ∈ D) :
      let V (s : ℝ) := r s + W s x
      let Q := (S₀ x + ε ^ 2 * Γ - ((J ^ 2)⁻¹ / 2) * sphereLaplacian (G t) x) /
        outgoingSlowA ε c₀ t (V t)
      HasDerivWithinAt V Q (Icc a b) t ∧ Γ / 4 * ε ^ 2 / t ≤ Q ∧ Q ≤ (9 * Γ / 4) * ε ^ 2 / t := by
    have hx' : x ∈ physicalRoundDisk p J ρ := by rwa [hcap]
    obtain ⟨hvel, hlo, _, _, hder, hqbd⟩ := hclass t ht x hx'
    have hr0 := (href t ht).1
    have hAt : 0 < outgoingSlowA ε c₀ t (r t) := by
      linarith only [(abs_le.mp (hquarter t ht)).1, ha.trans_le ht.1]
    have he := roundSlow_velocity_rate_add (ne_of_gt (by linarith only [hr0]))
      (ne_of_gt (by linarith only [hvel])) hAt.ne'
      (ne_of_gt ((half_pos (ha.trans_le ht.1)).trans_le hlo)) (href t ht).2.1
      (F := S₀ x - ((J ^ 2)⁻¹ / 2) * sphereLaplacian (G t) x)
    have htot := (hr.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt.add hder
    have hset : {s ∈ Icc a b | x ∈ physicalRoundDisk p J ((fun _ : ℝ => ρ) s)} = Icc a b := by
      ext s
      exact ⟨And.left, fun hs => ⟨hs, hx'⟩⟩
    rw [hset, he] at htot
    dsimp only
    have harg : S₀ x + ε ^ 2 * Γ - (J ^ 2)⁻¹ / 2 * sphereLaplacian (G t) x =
        S₀ x - (J ^ 2)⁻¹ / 2 * sphereLaplacian (G t) x + ε ^ 2 * Γ := by ring
    rw [harg, ← he]
    refine ⟨htot.congr_deriv he.symm, ?_, ?_⟩
    · have hl := (abs_le.mp (hqbd.trans
        (div_le_div_of_nonneg_right hCpow (ha.trans_le ht.1).le))).1
      have hrl := (href t ht).2.2.1
      calc
        _ = ε ^ 2 * Γ / (2 * t) + -(Γ / 4 * ε ^ 2 / t) := by ring
        _ ≤ _ := add_le_add hrl hl
    · have hu := (abs_le.mp (hqbd.trans
        (div_le_div_of_nonneg_right hCpow (ha.trans_le ht.1).le))).2
      have hru := (href t ht).2.2.2.1
      calc
        _ ≤ 2 * Γ * ε ^ 2 / t + Γ / 4 * ε ^ 2 / t := add_le_add hru hu
        _ = _ := by ring
  have hpow (d : ℝ) (hd : 0 ≤ d) : ε ^ (2 + d) ≤ ε ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hεpos (le_of_lt hε₁) (by linarith only [hd])
  have hWnorm := hwords₂ hab hJpos hεpos haε hb r hr hS₀ hDopen
    (z := z) (φ := φ) (W := W) (G := G)
    (fun n => (hz n).2.2.2.1) (fun w hw => hconv w (by omega))
    (fun w hw t ht x => by
      have h := hwords w (by omega) t ht x
      rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
      exact ⟨h.1.trans (mul_le_mul_of_nonneg_left (hpow ν hν.le) (by norm_num)),
        h.2.trans (mul_le_mul_of_nonneg_left (hpow ν hν.le) (by norm_num))⟩)
    (fun w hw x _ => by
      rw [← Real.norm_eq_abs]
      refine (norm_scaledAngularWord_le_roundPhysicalL2 hJ w hS₀
        (B := N * M * ε ^ (2 + 1 / 256 : ℝ)) ?_ x).trans ?_
      · intro u hu
        rw [roundPhysicalWordL2_eq_localSquareNorm]
        exact (hnorm u (by omega)).2
      · calc
          _ = (134 * (N * M)) * ε ^ (2 + 1 / 256 : ℝ) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hpow (1 / 256) (by norm_num)) (by positivity))
    hpos (fun t ht x hx => (hpde t ht x hx).1)
  refine ⟨r, W, G, hr, hra, hG, ?_, ?_, hwords, hWnorm⟩
  · intro x hx
    change r a + W a x = Ri x
    rw [hra, hinit (by rwa [hcap])]
    change Rstar + f x = Ri x
    rw [(heq x (show J * sphericalArc x p < Rcap from hx).le).1]
    ring
  · intro t ht x hx
    have hS := (heq x (show J * sphericalArc x p < Rcap from hx).le).2
    have hh := hpde t ht x hx
    rw [hS] at hh
    have hG' := hasDerivWithinAt_roundSlow_potential_word_of_trials
      (fun n => (hz n).2.2.2.1) [] (hconv [] (Nat.zero_le _)).1 (hconv [] (Nat.zero_le _)).2 ht x
    have hP := integral_hasDerivAt_right (hr.continuous.intervalIntegrable a t)
      hr.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
      (hr.continuous.continuousAt : ContinuousAt r t)
    have hP' := ((hP.div_const 2).const_sub (Gi x)).hasDerivWithinAt.add hG'
    refine ⟨hh.1, ?_, ?_, hh.2.1, hh.2.2⟩
    · convert hP' using 1
      · ext s
        rfl
      · change -(1 / 2 : ℝ) * (r t + W t x) = -(r t / 2) + -(1 / 2 : ℝ) * W t x
        ring
    · change Gi x - (∫ u in a..a, r u) / 2 + G a x = Gi x
      rw [integral_same, zero_div, sub_zero, hG, zero_apply, add_zero]


end NLW
