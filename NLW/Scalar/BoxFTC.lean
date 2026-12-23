module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-! # The fundamental theorem of calculus on lower orthants

Integrating one coordinate at a time recovers a smooth compactly supported function from
its mixed coordinate derivative. Taking absolute values gives a uniform bound with constant one.
-/

public section

open Function MeasureTheory Set
open scoped ContDiff

namespace NLW

/-- The directional derivative in the coordinate vector with index `i`. -/
@[expose] noncomputable def coordinateDerivative {n : ℕ} (i : Fin n)
    (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ u x (Pi.single i 1)

/-- Apply the coordinate derivatives in increasing order of their indices. -/
@[expose] noncomputable def boxDerivative {n : ℕ} (u : (Fin n → ℝ) → ℝ) :
    (Fin n → ℝ) → ℝ :=
  (List.finRange n).foldl (fun v i ↦ coordinateDerivative i v) u

private theorem coordinateDerivative_smooth {n : ℕ} {u : (Fin n → ℝ) → ℝ}
    (hu : ContDiff ℝ ∞ u) (i : Fin n) : ContDiff ℝ ∞ (coordinateDerivative i u) := by
  exact (hu.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)

private theorem coordinateDerivative_compact {n : ℕ} {u : (Fin n → ℝ) → ℝ}
    (hu : HasCompactSupport u) (i : Fin n) : HasCompactSupport (coordinateDerivative i u) :=
  hu.fderiv_apply ℝ (Pi.single i 1)

private theorem foldl_coordinateDerivative_smooth {n : ℕ} (is : List (Fin n))
    {u : (Fin n → ℝ) → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (is.foldl (fun v i ↦ coordinateDerivative i v) u) := by
  induction is generalizing u with
  | nil => exact hu
  | cons i is ih => exact ih (coordinateDerivative_smooth hu i)

private theorem foldl_coordinateDerivative_compact {n : ℕ} (is : List (Fin n))
    {u : (Fin n → ℝ) → ℝ} (hu : HasCompactSupport u) :
    HasCompactSupport (is.foldl (fun v i ↦ coordinateDerivative i v) u) := by
  induction is generalizing u with
  | nil => exact hu
  | cons i is ih => exact ih (coordinateDerivative_compact hu i)

private def tailInclusion (n : ℕ) : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  ContinuousLinearMap.pi (Fin.cons 0 (fun i ↦ ContinuousLinearMap.proj i))

private theorem tailInclusion_apply {n : ℕ} (y : Fin n → ℝ) :
    tailInclusion n y = Fin.cons 0 y := by
  funext j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simp [tailInclusion]
  · simp [tailInclusion]

private theorem cons_eq_add_tailInclusion {n : ℕ} (t : ℝ) (y : Fin n → ℝ) :
    Fin.cons t y = Fin.cons t 0 + tailInclusion n y := by
  rw [tailInclusion_apply]
  funext j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simp
  · simp

private theorem tailInclusion_single {n : ℕ} (i : Fin n) :
    tailInclusion n (Pi.single i (1 : ℝ)) = Pi.single i.succ 1 := by
  rw [tailInclusion_apply]
  funext j
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · simp
  · by_cases h : k = i
    · subst k
      simp
    · simp [Pi.single_eq_of_ne, h]

private theorem cons_tail_hasFDerivAt {n : ℕ} (t : ℝ) (y : Fin n → ℝ) :
    HasFDerivAt (fun z : Fin n → ℝ ↦ (Fin.cons t z : Fin (n + 1) → ℝ))
      (tailInclusion n) y := by
  rw [show (fun z : Fin n → ℝ ↦ Fin.cons t z) =
    (fun z ↦ Fin.cons t 0 + tailInclusion n z) from funext (cons_eq_add_tailInclusion t)]
  exact (tailInclusion n).hasFDerivAt.const_add (Fin.cons t 0)

private theorem cons_tail_smooth {n : ℕ} (t : ℝ) :
    ContDiff ℝ ∞ (fun z : Fin n → ℝ ↦ (Fin.cons t z : Fin (n + 1) → ℝ)) := by
  rw [show (fun z : Fin n → ℝ ↦ Fin.cons t z) =
    (fun z ↦ Fin.cons t 0 + tailInclusion n z) from funext (cons_eq_add_tailInclusion t)]
  exact contDiff_const.add (tailInclusion n).contDiff

private theorem coordinateDerivative_cons_tail {n : ℕ} (t : ℝ) (i : Fin n)
    {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ContDiff ℝ ∞ u) :
    coordinateDerivative i (fun y ↦ u (Fin.cons t y)) =
      fun y ↦ coordinateDerivative i.succ u (Fin.cons t y) := by
  funext y
  have h := (hu.differentiable (by simp) (Fin.cons t y)).hasFDerivAt.comp y
    (cons_tail_hasFDerivAt t y)
  change fderiv ℝ (u ∘ (fun z : Fin n → ℝ ↦ Fin.cons t z)) y (Pi.single i 1) =
    fderiv ℝ u (Fin.cons t y) (Pi.single i.succ 1)
  rw [h.fderiv, ContinuousLinearMap.comp_apply, tailInclusion_single]

private theorem foldl_coordinateDerivative_cons_tail {n : ℕ} (is : List (Fin n)) (t : ℝ)
    {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ContDiff ℝ ∞ u) :
    is.foldl (fun v i ↦ coordinateDerivative i v) (fun y ↦ u (Fin.cons t y)) =
      fun y ↦ (is.map Fin.succ).foldl (fun v i ↦ coordinateDerivative i v) u (Fin.cons t y) := by
  induction is generalizing u with
  | nil => rfl
  | cons i is ih =>
    simp only [List.foldl_cons, List.map_cons, coordinateDerivative_cons_tail t i hu]
    exact ih (coordinateDerivative_smooth hu i.succ)

private theorem compactSupport_comp_of_leftInverse
    {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] [T2Space E]
    {u : F → ℝ} {s : E → F} {p : F → E} (hu : HasCompactSupport u)
    (hp : Continuous p) (hps : LeftInverse p s) : HasCompactSupport (u ∘ s) := by
  have hc := hu.image hp
  refine hc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ hc.isClosed)
  intro x hx
  exact ⟨s x, subset_closure hx, hps x⟩

private theorem cons_head_eq {n : ℕ} (t : ℝ) (y : Fin n → ℝ) :
    Fin.cons t y = Fin.cons 0 y + t • Pi.single 0 (1 : ℝ) := by
  funext j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simp
  · simp [Pi.single_eq_of_ne]

private theorem integral_coordinateDerivative_cons_head {n : ℕ}
    {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (b : ℝ) (y : Fin n → ℝ) :
    (∫ t in Iic b, coordinateDerivative 0 u (Fin.cons t y)) = u (Fin.cons b y) := by
  let v : ℝ → ℝ := fun t ↦ u (Fin.cons t y)
  have hv : ContDiff ℝ 1 v := by
    apply (hu.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp
    rw [show (fun t : ℝ ↦ Fin.cons t y) =
      (fun t ↦ Fin.cons 0 y + t • Pi.single 0 (1 : ℝ)) from funext fun t ↦ cons_head_eq t y]
    exact contDiff_const.add (contDiff_id.smul contDiff_const :
        ContDiff ℝ 1 (fun t : ℝ ↦ t • Pi.single (0 : Fin (n + 1)) (1 : ℝ)))
  have hvc : HasCompactSupport v :=
    compactSupport_comp_of_leftInverse
      (s := fun t : ℝ ↦ (Fin.cons t y : Fin (n + 1) → ℝ))
      (p := fun z : Fin (n + 1) → ℝ ↦ z 0)
      hc (continuous_apply 0) (fun t ↦ Fin.cons_zero (α := fun _ : Fin (n + 1) ↦ ℝ) t y)
  have hd (t : ℝ) : deriv v t = coordinateDerivative 0 u (Fin.cons t y) := by
    have hs : HasDerivAt (fun s : ℝ ↦ (Fin.cons s y : Fin (n + 1) → ℝ)) (Pi.single 0 1) t := by
      rw [show (fun s : ℝ ↦ Fin.cons s y) =
        (fun s ↦ Fin.cons 0 y + s • Pi.single 0 (1 : ℝ)) from funext fun s ↦ cons_head_eq s y]
      simpa only [one_smul, id_eq] using
        ((hasDerivAt_id t).smul_const (Pi.single (0 : Fin (n + 1)) (1 : ℝ))).const_add
          (Fin.cons (α := fun _ : Fin (n + 1) ↦ ℝ) 0 y)
    exact ((hu.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hs).deriv
  simpa only [hd] using hvc.integral_Iic_deriv_eq hv b

private theorem integral_Iic_fin_succ {n : ℕ} {g : (Fin (n + 1) → ℝ) → ℝ}
    (hg : Integrable g) (x : Fin (n + 1) → ℝ) :
    (∫ z in Iic x, g z) =
      ∫ t in Iic (x 0), ∫ y in Iic (fun i : Fin n ↦ x i.succ), g (Fin.cons t y) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
  have he : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm _
  have he_apply (z : ℝ × (Fin n → ℝ)) : e z = Fin.cons z.1 z.2 := by
    simp [e]
  have hs : e ⁻¹' Iic x = Iic (x 0) ×ˢ Iic (fun i : Fin n ↦ x i.succ) := by
    ext z
    simp only [mem_preimage, he_apply, mem_Iic, mem_prod]
    exact Fin.cons_le
  have hi : Integrable (fun z ↦ g (e z))
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) := by
    rw [← Measure.volume_eq_prod]
    exact (he.integrable_comp_emb e.measurableEmbedding).2 hg
  calc
    (∫ z in Iic x, g z) = ∫ z in e ⁻¹' Iic x, g (e z) :=
      (he.setIntegral_preimage_emb e.measurableEmbedding g _).symm
    _ = ∫ t in Iic (x 0), ∫ y in Iic (fun i : Fin n ↦ x i.succ), g (Fin.cons t y) := by
      rw [hs, Measure.volume_eq_prod, setIntegral_prod _ hi.integrableOn]
      simp only [he_apply]

/-- The mixed derivative of a smooth compactly supported function is integrable
against product Lebesgue measure. -/
theorem integrable_boxDerivative {n : ℕ} {u : (Fin n → ℝ) → ℝ}
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) : Integrable (boxDerivative u) :=
  (foldl_coordinateDerivative_smooth _ hu).continuous.integrable_of_hasCompactSupport
    (foldl_coordinateDerivative_compact _ hc)

private theorem boxDerivative_cons {n : ℕ} {u : (Fin (n + 1) → ℝ) → ℝ}
    (hu : ContDiff ℝ ∞ u) (t : ℝ) (y : Fin n → ℝ) :
    boxDerivative u (Fin.cons t y) =
      boxDerivative (fun z : Fin n → ℝ ↦ coordinateDerivative 0 u (Fin.cons t z)) y := by
  have h := foldl_coordinateDerivative_cons_tail (List.finRange n) t
    (coordinateDerivative_smooth hu 0)
  unfold boxDerivative
  rw [List.finRange_succ, List.foldl_cons]
  exact congrFun h.symm y

private theorem integral_Iic_boxDerivative_succ {n : ℕ}
    (ih : ∀ {v : (Fin n → ℝ) → ℝ}, ContDiff ℝ ∞ v → HasCompactSupport v →
      ∀ y, v y = ∫ z in Iic y, boxDerivative v z)
    {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (x : Fin (n + 1) → ℝ) : (∫ z in Iic x, boxDerivative u z) = u x := by
  let y : Fin n → ℝ := fun i ↦ x i.succ
  have hslice (t : ℝ) :
      (∫ z in Iic y, boxDerivative u (Fin.cons t z)) = coordinateDerivative 0 u (Fin.cons t y) := by
    let v : (Fin n → ℝ) → ℝ := fun z ↦ coordinateDerivative 0 u (Fin.cons t z)
    have hv : ContDiff ℝ ∞ v :=
      (coordinateDerivative_smooth hu 0).comp (cons_tail_smooth (n := n) t)
    have hvc : HasCompactSupport v :=
      compactSupport_comp_of_leftInverse
        (s := fun z : Fin n → ℝ ↦ (Fin.cons t z : Fin (n + 1) → ℝ))
        (p := fun z : Fin (n + 1) → ℝ ↦ fun i : Fin n ↦ z i.succ)
        (coordinateDerivative_compact hc 0) (continuous_pi fun _ ↦ continuous_apply _)
        (fun z ↦ funext fun i ↦ Fin.cons_succ (α := fun _ : Fin (n + 1) ↦ ℝ) t z i)
    calc
      (∫ z in Iic y, boxDerivative u (Fin.cons t z)) = ∫ z in Iic y, boxDerivative v z :=
        integral_congr_ae (Filter.Eventually.of_forall fun z ↦ boxDerivative_cons hu t z)
      _ = v y := (ih hv hvc y).symm
  calc
    (∫ z in Iic x, boxDerivative u z) = ∫ t in Iic (x 0), ∫ z in Iic y, boxDerivative u (Fin.cons t z) :=
      integral_Iic_fin_succ (integrable_boxDerivative hu hc) x
    _ = ∫ t in Iic (x 0), coordinateDerivative 0 u (Fin.cons t y) :=
      integral_congr_ae (Filter.Eventually.of_forall hslice)
    _ = u (Fin.cons (x 0) y) := integral_coordinateDerivative_cons_head hu hc (x 0) y
    _ = u x := congrArg u (Fin.cons_self_tail x)

/-- A smooth compactly supported function equals the integral of its mixed derivative
over the coordinatewise lower orthant at the evaluation point. -/
theorem eq_integral_Iic_boxDerivative {n : ℕ} {u : (Fin n → ℝ) → ℝ}
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (x : Fin n → ℝ) :
    u x = ∫ z in Iic x, boxDerivative u z := by
  induction n with
  | zero =>
    have hs : Iic x = (univ : Set (Fin 0 → ℝ)) :=
      eq_univ_of_forall fun z ↦ show z ≤ x from fun i ↦ Fin.elim0 i
    rw [hs, Measure.restrict_univ, Measure.volume_pi_eq_dirac x, integral_dirac]
    rfl
  | succ n ih =>
    exact (integral_Iic_boxDerivative_succ ih hu hc x).symm

/-- At every point, the absolute value is bounded by the full `L¹` norm of the
mixed coordinate derivative. -/
theorem abs_le_integral_abs_boxDerivative {n : ℕ} {u : (Fin n → ℝ) → ℝ}
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (x : Fin n → ℝ) :
    |u x| ≤ ∫ z, |boxDerivative u z| := by
  rw [eq_integral_Iic_boxDerivative hu hc x]
  simp only [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans <|
    setIntegral_le_integral (integrable_boxDerivative hu hc).norm
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)

/-- The supremum of the absolute value is bounded by the `L¹` norm of the mixed
coordinate derivative, with constant one in every finite dimension. -/
theorem iSup_abs_le_integral_abs_boxDerivative {n : ℕ} {u : (Fin n → ℝ) → ℝ}
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    (⨆ x, |u x|) ≤ ∫ z, |boxDerivative u z| :=
  ciSup_le (abs_le_integral_abs_boxDerivative hu hc)

/-- The uniform bound expressed with Mathlib's `L¹` seminorm. -/
theorem iSup_abs_le_eLpNorm_boxDerivative {n : ℕ} {u : (Fin n → ℝ) → ℝ}
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    (⨆ x, |u x|) ≤ (eLpNorm (boxDerivative u) 1 volume).toReal := by
  have hm := (integrable_boxDerivative hu hc).aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm hm, ← integral_norm_eq_lintegral_eNorm hm]
  simpa only [Real.norm_eq_abs] using iSup_abs_le_integral_abs_boxDerivative hu hc

end NLW
