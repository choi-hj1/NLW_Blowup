module

public import NLW.Scalar.LevelGapTruncation

import all NLW.Scalar.LevelPhysicalTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Full off-diagonal error in the physical level commutator -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "KS" => ST × Space
local notation "XY" => Space × Space
local notation "norm₂" => fun (f : Space → ℂ) ↦ lpNorm f 2 volume

private abbrev D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) (f : E → ℝ) : E → ℝ := fun z ↦ fderiv ℝ f z v

private theorem smooth_D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (v : E) : ContDiff ℝ ∞ (D v f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem D_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (v : E) (z : E) :
    D v (f * g) z = f z * D v g z + D v f z * g z := by
  have h := ((hf.differentiable (by simp) z).hasFDerivAt.mul
    (hg.differentiable (by simp) z).hasFDerivAt).fderiv
  have he := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) h
  simp only [add_apply, smul_apply, smul_eq_mul] at he
  exact he.trans (by ring)

private theorem smooth_sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Finset ι} {f : ι → E → ℝ} (h : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (∑ i ∈ s, f i) := by
  simpa only [← Finset.sum_apply] using ContDiff.sum h

private theorem smooth_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (h : ContDiff ℝ ∞ f) (c : ℝ) : ContDiff ℝ ∞ (c • f) :=
  h.const_smul c

/-- Bounds for the value and all ordered directional derivatives through the
given order, with directions taken from a prescribed set. -/
@[expose] def LevelGapDirectionalBounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (dirs : Set E) : ℕ → (E → ℝ) → (E → ℝ) → Prop
  | 0, f, A => ∀ z, ‖f z‖ ≤ A z
  | j + 1, f, A => (∀ z, ‖f z‖ ≤ A z) ∧
    ∀ v ∈ dirs, LevelGapDirectionalBounds dirs j (fun z ↦ fderiv ℝ f z v) A

namespace LevelGapDirectionalBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {dirs : Set E} {f g : E → ℝ} {A B : E → ℝ} {j : ℕ}

private theorem value (h : LevelGapDirectionalBounds dirs j f A) (z : E) :
    ‖f z‖ ≤ A z := by
  cases j with
  | zero => exact h z
  | succ j => exact h.1 z

private theorem deriv (h : LevelGapDirectionalBounds dirs (j + 1) f A) {v : E}
    (hv : v ∈ dirs) : LevelGapDirectionalBounds dirs j (D v f) A := h.2 v hv

private theorem lower (h : LevelGapDirectionalBounds dirs (j + 1) f A) :
    LevelGapDirectionalBounds dirs j f A := by
  induction j generalizing f with
  | zero => exact h.1
  | succ j ih => exact ⟨h.1, fun v hv ↦ ih (h.deriv hv)⟩

private theorem majorize (h : LevelGapDirectionalBounds dirs j f A) (hab : ∀ z, A z ≤ B z) :
    LevelGapDirectionalBounds dirs j f B := by
  induction j generalizing f with
  | zero => exact fun z ↦ (h z).trans (hab z)
  | succ j ih => exact ⟨fun z ↦ (h.1 z).trans (hab z), fun v hv ↦ ih (h.deriv hv)⟩

private theorem add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : LevelGapDirectionalBounds dirs j f A) (h' : LevelGapDirectionalBounds dirs j g B) :
    LevelGapDirectionalBounds dirs j (f + g) (fun z ↦ A z + B z) := by
  have hval z := (norm_add_le (f z) (g z)).trans (add_le_add (h.value z) (h'.value z))
  induction j generalizing f g with
  | zero => exact hval
  | succ j ih =>
    refine ⟨hval, fun v hv ↦ ?_⟩
    have he : D v (f + g) = D v f + D v g := by
      funext z
      exact congrArg (fun L : E →L[ℝ] ℝ ↦ L v)
        (((hf.differentiable (by simp) z).hasFDerivAt.add
          (hg.differentiable (by simp) z).hasFDerivAt).fderiv)
    rw [show (fun z ↦ fderiv ℝ (f + g) z v) = D v f + D v g from he]
    exact ih (smooth_D hf v) (smooth_D hg v) (h.deriv hv) (h'.deriv hv) fun z ↦
      (norm_add_le _ _).trans (add_le_add ((h.deriv hv).value z) ((h'.deriv hv).value z))

private theorem smul (hf : ContDiff ℝ ∞ f) (h : LevelGapDirectionalBounds dirs j f A)
    (c : ℝ) : LevelGapDirectionalBounds dirs j (c • f) (fun z ↦ ‖c‖ * A z) := by
  have hval (z : E) : ‖(c • f) z‖ ≤ ‖c‖ * A z :=
    (norm_smul c (f z)).trans_le (mul_le_mul_of_nonneg_left (h.value z) (norm_nonneg _))
  induction j generalizing f with
  | zero => exact hval
  | succ j ih =>
    refine ⟨hval, fun v hv ↦ ?_⟩
    have he : D v (c • f) = c • D v f := by
      funext z
      exact congrArg (fun L : E →L[ℝ] ℝ ↦ L v)
        (((hf.differentiable (by simp) z).hasFDerivAt.const_smul c).fderiv)
    rw [show (fun z ↦ fderiv ℝ (c • f) z v) = c • D v f from he]
    exact ih (smooth_D hf v) (h.deriv hv) fun z ↦
      (norm_smul c (D v f z)).trans_le
        (mul_le_mul_of_nonneg_left ((h.deriv hv).value z) (norm_nonneg _))

private theorem sub (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : LevelGapDirectionalBounds dirs j f A) (h' : LevelGapDirectionalBounds dirs j g B) :
    LevelGapDirectionalBounds dirs j (f - g) (fun z ↦ A z + B z) := by
  have he : f - g = f + (-1 : ℝ) • g := by ext z; simp [sub_eq_add_neg]
  rw [he]
  simpa only [norm_neg, norm_one, one_mul] using h.add hf (smooth_smul hg (-1)) (h'.smul hg (-1))

private theorem mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : LevelGapDirectionalBounds dirs j f A) (h' : LevelGapDirectionalBounds dirs j g B) :
    LevelGapDirectionalBounds dirs j (f * g) (fun z ↦ 2 ^ j * (A z * B z)) := by
  induction j generalizing f g with
  | zero =>
    intro z
    simp only [pow_zero, one_mul, Pi.mul_apply, norm_mul]
    exact mul_le_mul (h.value z) (h'.value z) (norm_nonneg _) ((norm_nonneg _).trans (h.value z))
  | succ j ih =>
    refine ⟨fun z ↦ ?_, fun v hv ↦ ?_⟩
    · have hA := (norm_nonneg _).trans (h.value z)
      have hB := (norm_nonneg _).trans (h'.value z)
      rw [Pi.mul_apply, norm_mul]
      exact (mul_le_mul (h.value z) (h'.value z) (norm_nonneg _) hA).trans
        (le_mul_of_one_le_left (mul_nonneg hA hB) (one_le_pow₀ one_le_two))
    · have he : D v (f * g) = f * D v g + D v f * g := funext (D_mul hf hg v)
      rw [show (fun z ↦ fderiv ℝ (f * g) z v) = f * D v g + D v f * g from he]
      exact ((ih hf (smooth_D hg v) h.lower (h'.deriv hv)).add
        (hf.mul (smooth_D hg v)) ((smooth_D hf v).mul hg)
        (ih (smooth_D hf v) hg (h.deriv hv) h'.lower)).majorize fun z ↦ by
          rw [pow_succ]
          ring_nf
          exact le_rfl

private theorem const {c : ℝ} (h : ∀ z, ‖c‖ ≤ A z) :
    LevelGapDirectionalBounds dirs j (fun _ ↦ c) A := by
  induction j generalizing c with
  | zero => exact h
  | succ j ih =>
    refine ⟨h, fun v _ ↦ ?_⟩
    rw [show (fun z : E ↦ fderiv ℝ (fun _ : E ↦ c) z v) = (fun _ ↦ 0) by
      funext z
      rw [fderiv_const_apply]
      rfl]
    exact ih (c := 0) (fun z ↦ by rw [norm_zero]; exact (norm_nonneg c).trans (h z))

private theorem sum {ι : Type*} {s : Finset ι} {F : ι → E → ℝ} {b : ι → E → ℝ}
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (F i))
    (h : ∀ i ∈ s, LevelGapDirectionalBounds dirs j (F i) (b i)) :
    LevelGapDirectionalBounds dirs j (∑ i ∈ s, F i) (fun z ↦ ∑ i ∈ s, b i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change LevelGapDirectionalBounds dirs j (fun _ ↦ 0) (fun _ ↦ 0)
    exact const (fun _ ↦ norm_zero.le)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have his : ∀ x ∈ s, x ∈ insert i s := fun x hx ↦ Finset.mem_insert_of_mem hx
    exact (h i (Finset.mem_insert_self _ _)).add (hf i (Finset.mem_insert_self _ _))
      (smooth_sum fun k hk ↦ hf k (his k hk))
      (ih (fun k hk ↦ hf k (his k hk)) fun k hk ↦ h k (his k hk))

end LevelGapDirectionalBounds


private theorem D_affine {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → ℝ} (hf : ContDiff ℝ ∞ f)
    (L : E →L[ℝ] F) (c : F) (v : E) :
    D v (fun z ↦ f (L z + c)) = fun z ↦ D (L v) f (L z + c) := by
  funext z
  exact congrArg (fun T : E →L[ℝ] ℝ ↦ T v)
    (((hf.differentiable (by simp) (L z + c)).hasFDerivAt.comp z
      (L.hasFDerivAt.add_const c)).fderiv)

private theorem LevelGapDirectionalBounds.affine {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ds : Set E} {dt : Set F} {f : F → ℝ} {A : F → ℝ} {j : ℕ}
    (hf : ContDiff ℝ ∞ f) (h : LevelGapDirectionalBounds dt j f A)
    (L : E →L[ℝ] F) (c : F) (hL : MapsTo L ds dt) :
    LevelGapDirectionalBounds ds j (fun z ↦ f (L z + c)) (fun z ↦ A (L z + c)) := by
  induction j generalizing f with
  | zero => exact fun z ↦ h (L z + c)
  | succ j ih =>
    refine ⟨fun z ↦ h.value (L z + c), fun v hv ↦ ?_⟩
    rw [show (fun z ↦ fderiv ℝ (fun z ↦ f (L z + c)) z v) =
      (fun z ↦ D (L v) f (L z + c)) from D_affine hf L c v]
    exact ih (smooth_D hf _) (h.deriv (hL hv))

private abbrev v (i : Fin 3) : Space := levelGapSpatialDirection i
private abbrev t : ST := (1, 0)
private abbrev s (i : Fin 3) : ST := (0, v i)

/-- Time and Cartesian directions of the physical operator, with zero included
for directions that disappear upon pulling back a coefficient to a kernel slice. -/
@[expose] def levelGapPhysicalDirections : Set ST := insert 0 ({(1, 0)} ∪ Set.range (fun i ↦ (0, levelGapSpatialDirection i)))

private theorem time_mem : t ∈ levelGapPhysicalDirections := Or.inr (Or.inl rfl)
private theorem space_mem (i : Fin 3) : s i ∈ levelGapPhysicalDirections := Or.inr (Or.inr ⟨i, rfl⟩)

private abbrev gapC (B : Fin 3 → ST → ℝ) (b : ℝ) : ST → ℝ :=
  fun z ↦ (∑ i, D (s i) (B i) z) / 2 + b

private abbrev gapBeta (B : Fin 3 → ST → ℝ) (i : Fin 3) : ST → ℝ := (2 : ℝ) • B i
private abbrev gapGamma (B : Fin 3 → ST → ℝ) (b : ℝ) : ST → ℝ := (2 : ℝ) • gapC B b
private abbrev gapMetric (B : Fin 3 → ST → ℝ) (g : Fin 3 → Fin 3 → ST → ℝ)
    (i j : Fin 3) : ST → ℝ := B i * B j - g i j

private abbrev gapLinear (B : Fin 3 → ST → ℝ) (g : Fin 3 → Fin 3 → ST → ℝ)
    (b : ℝ) (i : Fin 3) : ST → ℝ :=
  D t (B i) + (∑ j, B j * D (s j) (B i)) + gapGamma B b * B i -
    ∑ j, D (s j) (g j i)

private abbrev gapPotential (B : Fin 3 → ST → ℝ) (V : ST → ℝ) (b : ℝ) : ST → ℝ :=
  D t (gapC B b) + (∑ i, B i * D (s i) (gapC B b)) + gapC B b * gapC B b + V

section Coefficients

variable {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ} {b : ℝ}
variable (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))

include hB in
private theorem smooth_gapC : ContDiff ℝ ∞ (gapC B b) :=
  ((ContDiff.sum fun i _ ↦ smooth_D (hB i) _).div_const 2).add contDiff_const

include hB in
private theorem smooth_gapBeta (i : Fin 3) : ContDiff ℝ ∞ (gapBeta B i) := smooth_smul (hB i) 2
include hB in
private theorem smooth_gapGamma : ContDiff ℝ ∞ (gapGamma B b) := smooth_smul (smooth_gapC hB) 2
include hB hg in
private theorem smooth_gapMetric (i j : Fin 3) : ContDiff ℝ ∞ (gapMetric B g i j) :=
  ((hB i).mul (hB j)).sub (hg i j)
include hB hg in
private theorem smooth_gapLinear (i : Fin 3) : ContDiff ℝ ∞ (gapLinear B g b i) :=
  (((smooth_D (hB i) _).add (smooth_sum fun j _ ↦
    (hB j).mul (smooth_D (hB i) _))).add ((smooth_gapGamma hB).mul (hB i))).sub
      (smooth_sum fun j _ ↦ smooth_D (hg j i) _)
include hB in
private theorem smooth_gapPotential (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (gapPotential B V b) :=
  (((smooth_D (smooth_gapC hB) _).add (smooth_sum fun i _ ↦
    (hB i).mul (smooth_D (smooth_gapC hB) _))).add ((smooth_gapC hB).mul (smooth_gapC hB))).add hV

local notation "Jet" => LevelGapDirectionalBounds levelGapPhysicalDirections

include hB hg in
private theorem gap_coefficient_bounds (hV : ContDiff ℝ ∞ V) {M : ℝ → ℝ} (hM : ∀ a, 1 ≤ M a)
    (hBs : ∀ i, Jet 2 (B i) (fun z ↦ M z.1))
    (hgs : ∀ i j, Jet 2 (g i j) (fun z ↦ M z.1))
    (hVs : ∀ z, ‖V z‖ ≤ M z.1) (hbs : ∀ a, ‖b‖ ≤ M a) :
    (∀ i, Jet 1 (gapBeta B i) (fun z ↦ 30 * M z.1 ^ 2)) ∧
    Jet 0 (gapGamma B b) (fun z ↦ 30 * M z.1 ^ 2) ∧
    (∀ i j, Jet 2 (gapMetric B g i j) (fun z ↦ 30 * M z.1 ^ 2)) ∧
    (∀ i, Jet 1 (gapLinear B g b i) (fun z ↦ 30 * M z.1 ^ 2)) ∧
    Jet 0 (gapPotential B V b) (fun z ↦ 30 * M z.1 ^ 2) := by
  have hMM (a : ℝ) : M a ≤ M a ^ 2 := by
    simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right (hM a) (zero_le_one.trans (hM a))
  have hc : Jet 1 (gapC B b) (fun z ↦ 5 * M z.1 / 2) := by
    have hsum := LevelGapDirectionalBounds.sum (s := Finset.univ)
      (fun i _ ↦ smooth_D (hB i) (s i)) fun i _ ↦ (hBs i).deriv (space_mem i)
    have hsc := hsum.smul (smooth_sum fun i _ ↦ smooth_D (hB i) (s i)) (1 / 2)
    have hb := LevelGapDirectionalBounds.const (dirs := levelGapPhysicalDirections) (j := 1)
      (fun z : ST ↦ hbs z.1)
    have he : gapC B b = (1 / 2 : ℝ) • (∑ i, D (s i) (B i)) + fun _ ↦ b := by
      funext z
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      unfold gapC
      ring
    rw [he]
    refine (hsc.add (smooth_smul (smooth_sum fun i _ ↦ smooth_D (hB i) (s i)) _)
      contDiff_const hb).majorize fun z ↦ ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
    linarith only
  have hγ : Jet 1 (gapGamma B b) (fun z ↦ 5 * M z.1) :=
    (hc.smul (smooth_gapC hB) 2).majorize fun _ ↦ by rw [show ‖(2 : ℝ)‖ = 2 by norm_num]; ring_nf; exact le_rfl
  refine ⟨fun i ↦ ?_, hγ.lower.majorize (fun z ↦ ?_), fun i j ↦ ?_, fun i ↦ ?_, ?_⟩
  · exact ((hBs i).lower.smul (hB i) 2).majorize fun z ↦ by
      simp only [Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith only [hMM z.1, sq_nonneg (M z.1)]
  · nlinarith only [hMM z.1, hM z.1, sq_nonneg (M z.1)]
  · exact (((hBs i).mul (hB i) (hB j) (hBs j)).sub
      ((hB i).mul (hB j)) (hg i j) (hgs i j)).majorize fun z ↦ by nlinarith only [hMM z.1, hM z.1, sq_nonneg (M z.1)]
  · have hprod (j : Fin 3) := (hBs j).lower.mul (hB j) (smooth_D (hB i) (s j))
        ((hBs i).deriv (space_mem j))
    have hsum := LevelGapDirectionalBounds.sum (s := Finset.univ)
      (fun j _ ↦ (hB j).mul (smooth_D (hB i) (s j))) fun j _ ↦ hprod j
    have hdiv := LevelGapDirectionalBounds.sum (s := Finset.univ)
      (fun j _ ↦ smooth_D (hg j i) (s j)) fun j _ ↦ (hgs j i).deriv (space_mem j)
    have hmix := hγ.mul (smooth_gapGamma hB) (hB i) (hBs i).lower
    have h₁ := ((hBs i).deriv time_mem).add (smooth_D (hB i) t)
      (smooth_sum fun j _ ↦ (hB j).mul (smooth_D (hB i) (s j))) hsum
    have h₂ := h₁.add ((smooth_D (hB i) t).add (smooth_sum fun j _ ↦
      (hB j).mul (smooth_D (hB i) (s j)))) ((smooth_gapGamma hB).mul (hB i)) hmix
    exact (h₂.sub (((smooth_D (hB i) t).add (smooth_sum fun j _ ↦
      (hB j).mul (smooth_D (hB i) (s j)))).add ((smooth_gapGamma hB).mul (hB i)))
        (smooth_sum fun j _ ↦ smooth_D (hg j i) (s j)) hdiv).majorize fun z ↦ by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
      nlinarith only [hMM z.1, hM z.1, sq_nonneg (M z.1)]
  · have hprod (i : Fin 3) := (hBs i).lower.lower.mul (hB i) (smooth_D (smooth_gapC hB) (s i))
        (hc.deriv (space_mem i))
    have hsum := LevelGapDirectionalBounds.sum (s := Finset.univ)
      (fun i _ ↦ (hB i).mul (smooth_D (smooth_gapC hB) (s i))) fun i _ ↦ hprod i
    have hsumc : ContDiff ℝ ∞ (∑ i, B i * D (s i) (gapC B b)) :=
      smooth_sum fun i _ ↦ (hB i).mul (smooth_D (smooth_gapC hB) _)
    have ht := (hc.deriv time_mem).add (smooth_D (smooth_gapC hB) t) hsumc hsum
    have hcc := hc.lower.mul (smooth_gapC hB) (smooth_gapC hB) hc.lower
    have h₂ := ht.add ((smooth_D (smooth_gapC hB) t).add hsumc)
      ((smooth_gapC hB).mul (smooth_gapC hB)) hcc
    exact (h₂.add (((smooth_D (smooth_gapC hB) t).add hsumc).add
      ((smooth_gapC hB).mul (smooth_gapC hB))) hV hVs).majorize fun z ↦ by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
      nlinarith only [hMM z.1, hM z.1, sq_nonneg (M z.1)]

end Coefficients


private abbrev vx (i : Fin 3) : XY := (v i, 0)
private abbrev vy (i : Fin 3) : XY := (0, v i)
/-- The six coordinate directions of the output and input positions. -/
@[expose] def levelGapKernelDirections : Set XY :=
  Set.range (fun i ↦ (levelGapSpatialDirection i, 0)) ∪
    Set.range (fun i ↦ (0, levelGapSpatialDirection i))
private theorem vx_mem (i : Fin 3) : vx i ∈ levelGapKernelDirections := Or.inl ⟨i, rfl⟩
private theorem vy_mem (i : Fin 3) : vy i ∈ levelGapKernelDirections := Or.inr ⟨i, rfl⟩

private abbrev SmoothPair := levelSmoothSupported XY univ

private def gapSlice {k : KS → ℝ} (h : ContDiff ℝ ∞ k) (a : ℝ) : SmoothPair :=
  ⟨fun z ↦ k ((a, z.1), z.2), h.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd),
    subset_univ _⟩

private def mulX {f : ST → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℝ) : SmoothPair →ₗ[ℝ] SmoothPair :=
  levelMultiply (hf.comp ((contDiff_const (c := a)).prodMk contDiff_fst))

private def mulY {f : ST → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℝ) : SmoothPair →ₗ[ℝ] SmoothPair :=
  levelMultiply (hf.comp ((contDiff_const (c := a)).prodMk contDiff_snd))

private def gapDisplacementKernel
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hV : ContDiff ℝ ∞ V) (b a : ℝ) (k₀ k₁ k₂ : SmoothPair) : SmoothPair :=
  k₂ + (∑ i, mulX (smooth_gapBeta hB i) a (levelDirectional (vx i) k₁)) +
    mulX (smooth_gapGamma (b := b) hB) a k₁ +
    (∑ i, ∑ j, (mulX (smooth_gapMetric hB hg i j) a
      (levelDirectional (vx i) (levelDirectional (vx j) k₀)) -
      levelDirectional (vy j) (levelDirectional (vy i) (mulY (smooth_gapMetric hB hg i j) a k₀)))) +
    (∑ i, (mulX (smooth_gapLinear (b := b) hB hg i) a (levelDirectional (vx i) k₀) +
      levelDirectional (vy i) (mulY (smooth_gapLinear (b := b) hB hg i) a k₀))) +
    (mulX (smooth_gapPotential (b := b) hB hV) a k₀ -
      mulY (smooth_gapPotential (b := b) hB hV) a k₀)

private def gapVelocityKernel
    {B : Fin 3 → ST → ℝ} (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (b a : ℝ) (k₀ k₁ : SmoothPair) : SmoothPair :=
  (2 : ℝ) • k₁ + (∑ i, (mulX (smooth_gapBeta hB i) a (levelDirectional (vx i) k₀) +
    levelDirectional (vy i) (mulY (smooth_gapBeta hB i) a k₀))) +
    (mulX (smooth_gapGamma (b := b) hB) a k₀ - mulY (smooth_gapGamma (b := b) hB) a k₀)

private theorem slice_integrable {w : ST → ℝ} (hw : ContDiff ℝ ∞ w)
    (hwc : HasCompactSupport w) (a : ℝ) :
    let u := fun y ↦ (w (a, y) : ℂ)
    Measurable u ∧ Integrable u ∧ MemLp u 2 volume := by
  intro u
  have hc : ContDiff ℝ ∞ u :=
    Complex.ofRealCLM.contDiff.comp (hw.comp (contDiff_const.prodMk contDiff_id))
  have hs : HasCompactSupport u := by
    apply HasCompactSupport.of_support_subset_isCompact (hwc.image continuous_snd)
    intro y hy
    exact ⟨(a, y), subset_tsupport w fun h ↦ hy (Complex.ofReal_eq_zero.mpr h), rfl⟩
  exact ⟨hc.continuous.measurable, hc.continuous.integrable_of_hasCompactSupport hs,
    (hs.toSchwartzMap hc).memLp 2 (by norm_num) volume⟩

private def gapAction {w : ST → ℝ} (hw : Continuous w) (hwc : HasCompactSupport w)
    (a : ℝ) (x : Space) : SmoothPair →ₗ[ℝ] ℝ where
  toFun k := ∫ y, (k : XY → ℝ) (x, y) * w (a, y)
  map_add' k l := by
    have hi (k : SmoothPair) : Integrable (fun y ↦ (k : XY → ℝ) (x, y) * w (a, y)) := by
      apply ((k.property.1.continuous.comp (continuous_const.prodMk continuous_id)).mul
        (hw.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
      apply HasCompactSupport.of_support_subset_isCompact (hwc.image continuous_snd)
      intro y hy
      exact ⟨(a, y), subset_tsupport w fun h ↦ hy (mul_eq_zero_of_right _ h), rfl⟩
    simp only [Submodule.coe_add, Pi.add_apply, add_mul]
    exact integral_add (hi k) (hi l)
  map_smul' c k := by
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
      integral_const_mul]

private theorem D_sliceX {f : XY → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) (y : Space) :
    (fun x ↦ D (vx i) f (x, y)) = D (v i) (fun x ↦ f (x, y)) := by
  simpa only [ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add] using
    (D_affine hf (ContinuousLinearMap.inl ℝ Space Space) (0, y) (v i)).symm

private theorem D_sliceY {f : XY → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) (x : Space) :
    (fun y ↦ D (vy i) f (x, y)) = D (v i) (fun y ↦ f (x, y)) := by
  simpa only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] using
    (D_affine hf (ContinuousLinearMap.inr ℝ Space Space) (x, 0) (v i)).symm

private theorem gapAction_mulX {w : ST → ℝ} (hw : Continuous w) (hwc : HasCompactSupport w)
    {f : ST → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℝ) (x : Space) (k : SmoothPair) :
    gapAction hw hwc a x (mulX hf a k) = f (a, x) * gapAction hw hwc a x k := by
  change (∫ y, (f (a, x) * (k : XY → ℝ) (x, y)) * w (a, y)) = _
  simp only [mul_assoc, integral_const_mul, gapAction, LinearMap.coe_mk, AddHom.coe_mk]

private theorem gapAction_mulY_sub {w : ST → ℝ} (hw : Continuous w) (hwc : HasCompactSupport w)
    {f : ST → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℝ) (x : Space) (k : SmoothPair) :
    gapAction hw hwc a x (mulX hf a k - mulY hf a k) =
      ∫ y, (f (a, x) - f (a, y)) * (k : XY → ℝ) (x, y) * w (a, y) := by
  change (∫ y, (f (a, x) * (k : XY → ℝ) (x, y) - f (a, y) * (k : XY → ℝ) (x, y)) * w (a, y)) = _
  simp only [sub_mul]

private theorem gapAction_directionX {w : ST → ℝ} (hw : Continuous w) (hwc : HasCompactSupport w)
    (a : ℝ) (x : Space) (k : SmoothPair) (i : Fin 3) :
    gapAction hw hwc a x (levelDirectional (vx i) k) =
      ∫ y, D (v i) (fun x ↦ (k : XY → ℝ) (x, y)) x * w (a, y) := by
  apply integral_congr_ae
  exact .of_forall fun y ↦ congrArg (· * w (a, y)) (congrFun (D_sliceX k.property.1 i y) x)

private theorem gapAction_directionXX {w : ST → ℝ} (hw : Continuous w) (hwc : HasCompactSupport w)
    (a : ℝ) (x : Space) (k : SmoothPair) (i j : Fin 3) :
    gapAction hw hwc a x (levelDirectional (vx i) (levelDirectional (vx j) k)) =
      ∫ y, D (v i) (D (v j) (fun x ↦ (k : XY → ℝ) (x, y))) x * w (a, y) := by
  rw [gapAction_directionX]
  apply integral_congr_ae
  refine .of_forall fun y ↦ ?_
  have he := D_sliceX k.property.1 j y
  change D (v i) (fun x ↦ D (vx j) (k : XY → ℝ) (x, y)) x * w (a, y) = _
  rw [he]

private theorem gapAction_directionY {w : ST → ℝ} (hw : Continuous w) (hwc : HasCompactSupport w)
    (a : ℝ) (x : Space) (k : SmoothPair) (i : Fin 3) :
    gapAction hw hwc a x (levelDirectional (vy i) k) =
      ∫ y, D (v i) (fun y ↦ (k : XY → ℝ) (x, y)) y * w (a, y) := by
  apply integral_congr_ae
  exact .of_forall fun y ↦ congrArg (· * w (a, y)) (congrFun (D_sliceY k.property.1 i x) y)

private theorem gapAction_directionYY {w : ST → ℝ} (hw : Continuous w) (hwc : HasCompactSupport w)
    (a : ℝ) (x : Space) (k : SmoothPair) (i j : Fin 3) :
    gapAction hw hwc a x (levelDirectional (vy i) (levelDirectional (vy j) k)) =
      ∫ y, D (v i) (D (v j) (fun y ↦ (k : XY → ℝ) (x, y))) y * w (a, y) := by
  rw [gapAction_directionY]
  apply integral_congr_ae
  refine .of_forall fun y ↦ ?_
  have he := D_sliceY k.property.1 j x
  change D (v i) (fun y ↦ D (vy j) (k : XY → ℝ) (x, y)) y * w (a, y) = _
  rw [he]

private theorem mulY_apply {f : ST → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℝ)
    (k : SmoothPair) (z : XY) : (mulY hf a k : XY → ℝ) z = (k : XY → ℝ) z * f (a, z.2) := by
  change f (a, z.2) * (k : XY → ℝ) z = _
  exact mul_comm _ _

private theorem gap_commutator_kernel_pair
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V w : ST → ℝ} {k : KS → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hV : ContDiff ℝ ∞ V) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hk : ContDiff ℝ ∞ k) (b a : ℝ) (x : Space) :
    let K := physicalLevelKernelTest k
    let P := physicalLevelOperator B g V b
    let hwt := physicalLevelTimeDerivative_test hw
    let hwtc := hwc.of_isClosed_subset (isClosed_tsupport _) hwt.2
    let k₀ := gapSlice hk a
    let k₁ := gapSlice (contDiff_levelMidpointTimeDerivative hk) a
    let k₂ := gapSlice (contDiff_levelMidpointTimeDerivative (contDiff_levelMidpointTimeDerivative hk)) a
    P (K w) (a, x) - K (P w) (a, x) =
      gapAction hw.continuous hwc a x (gapDisplacementKernel hB hg hV b a k₀ k₁ k₂) +
      gapAction hwt.1.continuous hwtc a x (gapVelocityKernel hB b a k₀ k₁) := by
  intro K P hwt hwtc k₀ k₁ k₂
  rw [physicalLevelOperator_kernel_commutator_integrals hB hg hV hw hwc hk b a x]
  dsimp only
  simp only [gapDisplacementKernel, gapVelocityKernel, map_add, map_sum, map_smul,
    smul_eq_mul]
  simp only [gapAction_mulY_sub hw.continuous hwc, gapAction_mulY_sub hwt.1.continuous hwtc]
  simp only [map_sub]
  simp only [gapAction_mulX hw.continuous hwc, gapAction_mulX hwt.1.continuous hwtc]
  simp only [gapAction_directionXX, gapAction_directionYY]
  simp only [gapAction_directionX hw.continuous hwc, gapAction_directionY hw.continuous hwc,
    gapAction_directionX hwt.1.continuous hwtc, gapAction_directionY hwt.1.continuous hwtc,
    mulY_apply]
  simp only [gapAction, LinearMap.coe_mk, AddHom.coe_mk, k₀, k₁, k₂, gapSlice, gapC,
    gapBeta, gapGamma, gapMetric, gapLinear, gapPotential, physicalLevelTimeDerivative,
    physicalLevelKernelTest, Finset.sum_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply,
    Pi.smul_apply, smul_eq_mul, pow_two, Finset.sum_add_distrib, D, t, s, v]
  first | ac_rfl | ring


private theorem left_coefficient {f : ST → ℝ} (hf : ContDiff ℝ ∞ f) {a : ℝ} {L : ℝ → ℝ} {j : ℕ}
    (h : LevelGapDirectionalBounds levelGapPhysicalDirections j f (fun z ↦ L z.1)) :
    LevelGapDirectionalBounds levelGapKernelDirections j (fun z ↦ f (a, z.1)) (fun _ ↦ L a) := by
  let S : XY →L[ℝ] ST := (0 : XY →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ Space Space)
  have hm : MapsTo S levelGapKernelDirections levelGapPhysicalDirections := by
    rintro z (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact space_mem i
    · have he : S (vy i) = 0 := rfl
      rw [he]
      exact Or.inl rfl
  have he (z : XY) : S z + (a, 0) = (a, z.1) := by
    simp [S, Prod.mk_add_mk]
  simpa only [he] using h.affine hf S (a, 0) hm


private theorem right_coefficient {f : ST → ℝ} (hf : ContDiff ℝ ∞ f) {a : ℝ} {L : ℝ → ℝ} {j : ℕ}
    (h : LevelGapDirectionalBounds levelGapPhysicalDirections j f (fun z ↦ L z.1)) :
    LevelGapDirectionalBounds levelGapKernelDirections j (fun z ↦ f (a, z.2)) (fun _ ↦ L a) := by
  let S : XY →L[ℝ] ST := (0 : XY →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ Space Space)
  have hm : MapsTo S levelGapKernelDirections levelGapPhysicalDirections := by
    rintro z (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · have he : S (vx i) = 0 := rfl
      rw [he]
      exact Or.inl rfl
    · exact space_mem i
  have he (z : XY) : S z + (a, 0) = (a, z.2) := by
    simp [S, Prod.mk_add_mk]
  simpa only [he] using h.affine hf S (a, 0) hm

private theorem bound_mulX {f : ST → ℝ} (hf : ContDiff ℝ ∞ f) {a : ℝ} {L : ℝ → ℝ}
    {k : SmoothPair} {G : XY → ℝ} {j : ℕ}
    (h : LevelGapDirectionalBounds levelGapPhysicalDirections j f (fun z ↦ L z.1))
    (hk : LevelGapDirectionalBounds levelGapKernelDirections j (k : XY → ℝ) G) :
    LevelGapDirectionalBounds levelGapKernelDirections j (mulX hf a k : XY → ℝ) (fun z ↦ 2 ^ j * (L a * G z)) :=
  (left_coefficient (a := a) hf h).mul (hf.comp (contDiff_const.prodMk contDiff_fst))
    k.property.1 hk

private theorem bound_mulY {f : ST → ℝ} (hf : ContDiff ℝ ∞ f) {a : ℝ} {L : ℝ → ℝ}
    {k : SmoothPair} {G : XY → ℝ} {j : ℕ}
    (h : LevelGapDirectionalBounds levelGapPhysicalDirections j f (fun z ↦ L z.1))
    (hk : LevelGapDirectionalBounds levelGapKernelDirections j (k : XY → ℝ) G) :
    LevelGapDirectionalBounds levelGapKernelDirections j (mulY hf a k : XY → ℝ) (fun z ↦ 2 ^ j * (L a * G z)) :=
  (right_coefficient (a := a) hf h).mul (hf.comp (contDiff_const.prodMk contDiff_snd))
    k.property.1 hk

private theorem gap_kernel_pair_bounds
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hV : ContDiff ℝ ∞ V) {b : ℝ} {M : ℝ → ℝ}
    (hM : ∀ a, 1 ≤ M a)
    (hBs : ∀ i, LevelGapDirectionalBounds levelGapPhysicalDirections 2 (B i) (fun z ↦ M z.1))
    (hgs : ∀ i j, LevelGapDirectionalBounds levelGapPhysicalDirections 2 (g i j) (fun z ↦ M z.1))
    (hVs : ∀ z, ‖V z‖ ≤ M z.1) (hbs : ∀ a, ‖b‖ ≤ M a)
    (a : ℝ) {k₀ k₁ k₂ : SmoothPair} {G : XY → ℝ}
    (hk₀ : LevelGapDirectionalBounds levelGapKernelDirections 2 (k₀ : XY → ℝ) G)
    (hk₁ : LevelGapDirectionalBounds levelGapKernelDirections 1 (k₁ : XY → ℝ) G)
    (hk₂ : LevelGapDirectionalBounds levelGapKernelDirections 0 (k₂ : XY → ℝ) G) (z : XY) :
    ‖(gapDisplacementKernel hB hg hV b a k₀ k₁ k₂ : XY → ℝ) z‖ ≤ 64 * (30 * M a ^ 2 * G z) ∧
    ‖(gapVelocityKernel hB b a k₀ k₁ : XY → ℝ) z‖ ≤ 64 * (30 * M a ^ 2 * G z) := by
  obtain ⟨hβ, hγ, hm, hℓ, hW⟩ := gap_coefficient_bounds hB hg hV hM hBs hgs hVs hbs
  let L := 30 * M a ^ 2
  have hL : 1 ≤ L := by
    have hs : 1 ≤ M a ^ 2 := one_le_pow₀ (hM a)
    dsimp only [L]
    linarith only [hs]
  have hG : 0 ≤ G z := (norm_nonneg _).trans (hk₂.value z)
  have hA : 0 ≤ L * G z := mul_nonneg (zero_le_one.trans hL) hG
  have hbase : G z ≤ L * G z := le_mul_of_one_le_left hG hL
  have hx₁ (i : Fin 3) := (bound_mulX (a := a) (L := fun t ↦ 30 * M t ^ 2) (k := levelDirectional (vx i) k₁) (smooth_gapBeta hB i) (hβ i).lower
    (hk₁.deriv (vx_mem i))).value z
  have hγ₁ := (bound_mulX (a := a) (L := fun t ↦ 30 * M t ^ 2) (smooth_gapGamma (b := b) hB) hγ hk₁.lower).value z
  have hmX (i j : Fin 3) := (bound_mulX (a := a) (L := fun t ↦ 30 * M t ^ 2) (k := levelDirectional (vx i) (levelDirectional (vx j) k₀)) (smooth_gapMetric hB hg i j) (hm i j).lower.lower
    ((hk₀.deriv (vx_mem j)).deriv (vx_mem i))).value z
  have hmY (i j : Fin 3) := (((bound_mulY (a := a) (L := fun t ↦ 30 * M t ^ 2) (smooth_gapMetric hB hg i j) (hm i j) hk₀).deriv
    (vy_mem i)).deriv (vy_mem j)).value z
  have hℓX (i : Fin 3) := (bound_mulX (a := a) (L := fun t ↦ 30 * M t ^ 2) (k := levelDirectional (vx i) k₀) (smooth_gapLinear (b := b) hB hg i) (hℓ i).lower
    ((hk₀.deriv (vx_mem i)).lower)).value z
  have hℓY (i : Fin 3) := ((bound_mulY (a := a) (L := fun t ↦ 30 * M t ^ 2) (smooth_gapLinear (b := b) hB hg i) (hℓ i)
    hk₀.lower).deriv (vy_mem i)).value z
  have hWX := (bound_mulX (a := a) (L := fun t ↦ 30 * M t ^ 2) (smooth_gapPotential (b := b) hB hV) hW hk₀.lower.lower).value z
  have hWY := (bound_mulY (a := a) (L := fun t ↦ 30 * M t ^ 2) (smooth_gapPotential (b := b) hB hV) hW hk₀.lower.lower).value z
  have hβX (i : Fin 3) := (bound_mulX (a := a) (L := fun t ↦ 30 * M t ^ 2) (k := levelDirectional (vx i) k₀) (smooth_gapBeta hB i) (hβ i).lower
    ((hk₀.deriv (vx_mem i)).lower)).value z
  have hβY (i : Fin 3) := ((bound_mulY (a := a) (L := fun t ↦ 30 * M t ^ 2) (smooth_gapBeta hB i) (hβ i)
    hk₀.lower).deriv (vy_mem i)).value z
  have hγX := (bound_mulX (a := a) (L := fun t ↦ 30 * M t ^ 2) (smooth_gapGamma (b := b) hB) hγ hk₀.lower.lower).value z
  have hγY := (bound_mulY (a := a) (L := fun t ↦ 30 * M t ^ 2) (smooth_gapGamma (b := b) hB) hγ hk₀.lower.lower).value z
  have hsm : ‖((2 : ℝ) • k₁ : SmoothPair).val z‖ ≤ 2 * G z := by
    change ‖(2 : ℝ) • (k₁ : XY → ℝ) z‖ ≤ _
    rw [norm_smul, show ‖(2 : ℝ)‖ = 2 by norm_num]
    exact mul_le_mul_of_nonneg_left (hk₁.value z) zero_le_two
  have hsum {f : Fin 3 → ℝ} {J : ℝ} (h : ∀ i, ‖f i‖ ≤ J) : ‖∑ i, f i‖ ≤ 3 * J := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin 3, J := Finset.sum_le_sum fun i _ ↦ h i
      _ = _ := by simp
  have h₁ := hsum hx₁
  have h₂ := hsum fun i ↦ hsum fun j ↦ (norm_sub_le _ _).trans (add_le_add (hmX i j) (hmY i j))
  have h₃ := hsum fun i ↦ (norm_add_le _ _).trans (add_le_add (hℓX i) (hℓY i))
  have h₄ := (norm_sub_le _ _).trans (add_le_add hWX hWY)
  have h₅ := hsum fun i ↦ (norm_add_le _ _).trans (add_le_add (hβX i) (hβY i))
  have h₆ := (norm_sub_le _ _).trans (add_le_add hγX hγY)
  change _ ≤ 64 * (L * G z) ∧ _ ≤ 64 * (L * G z)
  constructor
  · simp only [gapDisplacementKernel, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_sum,
      Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
    refine ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (add_le_add (hk₂.value z) h₁)) hγ₁)) h₂)) h₃)) h₄)).trans ?_
    change G z + 3 * (2 ^ (0 : ℕ) * (L * G z)) + 2 ^ (0 : ℕ) * (L * G z) +
      3 * (3 * (2 ^ (0 : ℕ) * (L * G z) + 2 ^ (2 : ℕ) * (L * G z))) +
      3 * (2 ^ (0 : ℕ) * (L * G z) + 2 ^ (1 : ℕ) * (L * G z)) +
      (2 ^ (0 : ℕ) * (L * G z) + 2 ^ (0 : ℕ) * (L * G z)) ≤ _
    linarith only [hbase, hA]
  · simp only [gapVelocityKernel, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_sum,
      Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
    refine ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add hsm h₅)) h₆)).trans ?_
    change 2 * G z + 3 * (2 ^ (0 : ℕ) * (L * G z) + 2 ^ (1 : ℕ) * (L * G z)) +
      (2 ^ (0 : ℕ) * (L * G z) + 2 ^ (0 : ℕ) * (L * G z)) ≤ _
    linarith only [hbase, hA]


private def realJet : List XY → (XY → ℝ) → (XY → ℝ)
  | [], f => f
  | w :: ws, f => D w (realJet ws f)

private theorem smooth_realJet {f : XY → ℝ} (hf : ContDiff ℝ ∞ f) (vs : List XY) :
    ContDiff ℝ ∞ (realJet vs f) := by
  induction vs with
  | nil => exact hf
  | cons w ws ih => exact smooth_D ih w

private theorem complex_realJet {f : XY → ℝ} (hf : ContDiff ℝ ∞ f) (vs : List XY) :
    levelGapKernelJet (fun z ↦ (f z : ℂ)) vs = fun z ↦ (realJet vs f z : ℂ) := by
  induction vs with
  | nil => rfl
  | cons w ws ih =>
    simp only [levelGapKernelJet, ih]
    funext z
    exact congrArg (fun L : XY →L[ℝ] ℂ ↦ L w)
      ((Complex.ofRealCLM.hasFDerivAt.comp z
        ((smooth_realJet hf ws).differentiable (by simp) z).hasFDerivAt).fderiv)

private theorem realJet_append {f : XY → ℝ} (vs : List XY) (w : XY) :
    realJet (vs ++ [w]) f = realJet vs (D w f) := by
  induction vs with
  | nil => rfl
  | cons u us ih => simp only [List.cons_append, realJet, ih]

private theorem directionalBounds_of_realJet {f : XY → ℝ} {j : ℕ} {G : XY → ℝ}
    (h : ∀ vs : List XY, vs.length ≤ j → (∀ w ∈ vs, w ∈ levelGapKernelDirections) →
      ∀ z, ‖realJet vs f z‖ ≤ G z) :
    LevelGapDirectionalBounds levelGapKernelDirections j f G := by
  induction j generalizing f with
  | zero => exact h [] (by simp) (by simp)
  | succ j ih =>
    refine ⟨h [] (by simp) (by simp), fun w hw ↦ ih fun vs hn hs z ↦ ?_⟩
    rw [← realJet_append vs w]
    exact h (vs ++ [w]) (by simpa only [List.length_append, List.length_singleton]
      using Nat.add_le_add_right hn 1) (fun u hu ↦ by
        rcases List.mem_append.mp hu with hu | hu
        · exact hs u hu
        · exact (List.mem_singleton.mp hu).symm ▸ hw) z

private theorem gap_symbol_kernel_bounds {p : KS → ℝ}
    (hp : ContDiff ℝ ∞ p)
    (hps : ∀ a : ℝ, ∃ F : Set Space, IsCompact F ∧
      ∀ᶠ b in 𝓝 a, ∀ x ξ : Space, ξ ∉ F → p ((b, x), ξ) = 0)
    (heven : ∀ z, Function.Even (fun ξ ↦ p (z, ξ)))
    {H r a B : ℝ} (hH : 0 < H) (hH₁ : H ≤ 1) (hr : 0 < r) (hB : 0 ≤ B)
    {S : Set Space} (hS : IsCompact S)
    (hS₀ : ∀ z ξ, ξ ∉ S → p ((a, z), H⁻¹ • ξ) = 0)
    {m d j : ℕ} (hd : m + j + 8 ≤ 2 * d) (hj : j ≤ 2)
    (hjet : ∀ vs : List XY, vs.length ≤ j → (∀ w ∈ vs, w ∈ levelGapKernelDirections) →
      ∀ n ≤ 2 * d, ∀ z ξ, ‖iteratedFDeriv ℝ n
        (fun η ↦ levelGapAmplitudeJet H levelGapRelativePosition
          (levelGapDifferenceAmplitude H r a p) vs (z, η)) ξ‖ ≤ B) :
    LevelGapDirectionalBounds levelGapKernelDirections j (fun z ↦ levelGapDifferenceKernel r p ((a, z.1), z.2))
      (fun z ↦ (compactFourierDecayConstant d S * B * (min (r / 2) 1)⁻¹ ^ (m + 5)) *
        H ^ m * japaneseBracket (z.1 - z.2) ^ (-5 : ℤ)) := by
  apply directionalBounds_of_realJet
  intro vs hv hvs z
  have hk : ContDiff ℝ ∞ (levelGapDifferenceKernel r p) :=
    (contDiff_physicalLevelWeylKernel (contDiff_levelMidpointDiagonal r) hp hps).sub
      (contDiff_physicalLevelWeylKernel contDiff_const hp hps)
  have hkc : ContDiff ℝ ∞ (fun z : XY ↦ levelGapDifferenceKernel r p ((a, z.1), z.2)) :=
    hk.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
  have h := norm_levelGapDifferenceKernelJet_le hS hH hH₁ hr hB hp
    (integrable_physicalLevelWeyl_slice hp.continuous hps) heven hS₀ vs
    (by omega : m + vs.length + 8 ≤ 2 * d) (hjet vs hv hvs) z.1 z.2
  rw [complex_realJet hkc, Complex.norm_real, Prod.mk.eta] at h
  refine h.trans ?_
  have hq : 1 ≤ (min (r / 2) 1)⁻¹ :=
    (one_le_inv₀ (lt_min (half_pos hr) zero_lt_one)).mpr (min_le_right _ _)
  have hd₀ : 0 ≤ compactFourierDecayConstant d S * B := by
    unfold compactFourierDecayConstant
    positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (by omega)) hd₀)
    (by positivity)) (zpow_nonneg (japaneseBracket_pos _).le _)


/-- Removing proper support from the physical midpoint high cutoff costs
(C_n H^3(X_a+Y_a)) in the full spatial-cutoff commutator. The coefficient
inputs are ordinary order-two directional derivatives of the drift and
metric and order-zero bounds of the potential and shift. The symbol inputs
are finite scaled-frequency seminorms at fixed time. The same constant
works for every weight exponent above the base exponent, including the
two neighboring exponents. -/
theorem physical_level_full_truncation_commutator_reweight
    {r b a H : ℝ} (hr : 0 < r) (hH : 0 < H) (hsmall : H ≤ Real.exp (-1))
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V w : ST → ℝ} {p : KS → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hV : ContDiff ℝ ∞ V) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hp : ContDiff ℝ ∞ p)
    (hps : ∀ a : ℝ, ∃ F : Set Space, IsCompact F ∧
      ∀ᶠ b in 𝓝 a, ∀ x ξ : Space, ξ ∉ F → p ((b, x), ξ) = 0)
    (heven : ∀ z, Function.Even (fun ξ ↦ p (z, ξ)))
    {M : ℝ → ℝ} (hM : ∀ s, 1 ≤ M s) {J : ℝ} {loss : ℕ}
    (hMa : M a ≤ J * (H ^ loss)⁻¹)
    (hBs : ∀ i, LevelGapDirectionalBounds levelGapPhysicalDirections 2 (B i) (fun z ↦ M z.1))
    (hgs : ∀ i j, LevelGapDirectionalBounds levelGapPhysicalDirections 2 (g i j) (fun z ↦ M z.1))
    (hVs : ∀ z, ‖V z‖ ≤ M z.1) (hbs : ∀ a, ‖b‖ ≤ M a)
    {S : Set Space} (hS : IsCompact S) {n d : ℕ} (hd : n + 2 * loss + 15 ≤ 2 * d)
    {A : ℝ} (hA : 0 ≤ A)
    {levels : Finset ℕ} (hn : levels.card = n)
    {K Δ : ℕ → ℝ} {F₀ F C θ : ℝ} (hF : F₀ ≤ F) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hcap : ∀ i ∈ levels, Δ i ≤ Real.log H⁻¹ / 32)
    {U : Space → ℂ} :
    let T := levelMidpointTimeDerivative
    let pjet : Fin 3 → KS → ℝ := ![p, T p, T (T p)]
    let u := fun x ↦ (w (a, x) : ℂ)
    let v := fun x ↦ (physicalLevelTimeDerivative w (a, x) : ℂ)
    (∀ j z ξ, ξ ∉ S → pjet j ((a, z), H⁻¹ • ξ) = 0) →
    (∀ (j : Fin 3) (vs : List XY), vs.length + (j : ℕ) ≤ 2 →
      (∀ e ∈ vs, e ∈ levelGapKernelDirections) →
      ∀ k ≤ 2 * d, ∀ z ξ, ‖iteratedFDeriv ℝ k
        (fun η ↦ levelGapAmplitudeJet H levelGapRelativePosition
          (levelGapDifferenceAmplitude H r a (pjet j)) vs (z, η)) ξ‖ ≤ A) →
    MemLp (fun ξ ↦ annularTailPlus levels K Δ F₀ C H ξ •
      (japaneseBracket ξ • 𝓕 u ξ)) 2 volume →
    MemLp (fun ξ ↦ annularTailVelocity levels K Δ F₀ C H ξ • 𝓕 v ξ) 2 volume →
    MemLp (fun ξ ↦ annularTailMinus levels K Δ F₀ C H ξ • U ξ) 2 volume →
    let P := physicalLevelOperator B g V b
    let Q := fun χ f ↦ f - physicalLevelKernelTest (physicalLevelWeylKernel χ p) f
    let E : Space → ℂ := fun x ↦ (θ * ((P (Q (levelMidpointDiagonal r) w) (a, x) -
        Q (levelMidpointDiagonal r) (P w) (a, x)) -
      (P (Q (fun _ ↦ 1) w) (a, x) - Q (fun _ ↦ 1) (P w) (a, x))) : ℝ)
    Integrable E ∧ MemLp (𝓕 E) 2 volume ∧ Real.exp (-F) * norm₂ (𝓕 E) ≤
      (3840 * J ^ 2 * (compactFourierDecayConstant d S * A *
        (min (r / 2) 1)⁻¹ ^ (n + 2 * loss + 10)) * weylMomentConstant) * H ^ 3 *
        (annularTailX levels K Δ F₀ C H (𝓕 u) (𝓕 v) + annularTailY levels K Δ F₀ C H U) := by
  intro T pjet u v hS₀ hjet hu hv hU P Q E
  have hH₁ : H ≤ 1 := hsmall.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hTp := contDiff_levelMidpointTimeDerivative hp
  have hTTp := contDiff_levelMidpointTimeDerivative hTp
  have hsT (a : ℝ) : ∃ F : Set Space, IsCompact F ∧
      ∀ᶠ b in 𝓝 a, ∀ x ξ : Space, ξ ∉ F → T p ((b, x), ξ) = 0 := by
    obtain ⟨F, hF, h⟩ := hps a
    exact ⟨F, hF, levelMidpointTimeDerivative_local_support h⟩
  have hsTT (a : ℝ) : ∃ F : Set Space, IsCompact F ∧
      ∀ᶠ b in 𝓝 a, ∀ x ξ : Space, ξ ∉ F → T (T p) ((b, x), ξ) = 0 := by
    obtain ⟨F, hF, h⟩ := hsT a
    exact ⟨F, hF, levelMidpointTimeDerivative_local_support h⟩
  let m := n + 2 * loss + 5
  let D₀ := compactFourierDecayConstant d S * A * (min (r / 2) 1)⁻¹ ^ (m + 5)
  let G (z : XY) := D₀ * H ^ m * japaneseBracket (z.1 - z.2) ^ (-5 : ℤ)
  have hD₀ : 0 ≤ D₀ := by
    unfold D₀ compactFourierDecayConstant
    positivity
  let k := levelGapDifferenceKernel r p
  have hproper := contDiff_physicalLevelWeylKernel (contDiff_levelMidpointDiagonal r) hp hps
  have hfree := contDiff_physicalLevelWeylKernel (χ := fun _ ↦ 1) contDiff_const hp hps
  have hk : ContDiff ℝ ∞ k := hproper.sub hfree
  have htk := contDiff_levelMidpointTimeDerivative hk
  have httk := contDiff_levelMidpointTimeDerivative htk
  have h1 : T k = levelGapDifferenceKernel r (T p) :=
    levelMidpointTimeDerivative_levelGapDifferenceKernel hp hps
  have h2 : T (T k) = levelGapDifferenceKernel r (T (T p)) := by
    rw [h1]
    exact levelMidpointTimeDerivative_levelGapDifferenceKernel hTp hsT
  let k₀ := gapSlice hk a
  let k₁ := gapSlice htk a
  let k₂ := gapSlice httk a
  have hk₀ : LevelGapDirectionalBounds levelGapKernelDirections 2 (k₀ : XY → ℝ) G :=
    gap_symbol_kernel_bounds hp hps heven hH hH₁ hr hA hS (hS₀ 0)
      (by dsimp only [m]; omega) (by decide)
      (fun vs hv hvs ↦ hjet 0 vs ((Nat.add_zero _).symm ▸ hv) hvs)
  have hk₁ : LevelGapDirectionalBounds levelGapKernelDirections 1 (k₁ : XY → ℝ) G := by
    change LevelGapDirectionalBounds _ _ (fun z : XY ↦ T k ((a, z.1), z.2)) G
    rw [h1]
    exact gap_symbol_kernel_bounds hTp hsT (levelMidpointTimeDerivative_even heven)
      hH hH₁ hr hA hS (hS₀ 1) (by dsimp only [m]; omega) (by decide)
      (fun vs hv hvs ↦ hjet 1 vs (Nat.add_le_add_right hv 1) hvs)
  have hk₂ : LevelGapDirectionalBounds levelGapKernelDirections 0 (k₂ : XY → ℝ) G := by
    change LevelGapDirectionalBounds _ _ (fun z : XY ↦ T (T k) ((a, z.1), z.2)) G
    rw [h2]
    exact gap_symbol_kernel_bounds hTTp hsTT
      (levelMidpointTimeDerivative_even (levelMidpointTimeDerivative_even heven))
      hH hH₁ hr hA hS (hS₀ 2) (by dsimp only [m]; omega) (by decide)
      (fun vs hv hvs ↦ hjet 2 vs (Nat.add_le_add_right hv 2) hvs)
  let kw := gapDisplacementKernel hB hg hV b a k₀ k₁ k₂
  let kv := gapVelocityKernel hB b a k₀ k₁
  let C₀ := 1920 * J ^ 2 * D₀
  have hC₀ : 0 ≤ C₀ := by unfold C₀; positivity
  have hfactor (z : XY) : 64 * (30 * M a ^ 2 * G z) ≤
      C₀ * H ^ (n + 5) * japaneseBracket (z.1 - z.2) ^ (-5 : ℤ) := by
    have hm₂ : M a ^ 2 ≤ (J * (H ^ loss)⁻¹) ^ 2 :=
      pow_le_pow_left₀ (zero_le_one.trans (hM a)) hMa _
    have hG : 0 ≤ G z := mul_nonneg (mul_nonneg hD₀ (pow_nonneg hH.le _))
      (zpow_nonneg (japaneseBracket_pos _).le _)
    calc
      _ ≤ 64 * (30 * (J * (H ^ loss)⁻¹) ^ 2 * G z) := by gcongr
      _ = _ := by
        have hm : m = (n + 5) + (loss + loss) := by dsimp only [m]; omega
        dsimp only [G, C₀]
        rw [hm, pow_add H (n + 5), pow_add H loss]
        field_simp [ne_of_gt hH]
        ring
  have hj (z : XY) := gap_kernel_pair_bounds hB hg hV hM hBs hgs hVs hbs a hk₀ hk₁ hk₂ z
  let l₁ (x y : Space) := -((kw : XY → ℝ) (x, y) : ℂ)
  let l₂ (x y : Space) := -((kv : XY → ℝ) (x, y) : ℂ)
  have hl₁ : Measurable (Function.uncurry l₁) :=
    (Complex.continuous_ofReal.comp kw.property.1.continuous).neg.measurable
  have hl₂ : Measurable (Function.uncurry l₂) :=
    (Complex.continuous_ofReal.comp kv.property.1.continuous).neg.measurable
  have hn₁ (x y : Space) : ‖l₁ x y‖ ≤ C₀ * H ^ (n + 5) * japaneseBracket (x - y) ^ (-5 : ℤ) := by
    simpa only [l₁, norm_neg, Complex.norm_real] using ((hj (x, y)).1.trans (hfactor (x, y)))
  have hn₂ (x y : Space) : ‖l₂ x y‖ ≤ C₀ * H ^ (n + 5) * japaneseBracket (x - y) ^ (-5 : ℤ) := by
    simpa only [l₂, norm_neg, Complex.norm_real] using ((hj (x, y)).2.trans (hfactor (x, y)))
  have hwt := physicalLevelTimeDerivative_test hw
  have hwtc := hwc.of_isClosed_subset (isClosed_tsupport _) hwt.2
  obtain ⟨huM, hu₁, hu₂⟩ := slice_integrable hw hwc a
  obtain ⟨hvM, hv₁, hv₂⟩ := slice_integrable hwt.1 hwtc a
  have htail := levelGap_kernel_pair_reweight hC₀ hH hsmall hl₁ hl₂ hn₁ hn₂
    huM hvM hu₁ hv₁ hu₂ hv₂ hn hF hθ hcap hu hv hU
  have hE : E = fun x ↦ θ • ((∫ y, l₁ x y * u y) + ∫ y, l₂ x y * v y) := by
    funext x
    have he := physicalLevelOperator_high_commutator_sub (b := b) (θ := θ) hB hg hV hw hwc hproper hfree (a, x)
    have hc := gap_commutator_kernel_pair hB hg hV hw hwc hk b a x
    change E x = _
    dsimp only [E]
    rw [he]
    change ((θ * (physicalLevelKernelTest k (P w) (a, x) -
      P (physicalLevelKernelTest k w) (a, x)) : ℝ) : ℂ) = _
    rw [← neg_sub, hc]
    let wact := gapAction hw.continuous hwc a x kw
    let vact := gapAction hwt.1.continuous hwtc a x kv
    change ((θ * -(wact + vact) : ℝ) : ℂ) = _
    have hwact : (∫ y, l₁ x y * u y) = -(wact : ℂ) := by
      simp only [l₁, u, neg_mul, integral_neg, ← Complex.ofReal_mul, integral_complex_ofReal,
        wact, gapAction, LinearMap.coe_mk, AddHom.coe_mk]
    have hvact : (∫ y, l₂ x y * v y) = -(vact : ℂ) := by
      simp only [l₂, v, neg_mul, integral_neg, ← Complex.ofReal_mul, integral_complex_ofReal,
        vact, gapAction, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hwact, hvact, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_add, Complex.real_smul]
    ring

  rw [hE]
  refine ⟨htail.1, htail.2.1, htail.2.2.trans_eq ?_⟩
  dsimp only [C₀, D₀]
  ring

end NLW
