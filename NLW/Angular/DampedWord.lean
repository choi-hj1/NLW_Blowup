module

public import NLW.Angular.CoordinateJets
public import NLW.Angular.DampedWithin

import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Differentiated damped transport on the closed profile half-space

Constant-direction words commute with the damped transport operator. The resulting
equations trade an outer time derivative for a spatial derivative, a lower-order
solution derivative, and a forcing derivative, all within the original domain.
-/

public section

open Set
open scoped ContDiff Topology

namespace NLW

/-- The damped transport operator, evaluated using the within derivative. -/
@[expose] noncomputable def dampedOperatorWithin (a b : ℝ) (v : ℝ × ℝ)
    (u : ProfilePoint → ℝ) (z : ProfilePoint) : ℝ :=
  fderivWithin ℝ u (profileDomain a) z (1, v) + b * u z

private theorem contDiffOn_directional {a : ℝ} {u : ProfilePoint → ℝ}
    (hu : ContDiffOn ℝ ∞ u (profileDomain a)) (d : ProfilePoint) :
    ContDiffOn ℝ ∞ (fun z ↦ fderivWithin ℝ u (profileDomain a) z d) (profileDomain a) :=
  (hu.fderivWithin (uniqueDiffOn_profile_domain a) (by simp)).clm_apply contDiffOn_const

/-- Finite words of constant within directional derivatives preserve smoothness. -/
theorem contDiffOn_directionalWordWithin_profile {a : ℝ} {u : ProfilePoint → ℝ}
    (hu : ContDiffOn ℝ ∞ u (profileDomain a)) {n : ℕ} (w : Fin n → ProfilePoint) :
    ContDiffOn ℝ ∞ (directionalWordWithin (profileDomain a) u n w) (profileDomain a) := by
  induction n with
  | zero => exact hu
  | succ n ih => exact contDiffOn_directional (ih (Fin.tail w)) (w 0)

private theorem fderivWithin_directional {a : ℝ} {u : ProfilePoint → ℝ}
    (hu : ContDiffOn ℝ ∞ u (profileDomain a)) {z : ProfilePoint} (hz : z ∈ profileDomain a)
    (d e : ProfilePoint) :
    fderivWithin ℝ (fun x ↦ fderivWithin ℝ u (profileDomain a) x d) (profileDomain a) z e =
      fderivWithin ℝ (fderivWithin ℝ u (profileDomain a)) (profileDomain a) z e d := by
  have hd := (hu.fderivWithin (uniqueDiffOn_profile_domain a) (m := ∞) (by simp)).differentiableOn (by simp) z hz
  rw [fderivWithin_clm_apply (uniqueDiffOn_profile_domain a z hz) hd (differentiableWithinAt_const d)]
  simp

private theorem directional_comm {a : ℝ} {u : ProfilePoint → ℝ}
    (hu : ContDiffOn ℝ ∞ u (profileDomain a)) {z : ProfilePoint} (hz : z ∈ profileDomain a)
    (d e : ProfilePoint) :
    fderivWithin ℝ (fun x ↦ fderivWithin ℝ u (profileDomain a) x d) (profileDomain a) z e =
      fderivWithin ℝ (fun x ↦ fderivWithin ℝ u (profileDomain a) x e) (profileDomain a) z d := by
  let s := profileDomain a
  have hconv : Convex ℝ s := (convex_Ici a).prod convex_univ
  have hne : (interior s).Nonempty := by
    change (interior (Ici a ×ˢ (univ : Set (ℝ × ℝ)))).Nonempty
    rw [interior_prod_eq, interior_Ici, interior_univ]
    exact ⟨(a + 1, 0), lt_add_one a, mem_univ _⟩
  have hfirst (x : ProfilePoint) (hx : x ∈ interior s) :
      HasFDerivAt u (fderivWithin ℝ u s x) x :=
    ((hu.differentiableOn (by simp) x (interior_subset hx)).hasFDerivWithinAt.hasFDerivAt (mem_interior_iff_mem_nhds.mp hx))
  have hsecond := ((hu.fderivWithin (uniqueDiffOn_profile_domain a) (m := ∞) (by simp)).differentiableOn (by simp) z hz).hasFDerivWithinAt.mono interior_subset
  rw [fderivWithin_directional hu hz d e, fderivWithin_directional hu hz e d]
  exact hconv.second_derivative_within_at_symmetric hne hfirst hz hsecond e d

/-- A constant directional derivative can move from the inside of a word to the
outside, including at the edge of the profile domain. -/
theorem directionalWordWithin_fderivWithin_profile {a : ℝ} {u : ProfilePoint → ℝ}
    (hu : ContDiffOn ℝ ∞ u (profileDomain a)) {n : ℕ} (w : Fin n → ProfilePoint)
    (d : ProfilePoint) :
    EqOn (directionalWordWithin (profileDomain a)
        (fun z ↦ fderivWithin ℝ u (profileDomain a) z d) n w)
      (fun z ↦ fderivWithin ℝ (directionalWordWithin (profileDomain a) u n w)
        (profileDomain a) z d) (profileDomain a) := by
  induction n with
  | zero => exact fun _ _ ↦ rfl
  | succ n ih =>
    intro z hz
    change fderivWithin ℝ (directionalWordWithin (profileDomain a)
      (fun x ↦ fderivWithin ℝ u (profileDomain a) x d) n (Fin.tail w)) (profileDomain a) z
        (w 0) = _
    rw [fderivWithin_congr' (ih (Fin.tail w)) hz]
    exact directional_comm (contDiffOn_directionalWordWithin_profile hu (Fin.tail w)) hz d (w 0)

/-- A constant directional derivative commutes with the damped operator. -/
theorem dampedOperatorWithin_fderivWithin {a : ℝ} (b : ℝ) (v : ℝ × ℝ)
    {u : ProfilePoint → ℝ} (hu : ContDiffOn ℝ ∞ u (profileDomain a)) (d : ProfilePoint) :
    EqOn (dampedOperatorWithin a b v (fun z ↦ fderivWithin ℝ u (profileDomain a) z d))
      (fun z ↦ fderivWithin ℝ (dampedOperatorWithin a b v u) (profileDomain a) z d)
      (profileDomain a) := by
  intro z hz
  have hs := uniqueDiffOn_profile_domain a z hz
  have hdu := hu.differentiableOn (by simp) z hz
  have hc := (contDiffOn_directional hu (1, v)).differentiableOn (by simp) z hz
  change _ = fderivWithin ℝ
    (fun x ↦ fderivWithin ℝ u (profileDomain a) x (1, v) + b * u x) (profileDomain a) z d
  rw [fderivWithin_fun_add hs hc (hdu.const_mul b), fderivWithin_const_mul hs hdu b]
  change fderivWithin ℝ (fun x ↦ fderivWithin ℝ u (profileDomain a) x d) (profileDomain a) z
      (1, v) + b * fderivWithin ℝ u (profileDomain a) z d =
    fderivWithin ℝ (fun x ↦ fderivWithin ℝ u (profileDomain a) x (1, v)) (profileDomain a) z
      d + b * fderivWithin ℝ u (profileDomain a) z d
  rw [directional_comm hu hz d (1, v)]

private theorem directionalWordWithin_congr {s : Set ProfilePoint} {u f : ProfilePoint → ℝ}
    (h : EqOn u f s) {n : ℕ} (w : Fin n → ProfilePoint) :
    EqOn (directionalWordWithin s u n w) (directionalWordWithin s f n w) s := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro z hz
    change fderivWithin ℝ (directionalWordWithin s u n (Fin.tail w)) s z (w 0) =
      fderivWithin ℝ (directionalWordWithin s f n (Fin.tail w)) s z (w 0)
    rw [fderivWithin_congr' (ih (Fin.tail w)) hz]

/-- Every constant-direction word commutes with the damped operator on the closed
profile domain. -/
theorem dampedOperatorWithin_directionalWordWithin {a : ℝ} (b : ℝ) (v : ℝ × ℝ)
    {u : ProfilePoint → ℝ} (hu : ContDiffOn ℝ ∞ u (profileDomain a))
    {n : ℕ} (w : Fin n → ProfilePoint) :
    EqOn (dampedOperatorWithin a b v (directionalWordWithin (profileDomain a) u n w))
      (directionalWordWithin (profileDomain a) (dampedOperatorWithin a b v u) n w)
      (profileDomain a) := by
  induction n with
  | zero => exact fun _ _ ↦ rfl
  | succ n ih =>
    intro z hz
    have h := dampedOperatorWithin_fderivWithin b v
      (contDiffOn_directionalWordWithin_profile hu (Fin.tail w)) (w 0) hz
    change _ = fderivWithin ℝ
      (directionalWordWithin (profileDomain a) (dampedOperatorWithin a b v u) n (Fin.tail w))
      (profileDomain a) z (w 0)
    exact h.trans (congrArg (fun L : ProfilePoint →L[ℝ] ℝ ↦ L (w 0))
      (fderivWithin_congr' (ih (Fin.tail w)) hz))

/-- The damped integral solves the within transport equation throughout the
closed half-space. -/
theorem dampedOperatorWithin_dampedTransport {a κ₀ : ℝ} (h₀ : a ≤ κ₀)
    (b : ℝ) (v : ℝ × ℝ) {f : ProfilePoint → ℝ}
    (hf : ContDiffOn ℝ ∞ f (profileDomain a)) :
    EqOn (dampedOperatorWithin a b v (dampedTransport b κ₀ v f)) f (profileDomain a) := by
  intro z hz
  rw [dampedOperatorWithin, fderivWithin_dampedTransport h₀ b v hf hz, sub_add_cancel]

/-- Each within directional word of the integral solves the same transport
equation with the corresponding derivative of the forcing. -/
theorem dampedOperatorWithin_directionalWordWithin_dampedTransport {a κ₀ : ℝ} (h₀ : a ≤ κ₀)
    (b : ℝ) (v : ℝ × ℝ) {f : ProfilePoint → ℝ}
    (hf : ContDiffOn ℝ ∞ f (profileDomain a)) {n : ℕ} (w : Fin n → ProfilePoint) :
    EqOn (dampedOperatorWithin a b v
        (directionalWordWithin (profileDomain a) (dampedTransport b κ₀ v f) n w))
      (directionalWordWithin (profileDomain a) f n w) (profileDomain a) :=
  (dampedOperatorWithin_directionalWordWithin b v (contDiffOn_dampedTransport h₀ b v hf) w).trans
    (directionalWordWithin_congr (dampedOperatorWithin_dampedTransport h₀ b v hf) w)

private theorem time_derivative_of_dampedOperatorWithin {a b : ℝ} {v : ℝ × ℝ}
    {u : ProfilePoint → ℝ} {z : ProfilePoint} {g : ℝ} (h : dampedOperatorWithin a b v u z = g) :
    fderivWithin ℝ u (profileDomain a) z (1, 0) =
      g - spatialDirectionalDerivWithin a v u z - b * u z := by
  have hd : ((1, v) : ProfilePoint) = (1, 0) + (0, v) := by simp [Prod.mk_add_mk]
  rw [dampedOperatorWithin, hd, map_add] at h
  unfold spatialDirectionalDerivWithin
  linarith only [h]

/-- Prepending the time direction gives the exact within recurrence, with the
same derivative order on the spatial term and one fewer derivative on the
forcing and damping terms. The formula also holds on the initial slice. -/
theorem directionalWordWithin_time_cons_dampedTransport {a κ₀ : ℝ} (h₀ : a ≤ κ₀)
    (b : ℝ) (v : ℝ × ℝ) {f : ProfilePoint → ℝ}
    (hf : ContDiffOn ℝ ∞ f (profileDomain a)) {n : ℕ} (w : Fin n → ProfilePoint)
    {z : ProfilePoint} (hz : z ∈ profileDomain a) :
    directionalWordWithin (profileDomain a) (dampedTransport b κ₀ v f) (n + 1)
        (Fin.cons (1, 0) w) z =
      directionalWordWithin (profileDomain a) f n w z -
        spatialDirectionalDerivWithin a v
          (directionalWordWithin (profileDomain a) (dampedTransport b κ₀ v f) n w) z -
        b * directionalWordWithin (profileDomain a) (dampedTransport b κ₀ v f) n w z := by
  simpa only [directionalWordWithin, Fin.cons_zero, Fin.tail_cons] using
    time_derivative_of_dampedOperatorWithin
      (dampedOperatorWithin_directionalWordWithin_dampedTransport h₀ b v hf w hz)

private theorem directionalWordWithin_eq_spatial_list {a : ℝ} {u : ProfilePoint → ℝ}
    {n : ℕ} (w : Fin n → ProfilePoint) (hw : ∀ i, (w i).1 = 0) :
    directionalWordWithin (profileDomain a) u n w =
      iteratedSpatialDirectionalDerivWithin a (List.ofFn (fun i ↦ (w i).2)) u := by
  induction n with
  | zero => rw [List.ofFn_zero]; rfl
  | succ n ih =>
    rw [List.ofFn_succ, directionalWordWithin, ih (Fin.tail w) (fun i ↦ hw i.succ)]
    have heq : w 0 = (0, (w 0).2) := Prod.ext (hw 0) rfl
    simp only [iteratedSpatialDirectionalDerivWithin, List.foldr_cons, Fin.tail]
    rw [heq]
    rfl

/-- A word of purely spatial directions passes through the integral on the
closed half-space. -/
theorem directionalWordWithin_spatial_dampedTransport {a κ₀ : ℝ} (h₀ : a ≤ κ₀)
    (b : ℝ) (v : ℝ × ℝ) {f : ProfilePoint → ℝ}
    (hf : ContDiffOn ℝ ∞ f (profileDomain a)) {n : ℕ} (w : Fin n → ProfilePoint)
    (hw : ∀ i, (w i).1 = 0) :
    EqOn (directionalWordWithin (profileDomain a) (dampedTransport b κ₀ v f) n w)
      (dampedTransport b κ₀ v (directionalWordWithin (profileDomain a) f n w))
      (profileDomain a) := by
  simp only [directionalWordWithin_eq_spatial_list w hw]
  exact iteratedSpatialDirectionalDerivWithin_dampedTransport h₀ b v _ hf

private theorem profileCoordinateVector_fst_eq_zero {j : Fin 3} (hj : j ≠ 0) :
    (profileCoordinateVector j).1 = 0 := by
  fin_cases j
  · exact False.elim (hj rfl)
  · rfl
  · rfl

/-- A coordinate word with no time letters passes through the integral on the
closed half-space. -/
theorem coordinateWordWithin_spatial_dampedTransport {a κ₀ : ℝ} (h₀ : a ≤ κ₀)
    (b : ℝ) (v : ℝ × ℝ) {f : ProfilePoint → ℝ}
    (hf : ContDiffOn ℝ ∞ f (profileDomain a)) {n : ℕ} (w : ProfileCoordinateWord n)
    (hw : ∀ i, w i ≠ 0) :
    EqOn (coordinateWordWithin (profileDomain a) (dampedTransport b κ₀ v f) w)
      (dampedTransport b κ₀ v (coordinateWordWithin (profileDomain a) f w))
      (profileDomain a) :=
  directionalWordWithin_spatial_dampedTransport h₀ b v hf _
    (fun i ↦ profileCoordinateVector_fst_eq_zero (hw i))

/-- All purely spatial words of the zero-data solution vanish at the initial time. -/
theorem directionalWordWithin_spatial_dampedTransport_initial {a κ₀ : ℝ} (h₀ : a ≤ κ₀)
    (b : ℝ) (v : ℝ × ℝ) {f : ProfilePoint → ℝ}
    (hf : ContDiffOn ℝ ∞ f (profileDomain a)) {n : ℕ} (w : Fin n → ProfilePoint)
    (hw : ∀ i, (w i).1 = 0) (y : ℝ × ℝ) :
    directionalWordWithin (profileDomain a) (dampedTransport b κ₀ v f) n w (κ₀, y) = 0 :=
  (directionalWordWithin_spatial_dampedTransport h₀ b v hf w hw
    (show (κ₀, y) ∈ profileDomain a from ⟨h₀, mem_univ y⟩)).trans
      (dampedTransport_initial _ _ _ _ y)

/-- At the initial time, one time derivative of a purely spatial solution word
is the corresponding spatial word of the forcing. -/
theorem directionalWordWithin_time_cons_dampedTransport_initial {a κ₀ : ℝ} (h₀ : a ≤ κ₀)
    (b : ℝ) (v : ℝ × ℝ) {f : ProfilePoint → ℝ}
    (hf : ContDiffOn ℝ ∞ f (profileDomain a)) {n : ℕ} (w : Fin n → ProfilePoint)
    (hw : ∀ i, (w i).1 = 0) (y : ℝ × ℝ) :
    directionalWordWithin (profileDomain a) (dampedTransport b κ₀ v f) (n + 1)
        (Fin.cons (1, 0) w) (κ₀, y) =
      directionalWordWithin (profileDomain a) f n w (κ₀, y) := by
  have hspace := directionalWordWithin_spatial_dampedTransport_initial h₀ b v hf
    (Fin.cons (0, v) w) (Fin.cases (by rfl) (fun i ↦ by simpa only [Fin.cons_succ] using hw i)) y
  have hspace' : spatialDirectionalDerivWithin a v
      (directionalWordWithin (profileDomain a) (dampedTransport b κ₀ v f) n w) (κ₀, y) = 0 := by
    simpa only [directionalWordWithin, Fin.cons_zero, Fin.tail_cons, spatialDirectionalDerivWithin]
      using hspace
  rw [directionalWordWithin_time_cons_dampedTransport h₀ b v hf w (show (κ₀, y) ∈ profileDomain a from ⟨h₀, mem_univ y⟩),
    hspace', directionalWordWithin_spatial_dampedTransport_initial h₀ b v hf w hw y,
    mul_zero, sub_zero, sub_zero]

private theorem coordinateWordWithin_succ {s : Set ProfilePoint} {u : ProfilePoint → ℝ}
    {n : ℕ} (w : ProfileCoordinateWord (n + 1)) (z : ProfilePoint) :
    coordinateWordWithin s u w z =
      fderivWithin ℝ (coordinateWordWithin s u (Fin.tail w)) s z
        (profileCoordinateVector (w 0)) := rfl

private theorem coordinateWordWithin_cons {s : Set ProfilePoint} {u : ProfilePoint → ℝ}
    {n : ℕ} (i : Fin 3) (w : ProfileCoordinateWord n) (z : ProfilePoint) :
    coordinateWordWithin s u (Fin.cons i w) z =
      fderivWithin ℝ (coordinateWordWithin s u w) s z (profileCoordinateVector i) := by
  rw [coordinateWordWithin_succ, Fin.cons_zero, Fin.tail_cons]

private theorem coordinateWordWithin_derivative {a : ℝ} {u : ProfilePoint → ℝ}
    (hu : ContDiffOn ℝ ∞ u (profileDomain a)) {z : ProfilePoint} (hz : z ∈ profileDomain a)
    {n : ℕ} (w : ProfileCoordinateWord n) (i : Fin 3) :
    coordinateWordWithin (profileDomain a)
        (fun x ↦ fderivWithin ℝ u (profileDomain a) x (profileCoordinateVector i)) w z =
      coordinateWordWithin (profileDomain a) u (Fin.cons i w) z :=
  (directionalWordWithin_fderivWithin_profile hu (fun j ↦ profileCoordinateVector (w j))
    (profileCoordinateVector i) hz).trans (coordinateWordWithin_cons i w z).symm

private theorem spatialDirectionalDerivWithin_eq_coordinate_cons {a : ℝ} {u : ProfilePoint → ℝ}
    (v : ℝ × ℝ) {n : ℕ} (w : ProfileCoordinateWord n) (z : ProfilePoint) :
    spatialDirectionalDerivWithin a v (coordinateWordWithin (profileDomain a) u w) z =
      v.1 * coordinateWordWithin (profileDomain a) u (Fin.cons 1 w) z +
      v.2 * coordinateWordWithin (profileDomain a) u (Fin.cons 2 w) z := by
  have hv : ((0, v) : ProfilePoint) =
      v.1 • profileCoordinateVector 1 + v.2 • profileCoordinateVector 2 := by
    rcases v with ⟨v₁, v₂⟩
    change ((0, v₁, v₂) : ProfilePoint) = v₁ • (0, 1, 0) + v₂ • (0, 0, 1)
    simp [Prod.smul_mk, Prod.mk_add_mk]
  simp only [spatialDirectionalDerivWithin, coordinateWordWithin_cons, hv, map_add, map_smul,
    smul_eq_mul]

private theorem coordinateWordWithin_time_cons_of_dampedOperatorWithin {a b : ℝ} {v : ℝ × ℝ}
    {u f : ProfilePoint → ℝ} (hu : ContDiffOn ℝ ∞ u (profileDomain a))
    (h : EqOn (dampedOperatorWithin a b v u) f (profileDomain a))
    {n : ℕ} (w : ProfileCoordinateWord n) {z : ProfilePoint} (hz : z ∈ profileDomain a) :
    coordinateWordWithin (profileDomain a) u (Fin.cons 0 w) z =
      coordinateWordWithin (profileDomain a) f w z -
        (v.1 * coordinateWordWithin (profileDomain a) u (Fin.cons 1 w) z +
         v.2 * coordinateWordWithin (profileDomain a) u (Fin.cons 2 w) z) -
        b * coordinateWordWithin (profileDomain a) u w z := by
  have heq : EqOn (dampedOperatorWithin a b v (coordinateWordWithin (profileDomain a) u w))
      (coordinateWordWithin (profileDomain a) f w) (profileDomain a) :=
    (dampedOperatorWithin_directionalWordWithin b v hu
    (fun i ↦ profileCoordinateVector (w i))).trans
    (directionalWordWithin_congr h _)
  have ht := time_derivative_of_dampedOperatorWithin (heq hz)
  rw [coordinateWordWithin_cons]
  change fderivWithin ℝ (coordinateWordWithin (profileDomain a) u w) (profileDomain a) z (1, 0) = _
  exact ht.trans (by rw [spatialDirectionalDerivWithin_eq_coordinate_cons])

/-- The coordinate recurrence after prepending a time derivative, with the
velocity derivative expanded in the two spatial coordinates. -/
theorem coordinateWordWithin_time_cons_dampedTransport {a κ₀ : ℝ} (h₀ : a ≤ κ₀)
    (b : ℝ) (v : ℝ × ℝ) {f : ProfilePoint → ℝ}
    (hf : ContDiffOn ℝ ∞ f (profileDomain a)) {n : ℕ} (w : ProfileCoordinateWord n)
    {z : ProfilePoint} (hz : z ∈ profileDomain a) :
    coordinateWordWithin (profileDomain a) (dampedTransport b κ₀ v f) (Fin.cons 0 w) z =
      coordinateWordWithin (profileDomain a) f w z -
        (v.1 * coordinateWordWithin (profileDomain a) (dampedTransport b κ₀ v f) (Fin.cons 1 w) z +
         v.2 * coordinateWordWithin (profileDomain a) (dampedTransport b κ₀ v f) (Fin.cons 2 w) z) -
        b * coordinateWordWithin (profileDomain a) (dampedTransport b κ₀ v f) w z :=
  coordinateWordWithin_time_cons_of_dampedOperatorWithin (contDiffOn_dampedTransport h₀ b v hf)
    (dampedOperatorWithin_dampedTransport h₀ b v hf) w hz

/-- At a point of the closed profile domain, a common weighted bound for the
purely spatial solution words through order n and the forcing words below
order n controls every order-n coordinate word. -/
theorem mul_abs_coordinateWordWithin_le_of_spatial_of_dampedOperatorWithin
    {a b : ℝ} {v : ℝ × ℝ} {u f : ProfilePoint → ℝ}
    (hu : ContDiffOn ℝ ∞ u (profileDomain a)) (hf : ContDiffOn ℝ ∞ f (profileDomain a))
    (h : EqOn (dampedOperatorWithin a b v u) f (profileDomain a))
    {z : ProfilePoint} (hz : z ∈ profileDomain a) {W M : ℝ} (hW : 0 ≤ W) (hM : 0 ≤ M)
    {n : ℕ}
    (hsp : ∀ k ≤ n, ∀ w : ProfileCoordinateWord k, (∀ i, w i ≠ 0) →
      W * |coordinateWordWithin (profileDomain a) u w z| ≤ M)
    (hforce : ∀ k < n, ∀ w : ProfileCoordinateWord k,
      W * |coordinateWordWithin (profileDomain a) f w z| ≤ M)
    (w : ProfileCoordinateWord n) :
    W * |coordinateWordWithin (profileDomain a) u w z| ≤ (1 + |b| + 2 * ‖v‖)^n * M := by
  let K := 1 + |b| + 2 * ‖v‖
  have hK : 1 ≤ K := by dsimp [K]; linarith only [abs_nonneg b, norm_nonneg v]
  change _ ≤ K^n * M
  induction n generalizing u f with
  | zero =>
    simpa only [pow_zero, one_mul] using hsp 0 le_rfl w (fun i ↦ Fin.elim0 i)
  | succ n ih =>
    have hbase : M ≤ K^n * M := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ hK (n := n)) hM
    have hstep : K^n * M ≤ K^(n + 1) * M := by
      rw [pow_succ', mul_assoc]
      exact le_mul_of_one_le_left (le_trans hM hbase) hK
    have hnonzero (i : Fin 3) (hi : i ≠ 0) (w' : ProfileCoordinateWord n) :
        W * |coordinateWordWithin (profileDomain a) u (Fin.cons i w') z| ≤ K^n * M := by
      let du x := fderivWithin ℝ u (profileDomain a) x (profileCoordinateVector i)
      let df x := fderivWithin ℝ f (profileDomain a) x (profileCoordinateVector i)
      have heq : EqOn (dampedOperatorWithin a b v du) df (profileDomain a) :=
        (dampedOperatorWithin_fderivWithin b v hu _).trans
          (fun _ hx ↦ congrArg (fun L : ProfilePoint →L[ℝ] ℝ ↦ L (profileCoordinateVector i))
            (fderivWithin_congr' h hx))
      rw [← coordinateWordWithin_derivative hu hz w' i]
      apply ih (contDiffOn_directional hu _) (contDiffOn_directional hf _) heq
      · intro k hk r hr
        change W * |coordinateWordWithin (profileDomain a) du r z| ≤ M
        rw [coordinateWordWithin_derivative hu hz r i]
        exact hsp (k + 1) (Nat.succ_le_succ hk) (Fin.cons i r)
          (Fin.cases (by simpa only [Fin.cons_zero] using hi)
            (fun j ↦ by simpa only [Fin.cons_succ] using hr j))
      · intro k hk r
        change W * |coordinateWordWithin (profileDomain a) df r z| ≤ M
        rw [coordinateWordWithin_derivative hf hz r i]
        exact hforce (k + 1) (Nat.succ_lt_succ hk) _
    obtain ⟨i, w', rfl⟩ := Fin.exists_cons w
    by_cases hi : i = 0
    · subst i
      have htail := ih hu hf h (fun k hk ↦ hsp k (Nat.le.step hk))
        (fun k hk ↦ hforce k (Nat.lt_succ_of_lt hk)) w'
      have hx := hnonzero 1 (by decide) w'
      have hy := hnonzero 2 (by decide) w'
      have hg := (hforce n (Nat.lt_succ_self n) w').trans hbase
      rw [coordinateWordWithin_time_cons_of_dampedOperatorWithin hu h w' hz]
      let F := coordinateWordWithin (profileDomain a) f w' z
      let U := coordinateWordWithin (profileDomain a) u w' z
      let X := coordinateWordWithin (profileDomain a) u (Fin.cons 1 w') z
      let Y := coordinateWordWithin (profileDomain a) u (Fin.cons 2 w') z
      change W * |F - (v.1 * X + v.2 * Y) - b * U| ≤ K^(n + 1) * M
      have hspatial : W * |v.1 * X + v.2 * Y| ≤ (2 * ‖v‖) * (K^n * M) := by
        calc
          _ ≤ W * (|v.1 * X| + |v.2 * Y|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) hW
          _ = |v.1| * (W * |X|) + |v.2| * (W * |Y|) := by rw [abs_mul, abs_mul]; ring
          _ ≤ ‖v‖ * (K^n * M) + ‖v‖ * (K^n * M) := by
            apply add_le_add
            · exact mul_le_mul (by simpa only [Real.norm_eq_abs] using norm_fst_le v)
                hx (mul_nonneg hW (abs_nonneg X)) (norm_nonneg v)
            · exact mul_le_mul (by simpa only [Real.norm_eq_abs] using norm_snd_le v)
                hy (mul_nonneg hW (abs_nonneg Y)) (norm_nonneg v)
          _ = _ := by ring
      calc
        _ ≤ W * (|F| + |v.1 * X + v.2 * Y| + |b * U|) :=
          mul_le_mul_of_nonneg_left
            ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)) hW
        _ = W * |F| + W * |v.1 * X + v.2 * Y| + |b| * (W * |U|) := by
          rw [abs_mul]
          ring
        _ ≤ K^n * M + (2 * ‖v‖) * (K^n * M) + |b| * (K^n * M) :=
          add_le_add (add_le_add hg hspatial) (mul_le_mul_of_nonneg_left htail (abs_nonneg b))
        _ = _ := by rw [pow_succ']; dsimp [K]; ring
    · exact (hnonzero i hi w').trans hstep

/-- A common pointwise weighted bound on the purely spatial solution words and
the lower-order forcing words bounds every coordinate word of the damped integral.
The explicit polynomial loss is uniform up to and including the initial slice. -/
theorem mul_abs_coordinateWordWithin_dampedTransport_le {a κ₀ : ℝ} (h₀ : a ≤ κ₀)
    (b : ℝ) (v : ℝ × ℝ) {f : ProfilePoint → ℝ}
    (hf : ContDiffOn ℝ ∞ f (profileDomain a)) {z : ProfilePoint} (hz : z ∈ profileDomain a)
    {W M : ℝ} (hW : 0 ≤ W) (hM : 0 ≤ M) {n : ℕ}
    (hsp : ∀ k ≤ n, ∀ w : ProfileCoordinateWord k, (∀ i, w i ≠ 0) →
      W * |dampedTransport b κ₀ v (coordinateWordWithin (profileDomain a) f w) z| ≤ M)
    (hforce : ∀ k < n, ∀ w : ProfileCoordinateWord k,
      W * |coordinateWordWithin (profileDomain a) f w z| ≤ M)
    (w : ProfileCoordinateWord n) :
    W * |coordinateWordWithin (profileDomain a) (dampedTransport b κ₀ v f) w z| ≤
      (1 + |b| + 2 * ‖v‖)^n * M := by
  apply mul_abs_coordinateWordWithin_le_of_spatial_of_dampedOperatorWithin
    (contDiffOn_dampedTransport h₀ b v hf) hf (dampedOperatorWithin_dampedTransport h₀ b v hf)
    hz hW hM _ hforce w
  intro k hk r hr
  rw [coordinateWordWithin_spatial_dampedTransport h₀ b v hf r hr hz]
  exact hsp k hk r hr

/-- Purely spatial solution bounds and lower-order forcing bounds control the
weighted within Fréchet jet, with the additional coordinate expansion factor. -/
theorem mul_norm_iteratedFDerivWithin_dampedTransport_le {a κ₀ : ℝ} (h₀ : a ≤ κ₀)
    (b : ℝ) (v : ℝ × ℝ) {f : ProfilePoint → ℝ}
    (hf : ContDiffOn ℝ ∞ f (profileDomain a)) {z : ProfilePoint} (hz : z ∈ profileDomain a)
    {W M : ℝ} (hW : 0 ≤ W) (hM : 0 ≤ M) {n : ℕ}
    (hsp : ∀ k ≤ n, ∀ w : ProfileCoordinateWord k, (∀ i, w i ≠ 0) →
      W * |dampedTransport b κ₀ v (coordinateWordWithin (profileDomain a) f w) z| ≤ M)
    (hforce : ∀ k < n, ∀ w : ProfileCoordinateWord k,
      W * |coordinateWordWithin (profileDomain a) f w z| ≤ M) :
    W * ‖iteratedFDerivWithin ℝ n (dampedTransport b κ₀ v f) (profileDomain a) z‖ ≤
      (3 : ℝ)^n * ((1 + |b| + 2 * ‖v‖)^n * M) := by
  apply mul_norm_iteratedFDerivWithin_le_three_pow_mul_of_coordinate_word_bounds
    (contDiffOn_dampedTransport h₀ b v hf) hz hW
  intro w
  rw [Real.norm_eq_abs]
  exact mul_abs_coordinateWordWithin_dampedTransport_le h₀ b v hf hz hW hM hsp hforce w

end NLW
