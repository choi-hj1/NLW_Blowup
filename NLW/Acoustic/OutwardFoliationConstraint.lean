module

public import NLW.Acoustic.OutwardFoliationCartesian

import all NLW.Acoustic.OutwardFoliationCartesian
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The first order acoustic system and its constraints

Section 6.2, (6.6) and (6.3). A second order equation `∑ a_ij D_i D_j h + ∑ b_i D_i h + c h = g` is
written as a symmetric first order system for `h` and the four functions `P_i` which stand for `D_i
h`. The multiplier is the vector `Z = -a n` of the radial conormal `n`, so the mass is positive as
soon as the radial spheres are spacelike. The system implies the scalar equation and a transport
equation along `Z` for the errors `P_i - D_i h`. A maximum principle on the outward shells shows
that errors which vanish on the initial sphere vanish identically.
-/

public section

noncomputable section

open Filter Function Set
open scoped ContDiff InnerProductSpace Matrix Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ

section Algebra

/-- The coefficient matrix of the derivative `D_l` in the first order system.
The second row and column carry no information and only fill six components. -/
private def outwardFoliationFlux (a : Fin 4 → Fin 4 → ℝ) (Z : Fin 4 → ℝ) (l : Fin 4) : Mat :=
  Matrix.vecCons (Matrix.vecCons (Z l) 0)
    (Matrix.vecCons (Matrix.vecCons 0 (Matrix.vecCons (Z l) 0)) fun μ ↦
      Matrix.vecCons 0 (Matrix.vecCons 0 fun ν ↦
        -(Z μ * a l ν + Z ν * a μ l - Z l * a μ ν)))

/-- The zeroth order coefficients of the first order system. -/
private def outwardFoliationLower (Z b : Fin 4 → ℝ) (c : ℝ) : Mat :=
  Matrix.vecCons (Matrix.vecCons 0 (Matrix.vecCons 0 Z))
    (Matrix.vecCons 0 fun μ ↦ Matrix.vecCons (Z μ * c) (Matrix.vecCons 0 fun ν ↦ Z μ * b ν))

/-- The source of the first order system. -/
private def outwardFoliationSource (Z : Fin 4 → ℝ) (g : ℝ) : Vec :=
  Matrix.vecCons 0 (Matrix.vecCons 0 fun μ ↦ -(Z μ * g))

variable (a : Fin 4 → Fin 4 → ℝ) (Z b : Fin 4 → ℝ) (c g : ℝ)

private theorem outwardFoliationFlux_mulVec_zero (l : Fin 4) (v : Vec) :
    (Matrix.of (outwardFoliationFlux a Z l) *ᵥ v) 0 = Z l * v 0 := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  simp [outwardFoliationFlux]

private theorem outwardFoliationFlux_mulVec_one (l : Fin 4) (v : Vec) :
    (Matrix.of (outwardFoliationFlux a Z l) *ᵥ v) 1 = Z l * v 1 := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [outwardFoliationFlux]

private theorem outwardFoliationFlux_mulVec_succ (l μ : Fin 4) (v : Vec) :
    (Matrix.of (outwardFoliationFlux a Z l) *ᵥ v) μ.succ.succ =
      ∑ ν : Fin 4, -(Z μ * a l ν + Z ν * a μ l - Z l * a μ ν) * v ν.succ.succ := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Matrix.of_apply, outwardFoliationFlux, Matrix.cons_val_succ, Matrix.cons_val_zero,
    zero_mul, zero_add]

private theorem outwardFoliationLower_mulVec_zero (v : Vec) :
    (Matrix.of (outwardFoliationLower Z b c) *ᵥ v) 0 = ∑ ν : Fin 4, Z ν * v ν.succ.succ := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Matrix.of_apply, outwardFoliationLower, Matrix.cons_val_succ, Matrix.cons_val_zero,
    zero_mul, zero_add]

private theorem outwardFoliationLower_mulVec_succ (μ : Fin 4) (v : Vec) :
    (Matrix.of (outwardFoliationLower Z b c) *ᵥ v) μ.succ.succ =
      Z μ * (c * v 0 + ∑ ν : Fin 4, b ν * v ν.succ.succ) := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Matrix.of_apply, outwardFoliationLower, Matrix.cons_val_succ, Matrix.cons_val_zero,
    zero_mul, zero_add, mul_add, Finset.mul_sum, mul_assoc]

private theorem outwardFoliationFlux_isSymm (ha : ∀ i j, a i j = a j i) (l : Fin 4) :
    (Matrix.of (outwardFoliationFlux a Z l)).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  refine Fin.cases ?_ (Fin.cases ?_ fun μ ↦ ?_) i <;>
    refine Fin.cases ?_ (Fin.cases ?_ fun ν ↦ ?_) j <;>
      simp only [Matrix.of_apply, outwardFoliationFlux, Matrix.cons_val_succ, Matrix.cons_val_zero,
        Pi.zero_apply]
  rw [ha l μ, ha ν l, ha ν μ]
  ring

private theorem outwardFoliation_sum_six (f : Fin 6 → ℝ) :
    ∑ i, f i = f 0 + f 1 + ∑ l : Fin 4, f l.succ.succ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]
  rfl

/-- The mass of the first order system on the conormal `n`. -/
private theorem outwardFoliation_mass_eq (n : Fin 4 → ℝ)
    (hZ : ∀ μ, Z μ = -∑ ν, a μ ν * n ν) (ha : ∀ i j, a i j = a j i) (v : Vec) :
    v ⬝ᵥ (Matrix.of (∑ l, n l • outwardFoliationFlux a Z l) *ᵥ v) =
      (-∑ i, ∑ j, a i j * n i * n j) * (v 0 ^ 2 + v 1 ^ 2) +
        (2 * (∑ i, ∑ j, a i j * n i * v j.succ.succ) ^ 2 -
          (∑ i, ∑ j, a i j * n i * n j) *
            ∑ i, ∑ j, a i j * v i.succ.succ * v j.succ.succ) := by
  have h₀ : (Matrix.of (∑ l, n l • outwardFoliationFlux a Z l) *ᵥ v) 0 =
      (∑ l, n l * Z l) * v 0 := by
    rw [outwardFoliation_mulVec_sum, Finset.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Pi.smul_apply, outwardFoliationFlux_mulVec_zero, smul_eq_mul, mul_assoc]
  have h₁ : (Matrix.of (∑ l, n l • outwardFoliationFlux a Z l) *ᵥ v) 1 =
      (∑ l, n l * Z l) * v 1 := by
    rw [outwardFoliation_mulVec_sum, Finset.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Pi.smul_apply, outwardFoliationFlux_mulVec_one, smul_eq_mul, mul_assoc]
  have h₂ (μ : Fin 4) : (Matrix.of (∑ l, n l • outwardFoliationFlux a Z l) *ᵥ v) μ.succ.succ =
      ∑ l, n l * ∑ ν : Fin 4, -(Z μ * a l ν + Z ν * a μ l - Z l * a μ ν) * v ν.succ.succ := by
    rw [outwardFoliation_mulVec_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Pi.smul_apply, outwardFoliationFlux_mulVec_succ, smul_eq_mul]
  have hnZ : ∑ l, n l * Z l = -∑ i, ∑ j, a i j * n i * n j := by
    simp only [hZ, Fin.sum_univ_four]
    ring
  have hZv : ∑ l, Z l * v l.succ.succ = -∑ i, ∑ j, a i j * n i * v j.succ.succ := by
    simp only [hZ, Fin.sum_univ_four, ha 1 0, ha 2 0, ha 3 0, ha 2 1, ha 3 1, ha 3 2]
    ring
  rw [dotProduct, outwardFoliation_sum_six, h₀, h₁]
  simp only [h₂]
  generalize hw : (fun l : Fin 4 ↦ v l.succ.succ) = w at *
  have hw' (l : Fin 4) : v l.succ.succ = w l := congrFun hw l
  simp only [hw'] at hZv ⊢
  have key : ∑ μ, w μ * ∑ l, n l * ∑ ν, -(Z μ * a l ν + Z ν * a μ l - Z l * a μ ν) * w ν =
      -((∑ l, Z l * w l) * (∑ i, ∑ j, a i j * n i * w j)) -
        (∑ l, Z l * w l) * (∑ i, ∑ j, a j i * n i * w j) +
          (∑ l, n l * Z l) * ∑ i, ∑ j, a i j * w i * w j := by
    simp only [Fin.sum_univ_four]
    ring
  have hsw : ∑ i, ∑ j, a j i * n i * w j = ∑ i, ∑ j, a i j * n i * w j :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [ha j i]
  rw [key, hsw, hZv, hnZ]
  ring

/-- Section 6.2, (6.3): at a point where the conormal `n` is spacelike the first order system
implies the scalar equation and the vanishing of the curl along `Z`. -/
private theorem outwardFoliation_algebraic_constraints {n P : Fin 4 → ℝ} {D : Fin 4 → Fin 4 → ℝ}
    {h : ℝ} (hZ : ∀ μ, Z μ = -∑ ν, a μ ν * n ν)
    (hn : ∑ i, ∑ j, a i j * n i * n j < 0)
    (hpos : ∀ w : Fin 4 → ℝ, w ≠ 0 → 0 < 2 * (∑ i, ∑ j, a i j * n i * w j) ^ 2 -
      (∑ i, ∑ j, a i j * n i * n j) * ∑ i, ∑ j, a i j * w i * w j)
    (hrow : ∀ μ, ∑ l, ∑ ν, -(Z μ * a l ν + Z ν * a μ l - Z l * a μ ν) * D l ν =
      Z μ * (c * h + ∑ ν, b ν * P ν) + -(Z μ * g)) :
    (∑ i, ∑ j, a i j * D i j) + (∑ i, b i * P i) + c * h = g ∧
      ∀ ν, ∑ l, Z l * (D ν l - D l ν) = 0 := by
  set e : ℝ := (∑ i, ∑ j, a i j * D i j) + (∑ i, b i * P i) + c * h - g with he
  let w : Fin 4 → ℝ := fun ν ↦ (∑ l, Z l * (D ν l - D l ν)) - e * n ν
  have haw (μ : Fin 4) : ∑ ν, a μ ν * w ν = 0 := by
    have h₁ : ∑ ν, a μ ν * w ν =
        (∑ ν, a μ ν * ∑ l, Z l * (D ν l - D l ν)) - e * ∑ ν, a μ ν * n ν := by
      simp only [w, Fin.sum_univ_four]
      ring
    have h₂ : ∑ l, ∑ ν, -(Z μ * a l ν + Z ν * a μ l - Z l * a μ ν) * D l ν =
        -(Z μ * ∑ i, ∑ j, a i j * D i j) - ∑ ν, a μ ν * ∑ l, Z l * (D ν l - D l ν) := by
      simp only [Fin.sum_univ_four]
      ring
    have h₃ := hrow μ
    rw [h₂] at h₃
    have h₄ : ∑ ν, a μ ν * n ν = -Z μ := by rw [hZ μ, neg_neg]
    rw [h₁, h₄, he]
    linear_combination -h₃
  have hq (p : Fin 4 → ℝ) : ∑ i, ∑ j, a i j * p i * w j = 0 := by
    have : ∑ i, ∑ j, a i j * p i * w j = ∑ i, p i * ∑ j, a i j * w j :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [this]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [haw, mul_zero]
  have hw : w = 0 := by
    by_contra hw
    have := hpos w hw
    rw [hq n, hq w] at this
    norm_num at this
  have hθ (ν : Fin 4) : ∑ l, Z l * (D ν l - D l ν) = e * n ν := sub_eq_zero.mp (congrFun hw ν)
  have hanti : ∑ ν, Z ν * ∑ l, Z l * (D ν l - D l ν) = 0 := by
    simp only [Fin.sum_univ_four]
    ring
  have hZn : ∑ ν, Z ν * n ν = -∑ i, ∑ j, a i j * n i * n j := by
    simp only [hZ, Fin.sum_univ_four]
    ring
  have he0 : e = 0 := by
    simp only [hθ] at hanti
    have h₁ : ∑ ν, Z ν * (e * n ν) = e * ∑ ν, Z ν * n ν := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ν _ ↦ by ring
    rw [h₁, hZn] at hanti
    exact (mul_eq_zero.mp hanti).resolve_right (by linarith)
  refine ⟨sub_eq_zero.mp (he.symm.trans he0), fun ν ↦ ?_⟩
  rw [hθ, he0, zero_mul]

end Algebra

section Periodic

private theorem outwardFoliation_reduce (z : Slow) : ∃ w : Slow,
    w ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ (univ : Set Space) ∧ w.2 = z.2 ∧
      ∀ {Y : Type} (f : Slow → Y), Periodic f ((1, 0), 0) → Periodic f ((0, 1), 0) → f z = f w := by
  refine ⟨((Int.fract z.1.1, Int.fract z.1.2), z.2),
    ⟨⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩, mem_univ _⟩, rfl, fun {Y} f h₁ h₂ ↦ ?_⟩
  have h : ((Int.fract z.1.1, Int.fract z.1.2), z.2) =
      z - ⌊z.1.1⌋ • (((1, 0), 0) : Slow) - ⌊z.1.2⌋ • (((0, 1), 0) : Slow) := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp
  rw [h, h₂.sub_zsmul_eq, h₁.sub_zsmul_eq]

private theorem outwardFoliation_isCompact_shell (s t : ℝ) :
    IsCompact ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ {y : Space | s ≤ ‖y‖ ∧ ‖y‖ ≤ t}) := by
  refine (isCompact_Icc.prod isCompact_Icc).prod ?_
  refine (isCompact_closedBall (0 : Space) t).of_isClosed_subset ?_ fun y hy ↦ by simpa using hy.2
  exact (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)

private theorem outwardFoliation_eventually_lt {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0)
    (hd : d < 0) : ∀ᶠ s in 𝓝[<] (0 : ℝ), f 0 < f s := by
  have h : Tendsto (slope f 0) (𝓝[<] 0) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope.mp hf).mono_left
      (nhdsWithin_mono _ fun s (hs : s < 0) ↦ hs.ne)
  filter_upwards [h.eventually_lt_const hd, self_mem_nhdsWithin] with s hs hs0
  rw [slope_def_field, sub_zero] at hs
  have hs0' : s < 0 := hs0
  have := (div_neg_iff.mp hs).resolve_right (fun h ↦ absurd h.2 (by linarith))
  linarith [this.1]

/-- Section 6.2, (6.3), propagation of the constraint. A periodic field solving a linear transport
equation along an outward vector on a shell and vanishing up to the inner sphere vanishes. -/
private theorem outwardFoliation_transport_zero {rate : Angles} {C Z : Fin 4 → Slow → ℝ}
    {B : Fin 4 → Fin 4 → Slow → ℝ} {s t A₀ B₀ : ℝ} (hs : 0 < s) (hA₀ : 0 < A₀) (hB₀ : 0 ≤ B₀)
    (hC : ∀ ν, ∀ z : Slow, s ≤ ‖z.2‖ → ‖z.2‖ ≤ t → DifferentiableAt ℝ (C ν) z)
    (hC₁ : ∀ ν, Periodic (C ν) ((1, 0), 0)) (hC₂ : ∀ ν, Periodic (C ν) ((0, 1), 0))
    (hzero : ∀ ν, ∀ z : Slow, ‖z.2‖ ≤ s → C ν z = 0)
    (hA : ∀ z : Slow, s ≤ ‖z.2‖ → ‖z.2‖ ≤ t →
      A₀ ≤ ∑ l, Z l z * outwardFoliationNormal z.2 l)
    (hB : ∀ ν l, ∀ z : Slow, s ≤ ‖z.2‖ → ‖z.2‖ ≤ t → |B ν l z| ≤ B₀)
    (heq : ∀ ν, ∀ z : Slow, s ≤ ‖z.2‖ → ‖z.2‖ ≤ t →
      ∑ l, Z l z * fderiv ℝ (C ν) z (outwardFoliationDirection rate l) = -∑ l, B ν l z * C l z)
    (ν : Fin 4) (z : Slow) (hz : ‖z.2‖ ≤ t) : C ν z = 0 := by
  by_contra hne
  have hzs : s < ‖z.2‖ := by
    by_contra h
    exact hne (hzero ν z (not_lt.mp h))
  let K : ℝ := (8 * B₀ + 1) / A₀
  let W (x : Slow) : ℝ := ∑ ν, C ν x ^ 2
  let Φ (x : Slow) : ℝ := W x * Real.exp (-(K * ‖x.2‖))
  let T : Set Slow := (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ {y : Space | s ≤ ‖y‖ ∧ ‖y‖ ≤ t}
  have hW0 (x : Slow) : 0 ≤ W x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hWc {d : Slow} (h : ∀ ν, Periodic (C ν) d) (hd : d.2 = 0) : Periodic Φ d := fun x ↦ by
    simp only [Φ, W, h _ x, Prod.snd_add, hd, add_zero]
  have hred (x : Slow) (hx₁ : s ≤ ‖x.2‖) (hx₂ : ‖x.2‖ ≤ t) : ∃ w ∈ T, Φ x = Φ w := by
    obtain ⟨w, hw, hwx, h⟩ := outwardFoliation_reduce x
    exact ⟨w, ⟨hw.1, by rw [mem_ofPred_eq, hwx]; exact ⟨hx₁, hx₂⟩⟩,
      h Φ (hWc hC₁ rfl) (hWc hC₂ rfl)⟩
  have hcont : ContinuousOn Φ T := fun x hx ↦ by
    have hd (ν : Fin 4) : ContinuousAt (C ν) x := (hC ν x hx.2.1 hx.2.2).continuousAt
    have h₁ : ContinuousAt W x := tendsto_finsetSum _ fun ν _ ↦ (hd ν).pow 2
    have h₂ : Continuous fun x : Slow ↦ Real.exp (-(K * ‖x.2‖)) := by fun_prop
    exact (h₁.mul h₂.continuousAt).continuousWithinAt
  obtain ⟨w₀, hw₀, hw₀z⟩ := hred z hzs.le hz
  obtain ⟨x, hx, hmax⟩ := (outwardFoliation_isCompact_shell s t).exists_isMaxOn ⟨w₀, hw₀⟩ hcont
  have hΦz : 0 < Φ z := by
    refine mul_pos (lt_of_lt_of_le (by positivity : 0 < C ν z ^ 2) ?_) (Real.exp_pos _)
    exact Finset.single_le_sum (f := fun ν ↦ C ν z ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ν)
  have hΦx : 0 < Φ x := hΦz.trans_le (hw₀z ▸ hmax hw₀)
  have hWx : 0 < W x := pos_of_mul_pos_left hΦx (Real.exp_pos _).le
  have hxs : s < ‖x.2‖ := by
    by_contra h
    have : W x = 0 := Finset.sum_eq_zero fun ν _ ↦ by
      rw [hzero ν x (not_lt.mp h)]
      norm_num
    exact hWx.ne' this
  have hx0 : x.2 ≠ 0 := norm_pos_iff.mp (hs.trans hxs)
  -- the outward curve through the maximum point
  let v : Slow := ∑ l, Z l x • outwardFoliationDirection rate l
  let A : ℝ := ∑ l, Z l x * outwardFoliationNormal x.2 l
  have hAx : A₀ ≤ A := hA x hxs.le hx.2.2
  have hline : HasDerivAt (fun r : ℝ ↦ x + r • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hnorm : HasDerivAt (fun r : ℝ ↦ ‖(x + r • v).2‖) A 0 := by
    have h := outwardFoliation_hasDerivAt_norm hx0 v.2
    have hv : ⟪‖x.2‖⁻¹ • x.2, v.2⟫_ℝ = A := by
      simp only [v, A, Prod.snd_sum, Prod.smul_snd, inner_sum, real_inner_smul_right,
        outwardFoliationDirection, outwardFoliationNormal]
    rwa [hv] at h
  have hCd (ν : Fin 4) : HasDerivAt (fun r : ℝ ↦ C ν (x + r • v)) (-∑ l, B ν l x * C l x) 0 := by
    have h := (hC ν x hxs.le hx.2.2).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
    have hv : fderiv ℝ (C ν) x v = -∑ l, B ν l x * C l x := by
      rw [← heq ν x hxs.le hx.2.2]
      simp only [v, map_sum, map_smul, smul_eq_mul]
    rwa [hv] at h
  have hWd : HasDerivAt (fun r : ℝ ↦ W (x + r • v))
      (∑ ν, 2 * C ν x * -∑ l, B ν l x * C l x) 0 := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun ν _ ↦ (hCd ν).pow 2
    simpa using h
  have hΦd := hWd.mul ((hnorm.const_mul K).neg.exp)
  simp only [Pi.neg_apply, zero_smul, add_zero] at hΦd
  have hbound : ∑ ν, 2 * C ν x * -∑ l, B ν l x * C l x ≤ 8 * B₀ * W x := by
    have h (ν l : Fin 4) : -(2 * C ν x * (B ν l x * C l x)) ≤ B₀ * (C ν x ^ 2 + C l x ^ 2) := by
      have h₁ := abs_le.mp (hB ν l x hxs.le hx.2.2)
      nlinarith [mul_nonneg (sub_nonneg.mpr h₁.2) (sq_nonneg (C ν x - C l x)),
        mul_nonneg (by linarith [h₁.1] : 0 ≤ B₀ + B ν l x) (sq_nonneg (C ν x + C l x))]
    calc ∑ ν, 2 * C ν x * -∑ l, B ν l x * C l x =
          ∑ ν, ∑ l, -(2 * C ν x * (B ν l x * C l x)) := by
          refine Finset.sum_congr rfl fun ν _ ↦ ?_
          rw [mul_neg, Finset.mul_sum, Finset.sum_neg_distrib]
      _ ≤ ∑ ν, ∑ l, B₀ * (C ν x ^ 2 + C l x ^ 2) :=
          Finset.sum_le_sum fun ν _ ↦ Finset.sum_le_sum fun l _ ↦ h ν l
      _ = 8 * B₀ * W x := by
          simp only [W, Fin.sum_univ_four]
          ring
  have hKA : 8 * B₀ + 1 ≤ K * A := by
    have : K * A₀ = 8 * B₀ + 1 := div_mul_cancel₀ _ hA₀.ne'
    have hK : 0 ≤ K := by positivity
    nlinarith
  have hneg : (∑ ν, 2 * C ν x * -∑ l, B ν l x * C l x) * Real.exp (-(K * ‖x.2‖)) +
      W x * (Real.exp (-(K * ‖x.2‖)) * -(K * A)) < 0 := by
    have he := Real.exp_pos (-(K * ‖x.2‖))
    have h₁ : (∑ ν, 2 * C ν x * -∑ l, B ν l x * C l x) - W x * (K * A) < 0 := by nlinarith
    nlinarith
  have hev := outwardFoliation_eventually_lt hΦd hneg
  have hin : ∀ᶠ r in 𝓝[<] (0 : ℝ), ‖(x + r • v).2‖ < ‖x.2‖ := by
    have h := outwardFoliation_eventually_lt hnorm.neg (by linarith : -A < 0)
    filter_upwards [h] with r hr
    simp only [Pi.neg_apply, zero_smul, add_zero] at hr
    linarith
  have hlow : ∀ᶠ r in 𝓝[<] (0 : ℝ), s < ‖(x + r • v).2‖ := by
    refine nhdsWithin_le_nhds (hnorm.continuousAt.eventually_const_lt ?_)
    simpa using hxs
  obtain ⟨r, hr₁, hr₂, hr₃⟩ := (hev.and (hin.and hlow)).exists
  obtain ⟨w, hw, hwe⟩ := hred (x + r • v) hr₃.le (hr₂.le.trans hx.2.2)
  have h₁ : Φ (x + r • v) ≤ Φ x := hwe ▸ hmax hw
  have h₂ : Φ x < Φ (x + r • v) := by simpa [Φ] using hr₁
  exact absurd h₁ (not_le.mpr h₂)

end Periodic

end NLW
