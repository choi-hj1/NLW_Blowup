module

public import NLW.Oscillator.GapDerivative
public import NLW.Oscillator.InstabilityIntervals
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.Matrix.PosDef

import NLW.Oscillator.Gaps
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Oscillator gap forms in the annular coordinates

The normalized Hill vector uses velocity divided by frequency. The inverse diagonal change pulls its
quadratic form back to the annular vector `𝐳` used in Section 9.2. The upper endpoint of each
frequency interval gives a uniform lower bound for the squared norm of the inverse change.
-/

public section

open Set WithLp
open scoped ContDiff Matrix Matrix.Norms.Elementwise

namespace NLW

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

/-- The annular generator in position and unscaled velocity coordinates. -/
@[expose] noncomputable def annularHillGenerator (k v : ℝ) : Mat :=
  !![0, 1; -(k ^ 2 + v), 0]

/-- The inverse of the map that multiplies the normalized velocity by `k`. -/
@[expose] noncomputable def annularHillInvScale (k : ℝ) : Mat :=
  Matrix.diagonal ![1, k⁻¹]

/-- The scalar multiple of the gap form pulled back to the annular coordinates. -/
@[expose] noncomputable def annularGapForm (m k : ℝ) (R : Mat) : Mat :=
  m • gapPullback (annularHillInvScale k) R

/-- The diagonal pullback rescales the two matrix indices separately. -/
theorem annular_gap_form_apply (m k : ℝ) (R : Mat) (i j : Fin 2) :
    annularGapForm m k R i j = m * (![1, k⁻¹] i * R i j * ![1, k⁻¹] j) := by
  simp only [annularGapForm, gapPullback, annularHillInvScale, Matrix.smul_apply,
    smul_eq_mul, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- The forward diagonal change and its inverse multiply to the identity. -/
theorem annular_hill_scale_mul_inv_scale {k : ℝ} (hk : k ≠ 0) :
    Matrix.diagonal ![(1 : ℝ), k] * annularHillInvScale k = 1 := by
  rw [annularHillInvScale, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp [hk]

/-- The inverse diagonal map intertwines the two Hill generators. -/
theorem annular_hill_inv_scale_intertwines {k : ℝ} (hk : k ≠ 0) (v : ℝ) :
    annularHillInvScale k * annularHillGenerator k v =
      scaledHillGenerator k v * annularHillInvScale k := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [annularHillInvScale, annularHillGenerator, scaledHillGenerator,
      Matrix.diagonal_mul, Matrix.mul_diagonal] <;> field_simp [hk]
  ring

/-- The fixed-frequency angular derivative is the same scaled pullback of the
original angular derivative. -/
theorem hasDerivAt_annularGapForm {R : ℝ → Mat} {R' : Mat} {θ m k : ℝ}
    (hR : HasDerivAt R R' θ) :
    HasDerivAt (fun t => annularGapForm m k (R t)) (annularGapForm m k R') θ := by
  have hP : HasDerivAt (fun _ : ℝ => annularHillInvScale k)
      (-(annularHillInvScale k * (0 : Mat))) θ := by
    rw [mul_zero, neg_zero]
    exact hasDerivAt_const θ (annularHillInvScale k)
  have hQ := hasDerivAt_gap_pullback hP hR
  rw [Matrix.transpose_zero, zero_mul, mul_zero, sub_zero, sub_zero] at hQ
  exact hQ.const_smul m

/-- At every nonzero frequency the annular covariant derivative is the scaled
pullback of the normalized Hill covariant derivative. -/
theorem annular_gap_form_covariant_deriv {R : ℝ → Mat} {θ m k v : ℝ}
    (hk : k ≠ 0) (hR : DifferentiableAt ℝ R θ) :
    let S := fun t => annularGapForm m k (R t)
    let A₂ := annularHillGenerator k v
    let A := scaledHillGenerator k v
    deriv S θ + A₂ᵀ * S θ + S θ * A₂ =
      annularGapForm m k (deriv R θ + Aᵀ * R θ + R θ * A) := by
  dsimp only
  rw [(hasDerivAt_annularGapForm (m := m) (k := k) hR.hasDerivAt).deriv]
  have h := annular_hill_inv_scale_intertwines hk v
  have ht : (annularHillGenerator k v)ᵀ * (annularHillInvScale k)ᵀ =
      (annularHillInvScale k)ᵀ * (scaledHillGenerator k v)ᵀ := by
    simpa only [Matrix.transpose_mul] using congrArg Matrix.transpose h
  simp only [annularGapForm, gapPullback, Matrix.mul_smul, Matrix.smul_mul,
    ← smul_add, Matrix.mul_add, Matrix.add_mul]
  congr 1
  simp only [← Matrix.mul_assoc, ht]
  simp only [Matrix.mul_assoc, h]

/-- Symmetry is preserved by the diagonal pullback and scalar multiplication. -/
theorem isSymm_annularGapForm {R : Mat} (hR : R.IsSymm) (m k : ℝ) :
    (annularGapForm m k R).IsSymm := by
  change (annularGapForm m k R)ᵀ = annularGapForm m k R
  have hRT : Rᵀ = R := hR
  simp only [annularGapForm, gapPullback, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hRT, Matrix.mul_assoc]

/-- Smoothness of the form and a nonvanishing frequency map is preserved by
the pullback, for any domain of differentiation and any derivative order. -/
theorem contDiffOn_annularGapForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {n : WithTop ℕ∞} {k : E → ℝ} {R : E → Mat} (m : ℝ)
    (hk : ContDiffOn ℝ n k s) (hk₀ : ∀ z ∈ s, k z ≠ 0)
    (hR : ContDiffOn ℝ n R s) :
    ContDiffOn ℝ n (fun z => annularGapForm m (k z) (R z)) s := by
  change ContDiffOn ℝ n (fun z i j => annularGapForm m (k z) (R z) i j) s
  refine contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => ?_
  simp only [annular_gap_form_apply]
  have hd (i : Fin 2) : ContDiffOn ℝ n (fun z => ![1, (k z)⁻¹] i) s := by
    fin_cases i
    · exact contDiffOn_const
    · exact hk.inv hk₀
  have hR' : ContDiffOn ℝ n (fun z => R z i j) s :=
    contDiffOn_pi.mp (contDiffOn_pi.mp hR i) j
  exact contDiffOn_const.mul (((hd i).mul hR').mul (hd j))

/-- The squared norm of the inverse diagonal change has a positive uniform
lower bound on any positive compact frequency interval with upper endpoint `b`. -/
theorem annular_hill_inv_scale_norm_sq_lower {k b : ℝ} (hk : 0 < k) (hkb : k ≤ b)
    (x : Fin 2 → ℝ) :
    min 1 b⁻¹ ^ 2 * ‖toLp 2 x‖ ^ 2 ≤
      ‖toLp 2 (annularHillInvScale k *ᵥ x)‖ ^ 2 := by
  have hb := hk.trans_le hkb
  have hm₀ : 0 ≤ min 1 b⁻¹ := le_min zero_le_one (inv_nonneg.mpr hb.le)
  have hm₁ := min_le_left (1 : ℝ) b⁻¹
  have hmk := (min_le_right (1 : ℝ) b⁻¹).trans (inv_anti₀ hk hkb)
  have h₀ := pow_le_pow_left₀ hm₀ hm₁ 2
  have h₁ := pow_le_pow_left₀ hm₀ hmk 2
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, annularHillInvScale,
    Matrix.mulVec_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
  rw [mul_add]
  exact add_le_add (by simpa only [one_pow, one_mul] using
    mul_le_mul_of_nonneg_right h₀ (sq_nonneg (x 0)))
    (mul_le_mul_of_nonneg_right h₁ (sq_nonneg (x 1)))

/-- The constant multiplier for an annular gap with upper endpoint `b` and
oscillator lower bound `c`. -/
@[expose] noncomputable def annularGapMultiplier (b c : ℝ) : ℝ :=
  2 / (c * min 1 b⁻¹ ^ 2)

/-- A strictly positive oscillator gap lower bound on a positive compact
frequency interval yields the annular lower bound by twice the identity.
The multiplier depends only on the original lower bound and the upper endpoint. -/
theorem annular_gap_form_covariant_lower_bound {V : ℝ → ℝ} {R : ℝ → ℝ → Mat}
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hR : ∀ k ∈ Icc a b, Differentiable ℝ (R k))
    (hgap : ∀ k ∈ Icc a b, ∀ θ (x : Fin 2 → ℝ),
      let A := scaledHillGenerator k (V θ)
      c * ‖toLp 2 x‖ ^ 2 ≤
        x ⬝ᵥ ((deriv (R k) θ + Aᵀ * R k θ + R k θ * A) *ᵥ x)) :
    let m := annularGapMultiplier b c
    0 < m ∧ ∀ k ∈ Icc a b, ∀ θ (x : Fin 2 → ℝ),
      let S := fun t => annularGapForm m k (R k t)
      let A₂ := annularHillGenerator k (V θ)
      2 * ‖toLp 2 x‖ ^ 2 ≤ x ⬝ᵥ ((deriv S θ + A₂ᵀ * S θ + S θ * A₂) *ᵥ x) := by
  have hμ : 0 < min 1 b⁻¹ := lt_min zero_lt_one (inv_pos.mpr hb)
  let d := c * min 1 b⁻¹ ^ 2
  have hd : 0 < d := mul_pos hc (pow_pos hμ 2)
  let m := annularGapMultiplier b c
  have hm : 0 < m := div_pos (by norm_num) hd
  refine ⟨hm, ?_⟩
  intro k hk θ x
  dsimp only
  have hk₀ := ha.trans_le hk.1
  rw [annular_gap_form_covariant_deriv hk₀.ne' (hR k hk θ)]
  simp only [annularGapForm, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    gap_pullback_quadratic]
  have hgap' := hgap k hk θ (annularHillInvScale k *ᵥ x)
  calc
    2 * ‖toLp 2 x‖ ^ 2 = m * (d * ‖toLp 2 x‖ ^ 2) := by
      change 2 * ‖toLp 2 x‖ ^ 2 = (2 / d) * (d * ‖toLp 2 x‖ ^ 2)
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((by
        dsimp only [d]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (annular_hill_inv_scale_norm_sq_lower hk₀ hk.2 x) hc.le :
        d * ‖toLp 2 x‖ ^ 2 ≤ c * ‖toLp 2 (annularHillInvScale k *ᵥ x)‖ ^ 2).trans hgap') hm.le

/-- The annular covariant derivative of a differentiable symmetric form is
symmetric. -/
theorem isSymm_annular_covariant_deriv {S : ℝ → Mat} {θ k v : ℝ}
    (hd : DifferentiableAt ℝ S θ) (hS : ∀ t, (S t).IsSymm) :
    (deriv S θ + (annularHillGenerator k v)ᵀ * S θ +
      S θ * annularHillGenerator k v).IsSymm := by
  have hD : HasDerivAt (fun t => (S t)ᵀ) (deriv S θ)ᵀ θ := by
    change HasDerivAt (fun t i j => S t j i) (fun i j => deriv S θ j i) θ
    refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
    exact hasDerivAt_pi.mp (hasDerivAt_pi.mp hd.hasDerivAt j) i
  have hST : (fun t => (S t)ᵀ) = S := funext hS
  rw [hST] at hD
  have hRT : (S θ)ᵀ = S θ := hS θ
  change (_ : Mat)ᵀ = _
  rw [Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, ← hD.deriv, hRT]
  abel

/-- The matrix to be factored in the annular estimate is smooth in the angle
at fixed frequency whenever the potential and form are smooth there. -/
theorem contDiff_annular_covariant_deriv_sub_one {S : ℝ → Mat} {V : ℝ → ℝ} (k : ℝ)
    (hS : ContDiff ℝ ∞ S) (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (fun θ => deriv S θ + (annularHillGenerator k (V θ))ᵀ * S θ +
      S θ * annularHillGenerator k (V θ) - 1) := by
  have hA (i j : Fin 2) :
      ContDiff ℝ ∞ (fun θ => annularHillGenerator k (V θ) i j) := by
    fin_cases i <;> fin_cases j
    · exact contDiff_const
    · exact contDiff_const
    · exact (contDiff_const.add hV).neg
    · exact contDiff_const
  have hSentry (i j : Fin 2) : ContDiff ℝ ∞ (fun θ => S θ i j) :=
    contDiff_pi.mp (contDiff_pi.mp hS i) j
  have hD (i j : Fin 2) : ContDiff ℝ ∞ (fun θ => deriv S θ i j) :=
    contDiff_pi.mp (contDiff_pi.mp (contDiff_infty_iff_deriv.mp hS).2 i) j
  change ContDiff ℝ ∞ (fun θ i j => (deriv S θ + (annularHillGenerator k (V θ))ᵀ * S θ +
    S θ * annularHillGenerator k (V θ) - 1) i j)
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact (((hD i j).add (ContDiff.sum fun l _ => (hA l i).mul (hSentry l j))).add
    (ContDiff.sum fun l _ => (hSentry i l).mul (hA l j))).sub contDiff_const

/-- The matrix `S' + Gᵀ S + S G - 1`, whose smooth square root is used for the annular lower bound,
is positive definite (compare (9.21)). The lower bound by twice the identity leaves one full squared
norm after subtracting the identity. -/
theorem posDef_annular_covariant_deriv_sub_one {S : ℝ → Mat} {θ k v : ℝ}
    (hd : DifferentiableAt ℝ S θ) (hS : ∀ t, (S t).IsSymm)
    (hgap : ∀ x : Fin 2 → ℝ, 2 * ‖toLp 2 x‖ ^ 2 ≤
      x ⬝ᵥ ((deriv S θ + (annularHillGenerator k v)ᵀ * S θ +
        S θ * annularHillGenerator k v) *ᵥ x)) :
    (deriv S θ + (annularHillGenerator k v)ᵀ * S θ +
      S θ * annularHillGenerator k v - 1).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
  · exact Matrix.isHermitian_iff_isSymm.mpr
      ((isSymm_annular_covariant_deriv hd hS).sub Matrix.isSymm_one)
  · intro x hx
    have hnorm : 0 < ‖toLp 2 x‖ := norm_pos_iff.mpr (fun h => hx ((toLp_eq_zero 2).mp h))
    have hsq : x ⬝ᵥ x = ‖toLp 2 x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [dotProduct, sq]
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hsq]
    linarith only [hgap x, sq_pos_of_pos hnorm]

/-- On each of the actual oscillator gap intervals, the annular form is symmetric, periodic and
smooth in each variable, with covariant derivative bounded below by twice the identity. Subtracting
the identity leaves a positive-definite matrix smooth in the angle. The centers are unbounded, so
these intervals can be used for the separated transitions of Section 9.2. -/
theorem exists_oscillator_annular_gap_forms :
    ∃ p₀ : ℕ, 3 ≤ p₀ ∧
      ∀ {p : ℕ} {P v : ℝ → ℝ}, Odd p → p₀ ≤ p →
        ∀ (hP : ∀ θ, HasDerivAt P (v θ) θ),
        (∀ θ, HasDerivAt v (-(P θ ^ p)) θ) → 0 < P 0 → v 0 = 0 →
        IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi) →
        let V := fun θ => (p : ℝ) * P θ ^ (p - 1)
        let hV : Continuous V :=
          continuous_const.mul ((continuous_iff_continuousAt.mpr
            fun θ => (hP θ).continuousAt).pow _)
        ∃ (n w : ℕ → ℝ) (S : ℕ → ℝ → ℝ → Mat),
          let I := fun j => Icc (n j - 4 * w j) (n j + 4 * w j)
          StrictMono n ∧ Filter.Tendsto n Filter.atTop Filter.atTop ∧
          Pairwise (fun i j => Disjoint (I i) (I j)) ∧
          ∀ j, 0 < w j ∧ 0 < n j - 4 * w j ∧
            I j ⊆ connectedComponentIn (hillInstabilitySet hV) (n j) ∧
            (∀ θ, ContDiffOn ℝ ∞ (fun k => S j k θ) (Ioi 0)) ∧
            ∀ k ∈ I j,
              ContDiff ℝ ∞ (S j k) ∧ Function.Periodic (S j k) Real.pi ∧
              (∀ θ, (S j k θ).IsSymm) ∧
              (∀ (θ : ℝ) (x : Fin 2 → ℝ),
                let A₂ := annularHillGenerator k (V θ)
                2 * ‖toLp 2 x‖ ^ 2 ≤
                  x ⬝ᵥ ((deriv (S j k) θ + A₂ᵀ * S j k θ + S j k θ * A₂) *ᵥ x)) ∧
              let T := fun θ =>
                let A₂ := annularHillGenerator k (V θ)
                deriv (S j k) θ + A₂ᵀ * S j k θ + S j k θ * A₂ - 1
              ContDiff ℝ ∞ T ∧ ∀ θ, (T θ).PosDef := by
  obtain ⟨_, _, p₀, hp₀, hgaps⟩ := exists_oscillator_gaps
  refine ⟨p₀, hp₀, ?_⟩
  intro p P v hp hpmin hP hv hP₀ hv₀ hleast V hV
  obtain ⟨_, _, hVs, _, _, _, n, w, R, c, C, hc, _, hn, _, htop, _, _, hdisj, hgap, _⟩ :=
    hgaps hp hpmin hP hv hP₀ hv₀ hleast
  let I := fun j => Icc (n j - 4 * w j) (n j + 4 * w j)
  have hends (j : ℕ) : 0 < n j - 4 * w j ∧ 0 < n j + 4 * w j := by
    obtain ⟨hw, _, _, hsub, _⟩ := hgap j
    have hlohi : n j - 4 * w j ≤ n j + 4 * w j := by linarith only [hw]
    have hpos : I j ⊆ hillInstabilitySet hV :=
      hsub.trans (connectedComponentIn_subset _ _)
    exact ⟨(hpos ⟨le_rfl, hlohi⟩).1, (hpos ⟨hlohi, le_rfl⟩).1⟩
  have hangle {j : ℕ} {k : ℝ} (hk : k ∈ I j) : ContDiff ℝ ∞ (R j k) := by
    have h := ((hgap j).2.2.2.2.2.2 k hk).2.2.1 0
    simpa only [iteratedDeriv_zero] using h
  have hm (j : ℕ) := annular_gap_form_covariant_lower_bound (V := V) (R := R j)
    (hends j).1 (hends j).2 (mul_pos hc (hgap j).1)
    (fun _ hk => (hangle hk).differentiable (by simp))
    (fun k hk => ((hgap j).2.2.2.2.2.2 k hk).2.2.2)
  let S := fun j k θ =>
    annularGapForm (annularGapMultiplier (n j + 4 * w j) (c * w j)) k (R j k θ)
  refine ⟨n, w, S, hn, htop, hdisj, fun j => ?_⟩
  obtain ⟨hw, _, _, hsub, _, hfreq, hrest⟩ := hgap j
  refine ⟨hw, (hends j).1, hsub, fun θ => ?_, fun k hk => ?_⟩
  · exact contDiffOn_annularGapForm _ contDiffOn_id (fun _ h => (mem_Ioi.mp h).ne')
      (hfreq θ)
  · have hk₀ := ((hends j).1.trans_le hk.1).ne'
    obtain ⟨hper, hsymm, _, _⟩ := hrest k hk
    have hSangle : ContDiff ℝ ∞ (S j k) := contDiffOn_univ.mp
      (contDiffOn_annularGapForm _ contDiffOn_const (fun _ _ => hk₀) (hangle hk).contDiffOn)
    have hSsymm (θ : ℝ) : (S j k θ).IsSymm := isSymm_annularGapForm (hsymm θ) _ _
    have hbound := (hm j).2 k hk
    refine ⟨hSangle, ?_, hSsymm, hbound, contDiff_annular_covariant_deriv_sub_one k hSangle hVs,
      fun θ => posDef_annular_covariant_deriv_sub_one
        (hSangle.differentiable (by simp) θ) hSsymm (hbound θ)⟩
    intro θ
    change annularGapForm _ k (R j k (θ + Real.pi)) = annularGapForm _ k (R j k θ)
    rw [hper θ]

end NLW
