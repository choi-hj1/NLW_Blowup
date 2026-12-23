module

public import NLW.Acoustic.OutwardFoliationEvolution
public import NLW.Scalar.BoxCoordinates

import all NLW.Acoustic.OutwardFoliationEvolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Symmetric systems in the slow variables

Section 6.2, (6.6), and Lemma 6.5. A linear symmetric system in the derivatives along the orbit and
the three space directions is solved outward from a sphere on which the solution starts from zero.
Only the coefficient of the radial covector has to be positive. The coefficients are given on an
annulus and are extended by a radial cutoff, so nothing is required on the outer sphere.
-/

public section

noncomputable section

open Filter Function Set
open scoped ContDiff InnerProductSpace Matrix Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "L" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ
local notation "Data" => Mat × Mat × (L → Mat) × Vec

/-- The four directions of the slow variables: the orbit direction `rate` and
the three space directions. -/
@[expose] def outwardFoliationDirection (rate : Angles) (i : Fin 4) : Slow :=
  ((spacetimeBasisDirection i).1 • rate, (spacetimeBasisDirection i).2)

/-- The radial conormal, paired with the four directions. -/
@[expose] def outwardFoliationNormal (y : Space) (i : Fin 4) : ℝ :=
  ⟪‖y‖⁻¹ • y, (spacetimeBasisDirection i).2⟫_ℝ

private theorem outwardFoliation_hasDerivAt_norm {y : Space} (hy : y ≠ 0) (v : Space) :
    HasDerivAt (fun s : ℝ ↦ ‖y + s • v‖) ⟪‖y‖⁻¹ • y, v⟫_ℝ 0 := by
  have hl : HasDerivAt (fun s : ℝ ↦ y + s • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add y
  have h := hl.norm_sq.sqrt (by simpa using hy)
  simp only [Real.sqrt_sq (norm_nonneg _), zero_smul, add_zero] at h
  convert h using 1
  rw [real_inner_smul_left]
  field_simp

private theorem outwardFoliation_hasDerivAt_polar {z : Slow} (hz : z.2 ≠ 0) (e : Slow) :
    HasDerivAt (fun s : ℝ ↦ ((‖(z + s • e).2‖, ((z + s • e).1,
        ‖(z + s • e).2‖⁻¹ • (z + s • e).2)) : ℝ × Slow))
      (⟪‖z.2‖⁻¹ • z.2, e.2⟫_ℝ, (e.1, ‖z.2‖⁻¹ • (e.2 -
        ⟪‖z.2‖⁻¹ • z.2, e.2⟫_ℝ • (‖z.2‖⁻¹ • z.2)))) 0 := by
  have hn := outwardFoliation_hasDerivAt_norm hz e.2
  have hl {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (x v : V) :
      HasDerivAt (fun s : ℝ ↦ x + s • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have h0 : ‖z.2‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hi := (hn.inv (by simpa using h0)).smul (hl z.2 e.2)
  simp only [zero_smul, add_zero] at hi
  refine hn.prodMk ((hl z.1 e.1).prodMk (hi.congr_deriv ?_))
  simp only [Pi.inv_apply, zero_smul, add_zero]
  rw [smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 2
  field_simp

/-- The coefficients of the five tangential velocities in a slow direction. -/
private def outwardFoliationTangent (J : ℝ) (rate : Angles) (t : ℝ) (y : Space) :
    L → Fin 4 → ℝ
  | .inl i => fun l ↦ t * (spacetimeBasisDirection l).1 * (if i = 0 then rate.1 else rate.2)
  | .inr i => fun l ↦ J * (y i * (spacetimeBasisDirection l).2 (i + 1) -
      y (i + 1) * (spacetimeBasisDirection l).2 i)

private theorem outwardFoliation_tangent_sum {J : ℝ} (hJ : J ≠ 0) (rate : Angles) (t : ℝ)
    (θ : Angles) {y : Space} (hy : ‖y‖ = 1) (l : Fin 4) :
    ∑ j, outwardFoliationTangent J rate t y j l • outwardFoliationVelocity J (θ, y) j =
      ((t * (spacetimeBasisDirection l).1) • rate, (spacetimeBasisDirection l).2 -
        ⟪y, (spacetimeBasisDirection l).2⟫_ℝ • y) := by
  have hy2 : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
    have := EuclideanSpace.real_norm_sq_eq y
    rw [hy, Fin.sum_univ_three] at this
    linarith
  rw [Fintype.sum_sum_type]
  simp only [outwardFoliationTangent]
  generalize (spacetimeBasisDirection l).2 = v
  refine Prod.ext ?_ ?_
  · simp only [outwardFoliationVelocity, Fin.sum_univ_two, Fin.sum_univ_three]
    refine Prod.ext ?_ ?_ <;> simp
  · ext k
    simp only [outwardFoliationVelocity, Fin.sum_univ_two, Fin.sum_univ_three, PiLp.inner_apply]
    fin_cases k
    · simp [EuclideanSpace.basisFun_apply]
      field_simp
      linear_combination (v 0) * hy2
    · simp [EuclideanSpace.basisFun_apply]
      field_simp
      linear_combination (v 1) * hy2
    · simp [EuclideanSpace.basisFun_apply]
      field_simp
      linear_combination (v 2) * hy2

private theorem outwardFoliation_mulVec_sum {ι : Type*} [Fintype ι] (c : ι → ℝ) (S : ι → Mat)
    (v : Vec) : Matrix.of (∑ i, c i • S i) *ᵥ v = ∑ i, c i • (Matrix.of (S i) *ᵥ v) := by
  funext k
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- A radial cutoff: it equals one on a closed annulus and extends every field
of an open annulus by zero. -/
private theorem exists_outwardFoliation_cutoff {r a t R : ℝ} (hr : 0 ≤ r) (hra : r < a)
    (hat : a ≤ t) (htR : t < R) :
    ∃ χ : ℝ → ℝ, (∀ s, a ≤ s → s ≤ t → χ s = 1) ∧
      ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {k : ℕ} {f : Slow → Y},
        ContDiffOn ℝ k f {z | r < ‖z.2‖ ∧ ‖z.2‖ < R} →
          ContDiff ℝ k (fun z : Slow ↦ χ ‖z.2‖ • f z) := by
  obtain ⟨r₁, hr₁, hr₁a⟩ := exists_between hra
  obtain ⟨R₁, hR₁, hR₁R⟩ := exists_between htR
  have hr₁0 : 0 < r₁ := hr.trans_lt hr₁
  have hd₁ : 0 < a ^ 2 - r₁ ^ 2 := by nlinarith
  have hd₂ : 0 < R₁ ^ 2 - t ^ 2 := by nlinarith
  let χ (s : ℝ) : ℝ := Real.smoothTransition ((s ^ 2 - r₁ ^ 2) / (a ^ 2 - r₁ ^ 2)) *
    Real.smoothTransition ((R₁ ^ 2 - s ^ 2) / (R₁ ^ 2 - t ^ 2))
  refine ⟨χ, fun s hs hst ↦ ?_, fun {Y} _ _ {k} {f} hf ↦ ?_⟩
  · have h₁ : 1 ≤ (s ^ 2 - r₁ ^ 2) / (a ^ 2 - r₁ ^ 2) := by
      rw [one_le_div hd₁]
      nlinarith
    have h₂ : 1 ≤ (R₁ ^ 2 - s ^ 2) / (R₁ ^ 2 - t ^ 2) := by
      rw [one_le_div hd₂]
      nlinarith
    simp only [χ, Real.smoothTransition.one_of_one_le h₁, Real.smoothTransition.one_of_one_le h₂,
      mul_one]
  have hn : Continuous (fun z : Slow ↦ ‖z.2‖) := continuous_snd.norm
  have hsq : ContDiff ℝ k (fun z : Slow ↦ ‖z.2‖ ^ 2) := contDiff_snd.norm_sq ℝ
  have hχ : ContDiff ℝ k (fun z : Slow ↦ χ ‖z.2‖) :=
    ((Real.smoothTransition.contDiff (n := (k : ℕ∞))).comp
      ((hsq.sub contDiff_const).div_const _)).mul
        ((Real.smoothTransition.contDiff (n := (k : ℕ∞))).comp
          ((contDiff_const.sub hsq).div_const _))
  refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
  by_cases h₁ : ‖z.2‖ < r₁
  · refine (contDiffAt_const (c := (0 : Y))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt hn continuous_const).mem_nhds h₁] with x hx
    have hx' : ‖x.2‖ < r₁ := hx
    have : χ ‖x.2‖ = 0 := by
      simp only [χ]
      rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg x.2]) hd₁.le
    rw [this, zero_smul]
  by_cases h₂ : R₁ < ‖z.2‖
  · refine (contDiffAt_const (c := (0 : Y))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const hn).mem_nhds h₂] with x hx
    have hx' : R₁ < ‖x.2‖ := hx
    have : χ ‖x.2‖ = 0 := by
      simp only [χ]
      rw [Real.smoothTransition.zero_of_nonpos (x := (R₁ ^ 2 - _) / _), mul_zero]
      refine div_nonpos_of_nonpos_of_nonneg ?_ hd₂.le
      nlinarith
    rw [this, zero_smul]
  · exact hχ.contDiffAt.smul (hf.contDiffAt (((isOpen_lt continuous_const hn).inter
      (isOpen_lt hn continuous_const)).mem_nhds
        ⟨hr₁.trans_le (not_lt.mp h₁), (not_lt.mp h₂).trans_lt hR₁R⟩))

/-- Section 6.2, (6.6), and Lemma 6.5: a symmetric system `∑ S_i D_i u = Q u + f` in the slow
variables, with positive coefficient on the radial covector and a source vanishing in the ball of
radius `t₀`, has a solution vanishing in that ball. It loses five derivatives and holds up to every
radius `t₁` inside the annulus of definition. -/
theorem exists_outwardFoliation_cartesian {rate : Angles} {S : Fin 4 → Slow → Mat}
    {Q : Slow → Mat} {f : Slow → Vec} {r t₀ t₁ R c : ℝ} {k : ℕ} (hk : 6 ≤ k) (hc : 0 < c)
    (hr : 0 ≤ r) (hrt : r < t₀) (ht : t₀ < t₁) (htR : t₁ < R)
    (hS : ∀ i, ContDiffOn ℝ k (S i) {z | r < ‖z.2‖ ∧ ‖z.2‖ < R})
    (hQ : ContDiffOn ℝ k Q {z | r < ‖z.2‖ ∧ ‖z.2‖ < R})
    (hf : ContDiffOn ℝ k f {z | r < ‖z.2‖ ∧ ‖z.2‖ < R})
    (hper : ∀ d ∈ ({(1, 0), (0, 1)} : Set Angles),
      (∀ i, Periodic (S i) (d, 0)) ∧ Periodic Q (d, 0) ∧ Periodic f (d, 0))
    (hsymm : ∀ z : Slow, r < ‖z.2‖ → ‖z.2‖ < R → ∀ i, (Matrix.of (S i z)).IsSymm)
    (hcoer : ∀ z : Slow, r < ‖z.2‖ → ‖z.2‖ < R → ∀ ξ : Vec, c * (∑ i, ξ i ^ 2) ≤
      ξ ⬝ᵥ (Matrix.of (∑ i, outwardFoliationNormal z.2 i • S i z) *ᵥ ξ))
    (hsource : ∀ z : Slow, ‖z.2‖ ≤ t₀ → f z = 0) :
    ∃ u : Slow → Vec,
      (∀ m : ℕ, m + 5 ≤ k → ContDiffOn ℝ m u {z | 0 < ‖z.2‖ ∧ ‖z.2‖ < t₁}) ∧
      (∀ z : Slow, ‖z.2‖ ≤ t₀ → u z = 0) ∧
      (∀ d ∈ ({(1, 0), (0, 1)} : Set Angles), Periodic u (d, 0)) ∧
      ∀ z : Slow, t₀ ≤ ‖z.2‖ → ‖z.2‖ < t₁ →
        ∑ i, Matrix.of (S i z) *ᵥ fderiv ℝ u z (outwardFoliationDirection rate i) =
          Matrix.of (Q z) *ᵥ u z + f z := by
  obtain ⟨a, hra, hat⟩ := exists_between hrt
  have ha0 : 0 < a := hr.trans_lt hra
  obtain ⟨χ, hχ1, hχ⟩ := exists_outwardFoliation_cutoff hr hra (hat.le.trans ht.le) htR
  let P (q : ℝ × Slow) : Slow := (q.2.1, q.1 • q.2.2)
  have hP : ContDiff ℝ k P := contDiff_snd.fst.prodMk (contDiff_fst.smul contDiff_snd.snd)
  let S' (i : Fin 4) (z : Slow) : Mat := χ ‖z.2‖ • S i z
  let Q' (z : Slow) : Mat := χ ‖z.2‖ • Q z
  let f' (z : Slow) : Vec := χ ‖z.2‖ • f z
  have hS' (i : Fin 4) : ContDiff ℝ k (fun q ↦ S' i (P q)) := (hχ (hS i)).comp hP
  have hQ' : ContDiff ℝ k (fun q ↦ Q' (P q)) := (hχ hQ).comp hP
  have hf' : ContDiff ℝ k (fun q ↦ f' (P q)) := (hχ hf).comp hP
  let F (q : ℝ × Slow) : Data :=
    (∑ i, (q.1 * ⟪q.2.2, (spacetimeBasisDirection i).2⟫_ℝ) • S' i (P q), q.1 • Q' (P q),
      fun j ↦ ∑ i, outwardFoliationTangent 4 rate q.1 q.2.2 j i • S' i (P q), q.1 • f' (P q))
  have hy : ContDiff ℝ k (fun q : ℝ × Slow ↦ q.2.2) := contDiff_snd.snd
  have hyi (l : Fin 3) : ContDiff ℝ k (fun q : ℝ × Slow ↦ q.2.2 l) := by
    let π : Space →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) l
    exact π.contDiff.comp hy
  have hT (j : L) (i : Fin 4) :
      ContDiff ℝ k (fun q : ℝ × Slow ↦ outwardFoliationTangent 4 rate q.1 q.2.2 j i) := by
    cases j with
    | inl j => exact (contDiff_fst.mul contDiff_const).mul contDiff_const
    | inr j => exact contDiff_const.mul (((hyi j).mul contDiff_const).sub
        ((hyi (j + 1)).mul contDiff_const))
  have hF : ContDiff ℝ k F :=
    (ContDiff.sum fun i _ ↦ (contDiff_fst.mul (hy.inner ℝ contDiff_const)).smul (hS' i)).prodMk
      ((contDiff_fst.smul hQ').prodMk
        ((contDiff_pi.mpr fun j ↦ ContDiff.sum fun i _ ↦ (hT j i).smul (hS' i)).prodMk
          (contDiff_fst.smul hf')))
  have hFper {d : Angles} (hd : d ∈ ({(1, 0), (0, 1)} : Set Angles)) (t : ℝ) (θ : Angles)
      (y : Space) : F (t, (θ + d, y)) = F (t, (θ, y)) := by
    obtain ⟨h₁, h₂, h₃⟩ := hper d hd
    have hz : P (t, (θ + d, y)) = P (t, (θ, y)) + (d, 0) := by simp [P]
    have hS₁ (i : Fin 4) : S' i (P (t, (θ + d, y))) = S' i (P (t, (θ, y))) := by
      simp only [S', hz, h₁ i _, Prod.snd_add, add_zero]
    have hQ₁ : Q' (P (t, (θ + d, y))) = Q' (P (t, (θ, y))) := by
      simp only [Q', hz, h₂ _, Prod.snd_add, add_zero]
    have hf₁ : f' (P (t, (θ + d, y))) = f' (P (t, (θ, y))) := by
      simp only [f', hz, h₃ _, Prod.snd_add, add_zero]
    simp only [F, hS₁, hQ₁, hf₁]
  have hyn (y : UnitSphere) : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  have hPn {t : ℝ} (ht0 : 0 < t) (θ : Angles) (y : UnitSphere) :
      ‖(P (t, (θ, (y : Space)))).2‖ = t := by
    simp [P, norm_smul, hyn y, abs_of_pos ht0]
  have hPnormal {t : ℝ} (ht0 : 0 < t) (θ : Angles) (y : UnitSphere) (i : Fin 4) :
      outwardFoliationNormal (P (t, (θ, (y : Space)))).2 i =
        ⟪(y : Space), (spacetimeBasisDirection i).2⟫_ℝ := by
    rw [outwardFoliationNormal, hPn ht0]
    simp only [P, smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
  have hin {t : ℝ} (htI : t ∈ Icc a t₁) (θ : Angles) (y : UnitSphere) :
      r < ‖(P (t, (θ, (y : Space)))).2‖ ∧ ‖(P (t, (θ, (y : Space)))).2‖ < R := by
    rw [hPn (ha0.trans_le htI.1)]
    exact ⟨hra.trans_le htI.1, htI.2.trans_lt htR⟩
  have hS1 {t : ℝ} (htI : t ∈ Icc a t₁) (θ : Angles) (y : UnitSphere) (i : Fin 4) :
      S' i (P (t, (θ, (y : Space)))) = S i (P (t, (θ, (y : Space)))) := by
    simp only [S', hPn (ha0.trans_le htI.1), hχ1 t htI.1 htI.2, one_smul]
  have hsum {ι : Type} [Fintype ι] (w : ι → ℝ) {M : ι → Mat}
      (hM : ∀ i, (Matrix.of (M i)).IsSymm) : (Matrix.of (∑ i, w i • M i)).IsSymm := by
    refine Matrix.IsSymm.ext fun i j ↦ ?_
    simp only [Matrix.of_apply, Finset.sum_apply, Pi.smul_apply]
    exact Finset.sum_congr rfl fun l _ ↦ congrArg (w l • ·) ((hM l).apply i j)
  obtain ⟨U, hUreg, hU0, hUper, hUeq⟩ := exists_outwardFoliation_evolution (J := 4) (k := k)
    (c := a * c) le_rfl (mul_pos ha0 hc) hk hat ht hF
    (fun t s y x ↦ by simpa using hFper (d := (1, 0)) (by simp) t (x, s) y)
    (fun t s y x ↦ by simpa using hFper (d := (0, 1)) (by simp) t (s, x) y)
    (fun t htI θ y ↦ by
      have h (i : Fin 4) : (Matrix.of (S' i (P (t, (θ, (y : Space)))))).IsSymm := by
        rw [hS1 htI]
        exact hsymm _ (hin htI θ y).1 (hin htI θ y).2 i
      exact ⟨hsum (fun i ↦ t * ⟪(y : Space), (spacetimeBasisDirection i).2⟫_ℝ) h,
        fun j ↦ hsum (outwardFoliationTangent 4 rate t y j) h⟩)
    (fun t htI θ y ξ ↦ by
      have ht0 : 0 < t := ha0.trans_le htI.1
      have h := hcoer _ (hin htI θ y).1 (hin htI θ y).2 ξ
      have he : (F (t, (θ, (y : Space)))).1 =
          t • ∑ i, outwardFoliationNormal (P (t, (θ, (y : Space)))).2 i •
            S i (P (t, (θ, (y : Space)))) := by
        simp only [F, hS1 htI, hPnormal ht0, Finset.smul_sum, smul_smul]
      have hm (M : Mat) : ξ ⬝ᵥ (Matrix.of (t • M) *ᵥ ξ) = t * (ξ ⬝ᵥ (Matrix.of M *ᵥ ξ)) := by
        change ξ ⬝ᵥ ((t • Matrix.of M) *ᵥ ξ) = _
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      rw [he, hm]
      have hs : 0 ≤ ∑ i, ξ i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      calc a * c * ∑ i, ξ i ^ 2 ≤ t * (c * ∑ i, ξ i ^ 2) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right htI.1 (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left h ht0.le)
    (fun t htt θ y ↦ by
      change t • (χ _ • f _) = 0
      rw [hsource _ (by rw [hPn (ha0.trans_le htt.1)]; exact htt.2), smul_zero, smul_zero])
  let Ψ (z : Slow) : ℝ × Slow := (‖z.2‖, (z.1, ‖z.2‖⁻¹ • z.2))
  have hΨ {z : Slow} (hz : z.2 ≠ 0) {n : ℕ∞ω} : ContDiffAt ℝ n Ψ z := by
    have hn : ContDiffAt ℝ n (fun z : Slow ↦ ‖z.2‖) z := contDiffAt_snd.norm ℝ hz
    exact hn.prodMk (contDiffAt_fst.prodMk
      ((hn.inv (norm_ne_zero_iff.mpr hz)).smul contDiffAt_snd))
  have hΨmem {z : Slow} (hz : z.2 ≠ 0) (hz₁ : ‖z.2‖ < t₁) :
      Ψ z ∈ Iio t₁ ×ˢ {p : Slow | p.2 ≠ 0} :=
    ⟨hz₁, smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hz)) hz⟩
  have hopen : IsOpen (Iio t₁ ×ˢ {p : Slow | p.2 ≠ 0}) :=
    isOpen_Iio.prod (isOpen_ne.preimage continuous_snd)
  have hUat (m : ℕ) (hm : m + 5 ≤ k) {q : ℝ × Slow} (hq : q ∈ Iio t₁ ×ˢ {p : Slow | p.2 ≠ 0}) :
      ContDiffAt ℝ m U q := (hUreg m hm).contDiffAt (hopen.mem_nhds hq)
  refine ⟨fun z ↦ U (Ψ z), fun m hm z hz ↦ ?_, fun z hz ↦ hU0 _ hz _, fun d hd z ↦ ?_,
    fun z hz₀ hz₁ ↦ ?_⟩
  · have h0 : z.2 ≠ 0 := norm_pos_iff.mp hz.1
    exact ((hUat m hm (hΨmem h0 hz.2)).comp z (hΨ h0)).contDiffWithinAt
  · have hΨd : Ψ (z + (d, 0)) = (‖z.2‖, (z.1 + d, ‖z.2‖⁻¹ • z.2)) := by simp [Ψ]
    simp only [hΨd]
    rcases hd with rfl | rfl
    · rw [show z.1 + ((1 : ℝ), (0 : ℝ)) = (z.1.1 + 1, z.1.2) from
        Prod.ext (by simp) (by simp)]
      exact (hUper ‖z.2‖ z.1.1 z.1.2 (‖z.2‖⁻¹ • z.2)).1
    · rw [show z.1 + ((0 : ℝ), (1 : ℝ)) = (z.1.1, z.1.2 + 1) from
        Prod.ext (by simp) (by simp)]
      exact (hUper ‖z.2‖ z.1.1 z.1.2 (‖z.2‖⁻¹ • z.2)).2
  have hpos : 0 < ‖z.2‖ := ha0.trans (hat.trans_le hz₀)
  have h0 : z.2 ≠ 0 := norm_pos_iff.mp hpos
  have hy1 : ‖‖z.2‖⁻¹ • z.2‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  let y : UnitSphere := ⟨‖z.2‖⁻¹ • z.2, mem_sphere_zero_iff_norm.mpr hy1⟩
  let q : ℝ × Slow := (‖z.2‖, (z.1, (y : Space)))
  have hPq : P q = z := by
    refine Prod.ext rfl ?_
    change ‖z.2‖ • ‖z.2‖⁻¹ • z.2 = z.2
    rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  have hUd : DifferentiableAt ℝ U q :=
    (hUat 1 (by omega) (hΨmem h0 hz₁)).differentiableAt (by simp)
  have hud : DifferentiableAt ℝ (fun z ↦ U (Ψ z)) z :=
    DifferentiableAt.comp z hUd ((hΨ h0 (n := 1)).differentiableAt (by simp))
  -- the derivative in a slow direction, in polar form
  have hder (i : Fin 4) : ‖z.2‖ • fderiv ℝ (fun z ↦ U (Ψ z)) z (outwardFoliationDirection rate i) =
      (‖z.2‖ * ⟪(y : Space), (spacetimeBasisDirection i).2⟫_ℝ) • fderiv ℝ U q (1, 0) +
        ∑ j, outwardFoliationTangent 4 rate ‖z.2‖ y j i •
          fderiv ℝ U q (0, outwardFoliationVelocity 4 q.2 j) := by
    have hline : HasDerivAt (fun s : ℝ ↦ z + s • outwardFoliationDirection rate i)
        (outwardFoliationDirection rate i) 0 := by
      simpa only [one_smul] using
        ((hasDerivAt_id' (0 : ℝ)).smul_const (outwardFoliationDirection rate i)).const_add z
    have h₁ := hud.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
    have h₂ := hUd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      (outwardFoliation_hasDerivAt_polar h0 (outwardFoliationDirection rate i)) (by simp [q, y])
    rw [h₁.unique h₂, ← map_smul]
    have hsumv : ∑ j, outwardFoliationTangent 4 rate ‖z.2‖ y j i •
        fderiv ℝ U q (0, outwardFoliationVelocity 4 q.2 j) =
          fderiv ℝ U q (0, ∑ j, outwardFoliationTangent 4 rate ‖z.2‖ y j i •
            outwardFoliationVelocity 4 (z.1, (y : Space)) j) := by
      have h (v : L → Slow) : ((0 : ℝ), ∑ j, v j) = ∑ j, ((0 : ℝ), v j) :=
        map_sum (ContinuousLinearMap.inr ℝ ℝ Slow) v Finset.univ
      rw [h, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← map_smul, Prod.smul_mk, smul_zero]
    rw [hsumv, outwardFoliation_tangent_sum (by norm_num) rate _ _ hy1, ← map_smul, ← map_add]
    congr 1
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [outwardFoliationDirection, y]
    · simp [outwardFoliationDirection, smul_smul]
    · change ‖z.2‖ • ‖z.2‖⁻¹ • _ = _
      rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      simp [outwardFoliationDirection, y]
  have hχz : χ ‖z.2‖ = 1 := hχ1 _ (hat.le.trans hz₀) hz₁.le
  have heq := hUeq ‖z.2‖ ⟨hat.trans_le hz₀, hz₁⟩ z.1 y
  dsimp only at heq
  change Matrix.of (∑ i, (‖z.2‖ * ⟪(y : Space), (spacetimeBasisDirection i).2⟫_ℝ) •
      S' i (P q)) *ᵥ fderiv ℝ U q (1, 0) +
      (∑ j, Matrix.of (∑ i, outwardFoliationTangent 4 rate ‖z.2‖ y j i • S' i (P q)) *ᵥ
        fderiv ℝ U q (0, outwardFoliationVelocity 4 q.2 j)) =
      (‖z.2‖ • Matrix.of (Q' (P q))) *ᵥ U q + ‖z.2‖ • f' (P q) at heq
  have hSz (i : Fin 4) : S' i (P q) = S i z := by simp only [S', hPq, hχz, one_smul]
  have hQz : Q' (P q) = Q z := by simp only [Q', hPq, hχz, one_smul]
  have hfz : f' (P q) = f z := by simp only [f', hPq, hχz, one_smul]
  simp only [hSz, hQz, hfz, outwardFoliation_mulVec_sum, Matrix.smul_mulVec] at heq
  rw [← smul_add, Finset.sum_comm, ← Finset.sum_add_distrib] at heq
  refine smul_right_injective Vec hpos.ne' ?_
  change ‖z.2‖ • _ = ‖z.2‖ • _
  refine Eq.trans ?_ heq
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Matrix.mulVec_smul, hder i, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul]

end NLW
