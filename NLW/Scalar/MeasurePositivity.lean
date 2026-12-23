module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Positivity of scalar quadratic defect limits

A smooth positive perturbation permits a square-root factorization. The adjoint
and product errors need only vanish on the tested sequence. The constant test
may act as the identity up to an error vanishing on that sequence.
-/

public section

open Filter Set
open scoped ContDiff InnerProduct InnerProductSpace Topology

namespace NLW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The real quadratic pairing of a bounded operator. -/
@[expose] noncomputable def scalarQuadraticForm (A : H →L[ℂ] H) (u : H) : ℝ :=
  (⟪A u, u⟫_ℂ).re

/-- The real quadratic pairing is additive in the operator. -/
theorem scalarQuadraticForm_add (A B : H →L[ℂ] H) (u : H) :
    scalarQuadraticForm (A + B) u = scalarQuadraticForm A u + scalarQuadraticForm B u := by
  change (⟪A u + B u, u⟫_ℂ).re = _
  rw [inner_add_left, Complex.add_re]
  rfl

/-- Real scalars pull out of the real quadratic pairing. -/
theorem scalarQuadraticForm_smul (c : ℝ) (A : H →L[ℂ] H) (u : H) :
    scalarQuadraticForm (c • A) u = c * scalarQuadraticForm A u := by
  change (⟪c • A u, u⟫_ℂ).re = _
  change (⟪(c : ℂ) • A u, u⟫_ℂ).re = _
  rw [inner_smul_left]
  simp only [Complex.conj_ofReal, Complex.re_ofReal_mul, scalarQuadraticForm]

/-- The real quadratic pairing takes operator differences to differences of values. -/
theorem scalarQuadraticForm_sub (A B : H →L[ℂ] H) (u : H) :
    scalarQuadraticForm (A - B) u = scalarQuadraticForm A u - scalarQuadraticForm B u := by
  change (⟪A u - B u, u⟫_ℂ).re = _
  rw [inner_sub_left, Complex.sub_re]
  rfl

private theorem abs_re_inner_le (u v : H) :
    |(⟪u, v⟫_ℂ).re| ≤ ‖u‖ * ‖v‖ :=
  (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

/-- The product and adjoint errors control the difference from a squared norm. -/
theorem abs_scalarQuadraticForm_sub_sq_le [CompleteSpace H]
    (A C : H →L[ℂ] H) (u : H) :
    |scalarQuadraticForm C u - ‖A u‖ ^ 2| ≤
      ‖C u - A (A u)‖ * ‖u‖ + ‖A u‖ * ‖A u - (A†) u‖ := by
  have hsplit : scalarQuadraticForm C u - ‖A u‖ ^ 2 =
      (⟪C u - A (A u), u⟫_ℂ).re + (⟪A u, (A†) u - A u⟫_ℂ).re := by
    rw [scalarQuadraticForm, inner_sub_left, inner_sub_right, Complex.sub_re, Complex.sub_re,
      A.adjoint_inner_right, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    change (⟪C u, u⟫_ℂ).re - (⟪A u, A u⟫_ℂ).re = _
    ring
  rw [hsplit]
  rw [norm_sub_rev (A u) ((A†) u)]
  exact (abs_add_le _ _).trans (add_le_add (abs_re_inner_le _ _) (abs_re_inner_le _ _))

/-- The constant test differs from the squared norm by its identity-action error. -/
theorem abs_scalarQuadraticForm_sub_norm_sq_le (A : H →L[ℂ] H) (u : H) :
    |scalarQuadraticForm A u - ‖u‖ ^ 2| ≤ ‖A u - u‖ * ‖u‖ := by
  have h : scalarQuadraticForm A u - ‖u‖ ^ 2 = (⟪A u - u, u⟫_ℂ).re := by
    rw [scalarQuadraticForm, inner_sub_left, Complex.sub_re,
      ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    rfl
  rw [h]
  exact abs_re_inner_le _ _

variable {E : Type*} [NormedAddCommGroup E] {K : Set E}

/-- The range of the shifted symbol on a compact set is a compact subset of the
positive half-line. -/
theorem compact_range_add_pos {Q : E → ℝ} {t : ℝ} (hK : IsCompact K)
    (hQ : ContinuousOn Q K) (hQ₀ : ∀ x ∈ K, 0 ≤ Q x) (ht : 0 < t) :
    IsCompact ((fun x ↦ Q x + t) '' K) ∧ (fun x ↦ Q x + t) '' K ⊆ Ioi 0 := by
  refine ⟨hK.image_of_continuousOn (hQ.add continuousOn_const), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact add_pos_of_nonneg_of_pos (hQ₀ x hx) ht

variable [NormedSpace ℝ E]

/-- The positive perturbation of a nonnegative smooth symbol has a smooth
square root on the symbol set. -/
theorem contDiffOn_sqrt_add_pos {Q : E → ℝ} {t : ℝ}
    (hQ : ContDiffOn ℝ ∞ Q K) (hQ₀ : ∀ x ∈ K, 0 ≤ Q x) (ht : 0 < t) :
    ContDiffOn ℝ ∞ (fun x ↦ Real.sqrt (Q x + t)) K :=
  (hQ.add contDiffOn_const).sqrt fun x hx ↦ (add_pos_of_nonneg_of_pos (hQ₀ x hx) ht).ne'

variable {ι : Type*} {l : Filter ι} {u : ι → H} {M : ℝ}

/-- If the constant-test action tends to the identity on the uniformly bounded
sequence, its quadratic-form limit is exactly the limit of the squared norms. -/
theorem tendsto_scalarQuadraticForm_one_iff {S : Type*}
    {Op : ι → (S → ℝ) →ₗ[ℝ] (H →L[ℂ] H)}
    (hu : ∀ j, ‖u j‖ ≤ M)
    (hunit : Tendsto (fun j ↦ ‖Op j 1 (u j) - u j‖) l (𝓝 0)) {m : ℝ} :
    Tendsto (fun j ↦ scalarQuadraticForm (Op j 1) (u j)) l (𝓝 m) ↔
      Tendsto (fun j ↦ ‖u j‖ ^ 2) l (𝓝 m) := by
  have herr : Tendsto (fun j ↦ scalarQuadraticForm (Op j 1) (u j) - ‖u j‖ ^ 2) l (𝓝 0) := by
    apply squeeze_zero_norm (a := fun j ↦ ‖Op j 1 (u j) - u j‖ * M)
    · intro j
      rw [Real.norm_eq_abs]
      exact (abs_scalarQuadraticForm_sub_norm_sq_le (Op j 1) (u j)).trans
        (mul_le_mul_of_nonneg_left (hu j) (norm_nonneg _))
    · simpa only [zero_mul] using hunit.mul (tendsto_const_nhds (x := M))
  constructor
  · intro h
    convert h.sub herr using 1
    · ext j
      ring
    · rw [sub_zero]
  · intro h
    convert herr.add h using 1
    · ext j
      ring
    · rw [zero_add]

section

variable [CompleteSpace H]
variable {Op : ι → (K → ℝ) →ₗ[ℝ] (H →L[ℂ] H)}
variable (hu : ∀ j, ‖u j‖ ≤ M)
variable (hunit : Tendsto (fun j ↦ ‖Op j 1 (u j) - u j‖) l (𝓝 0))
variable (hbound : ∀ R : E → ℝ, ContDiffOn ℝ ∞ R K →
  ∃ B : ℝ, 0 ≤ B ∧ ∀ j, ‖Op j (R ∘ Subtype.val) (u j)‖ ≤ B)
variable (hadjoint : ∀ R : E → ℝ, ContDiffOn ℝ ∞ R K →
  Tendsto (fun j ↦ ‖Op j (R ∘ Subtype.val) (u j) - ((Op j (R ∘ Subtype.val))†) (u j)‖)
    l (𝓝 0))
variable (hproduct : ∀ R : E → ℝ, ContDiffOn ℝ ∞ R K →
  Tendsto (fun j ↦ ‖Op j (fun x ↦ R x * R x) (u j) -
    Op j (R ∘ Subtype.val) (Op j (R ∘ Subtype.val) (u j))‖) l (𝓝 0))

include hu hunit hbound hadjoint hproduct

/-- For each fixed positive perturbation t, the unperturbed quadratic
pairing is eventually bounded below by −t M² − ε for every ε > 0. -/
theorem eventually_scalarQuadraticForm_ge_of_nonneg {Q : E → ℝ}
    (hQ : ContDiffOn ℝ ∞ Q K) (hQ₀ : ∀ x ∈ K, 0 ≤ Q x)
    {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ∀ᶠ j in l, -t * M ^ 2 - ε ≤ scalarQuadraticForm (Op j (Q ∘ Subtype.val)) (u j) := by
  let R (x : E) := Real.sqrt (Q x + t)
  have hR : ContDiffOn ℝ ∞ R K := contDiffOn_sqrt_add_pos hQ hQ₀ ht
  have hsquare : (fun x : K ↦ R x * R x) = Q ∘ Subtype.val + t • (1 : K → ℝ) := by
    funext x
    change R x * R x = Q x + t * 1
    rw [mul_one, ← sq, Real.sq_sqrt (add_nonneg (hQ₀ x x.property) ht.le)]
  let A (j : ι) := Op j (R ∘ Subtype.val)
  let C (j : ι) := Op j (fun x ↦ R x * R x)
  obtain ⟨B, _, hAB⟩ := hbound R hR
  let err (j : ι) := ‖C j (u j) - A j (A j (u j))‖ * M +
    B * ‖A j (u j) - ((A j)†) (u j)‖ + t * M * ‖Op j 1 (u j) - u j‖
  have herror : Tendsto err l (𝓝 0) := by
    simpa only [mul_zero, zero_mul, add_zero] using
      (((hproduct R hR).mul (tendsto_const_nhds (x := M))).add
        ((tendsto_const_nhds (x := B)).mul (hadjoint R hR))).add
        ((tendsto_const_nhds (x := t * M)).mul hunit)
  filter_upwards [herror.eventually_lt_const hε] with j hj
  have hC : scalarQuadraticForm (C j) (u j) =
      scalarQuadraticForm (Op j (Q ∘ Subtype.val)) (u j) +
        t * scalarQuadraticForm (Op j 1) (u j) := by
    dsimp only [C]
    rw [hsquare, map_add, map_smul, scalarQuadraticForm_add, scalarQuadraticForm_smul]
  have hs := abs_scalarQuadraticForm_sub_sq_le (A j) (C j) (u j)
  have hsq : -(‖C j (u j) - A j (A j (u j))‖ * M +
      B * ‖A j (u j) - ((A j)†) (u j)‖) ≤ scalarQuadraticForm (C j) (u j) := by
    have he := (abs_le.mp (hs.trans (add_le_add
      (mul_le_mul_of_nonneg_left (hu j) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (hAB j) (norm_nonneg _))))).1
    linarith only [he, sq_nonneg ‖A j (u j)‖]
  have hmass : scalarQuadraticForm (Op j 1) (u j) ≤
      M ^ 2 + ‖Op j 1 (u j) - u j‖ * M := by
    have he := (abs_le.mp (abs_scalarQuadraticForm_sub_norm_sq_le (Op j 1) (u j))).2
    have hnorm := pow_le_pow_left₀ (norm_nonneg (u j)) (hu j) 2
    have hm := mul_le_mul_of_nonneg_left (hu j) (norm_nonneg (Op j 1 (u j) - u j))
    linarith only [he, hnorm, hm]
  have htmass := mul_le_mul_of_nonneg_left hmass ht.le
  change ‖C j (u j) - A j (A j (u j))‖ * M + B * ‖A j (u j) - ((A j)†) (u j)‖ +
    t * M * ‖Op j 1 (u j) - u j‖ < ε at hj
  rw [hC] at hsq
  nlinarith only [htmass, hsq, hj]

/-- At any fixed positive perturbation, the limiting pairing is bounded below
by the negative of the perturbation times the uniform squared norm bound. -/
theorem neg_mul_sq_le_scalarQuadraticForm_limit [l.NeBot] {Q : E → ℝ} {q t : ℝ}
    (hQ : ContDiffOn ℝ ∞ Q K) (hQ₀ : ∀ x ∈ K, 0 ≤ Q x) (ht : 0 < t)
    (hlim : Tendsto (fun j ↦ scalarQuadraticForm (Op j (Q ∘ Subtype.val)) (u j)) l (𝓝 q)) :
    -t * M ^ 2 ≤ q := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hlower := le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    (eventually_scalarQuadraticForm_ge_of_nonneg hu hunit hbound hadjoint hproduct
      hQ hQ₀ ht hε)
  linarith only [hlower]

/-- Every limiting scalar quadratic pairing of a nonnegative smooth symbol is
nonnegative. The limit in the sequence parameter precedes removal of the
positive perturbation. -/
theorem scalarQuadraticForm_limit_nonneg [l.NeBot] {Q : E → ℝ} {q : ℝ}
    (hQ : ContDiffOn ℝ ∞ Q K) (hQ₀ : ∀ x ∈ K, 0 ≤ Q x)
    (hlim : Tendsto (fun j ↦ scalarQuadraticForm (Op j (Q ∘ Subtype.val)) (u j)) l (𝓝 q)) :
    0 ≤ q := by
  have hperturb (t : ℝ) (ht : 0 < t) : -t * M ^ 2 ≤ q := by
    exact neg_mul_sq_le_scalarQuadraticForm_limit hu hunit hbound hadjoint hproduct hQ hQ₀ ht hlim
  have hlimt : Tendsto (fun t : ℝ ↦ -t * M ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [neg_zero, zero_mul] using hid.neg.mul (tendsto_const_nhds (x := M ^ 2))
  exact le_of_tendsto hlimt (eventually_mem_nhdsWithin.mono hperturb)

/-- Pointwise order of smooth symbols passes to the limits of their quadratic pairings. -/
theorem scalarQuadraticForm_limit_le [l.NeBot] {P Q : E → ℝ} {p q : ℝ}
    (hP : ContDiffOn ℝ ∞ P K) (hQ : ContDiffOn ℝ ∞ Q K) (hPQ : ∀ x ∈ K, P x ≤ Q x)
    (hp : Tendsto (fun j ↦ scalarQuadraticForm (Op j (P ∘ Subtype.val)) (u j)) l (𝓝 p))
    (hq : Tendsto (fun j ↦ scalarQuadraticForm (Op j (Q ∘ Subtype.val)) (u j)) l (𝓝 q)) :
    p ≤ q := by
  have hdiff : Tendsto (fun j ↦
      scalarQuadraticForm (Op j ((Q - P) ∘ Subtype.val)) (u j)) l (𝓝 (q - p)) := by
    have heq : ((Q - P) ∘ Subtype.val : K → ℝ) =
        Q ∘ Subtype.val - P ∘ Subtype.val := rfl
    simpa only [heq, map_sub, scalarQuadraticForm_sub] using hq.sub hp
  exact sub_nonneg.mp (scalarQuadraticForm_limit_nonneg hu hunit hbound hadjoint hproduct
    (hQ.sub hP) (fun x hx ↦ sub_nonneg.mpr (hPQ x hx)) hdiff)

/-- The absolute limiting pairing is bounded by any uniform bound on the
absolute symbol value times the limiting squared norm (the constant mass). -/
theorem abs_scalarQuadraticForm_limit_le_mul_mass [l.NeBot] {Q : E → ℝ} {q c m : ℝ}
    (hQ : ContDiffOn ℝ ∞ Q K) (hQc : ∀ x ∈ K, |Q x| ≤ c)
    (hq : Tendsto (fun j ↦ scalarQuadraticForm (Op j (Q ∘ Subtype.val)) (u j)) l (𝓝 q))
    (hm : Tendsto (fun j ↦ ‖u j‖ ^ 2) l (𝓝 m)) : |q| ≤ c * m := by
  have hmass := (tendsto_scalarQuadraticForm_one_iff hu hunit).2 hm
  have hconst (d : ℝ) : Tendsto
      (fun j ↦ scalarQuadraticForm (Op j ((fun _ : E ↦ d) ∘ Subtype.val)) (u j))
      l (𝓝 (d * m)) := by
    have heq : ((fun _ : E ↦ d) ∘ Subtype.val : K → ℝ) = d • (1 : K → ℝ) := by
      funext x
      change d = d * 1
      rw [mul_one]
    simpa only [heq, map_smul, scalarQuadraticForm_smul] using
      (tendsto_const_nhds (x := d)).mul hmass
  have hlower := scalarQuadraticForm_limit_le hu hunit hbound hadjoint hproduct
    contDiffOn_const hQ (fun x hx ↦ (abs_le.mp (hQc x hx)).1) (hconst (-c)) hq
  have hupper := scalarQuadraticForm_limit_le hu hunit hbound hadjoint hproduct
    hQ contDiffOn_const (fun x hx ↦ (abs_le.mp (hQc x hx)).2) hq (hconst c)
  exact abs_le.mpr ⟨by simpa only [neg_mul] using hlower, hupper⟩

end

end NLW
