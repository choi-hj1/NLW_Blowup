module

public import NLW.Acoustic.SeedTorusSquareBounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Covering cutoffs and chart measure domination for the seed family

We construct finite families of smooth compactly supported cutoffs on compact
sets of a finite-dimensional real normed space, and specialize to the closed
trial ball with one Cartesian chart near the axis and finitely many bump
charts supported strictly away from the axis, as well as the product cover
with an angular fundamental rectangle. We also package the boosted-ball and
scaled-cap measure comparisons in the exact `ENNReal.ofReal (D ^ 2) • μ` form
consumed by `norm_seedChartRep_le_of_concrete_slots`.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped BigOperators ContDiff ENNReal Topology

namespace NLW

section SmoothCutoffs

/-- If a finite family of real functions has at least one member equal to `1`
at every point of `K`, then the sum of their squares is at least `1` on `K`. -/
theorem seedCover_one_le_sum_sq_of_exists_eq_one {X ι : Type*} [Fintype ι]
    (χ : ι → X → ℝ) (K : Set X) (h : ∀ x ∈ K, ∃ i, χ i x = 1) :
    ∀ x ∈ K, 1 ≤ ∑ i, (χ i x) ^ 2 := by
  intro x hx
  obtain ⟨i, hi⟩ := h x hx
  calc
    (1 : ℝ) = (χ i x) ^ 2 := by rw [hi, one_pow]
    _ ≤ ∑ j, (χ j x) ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (χ j x)) (Finset.mem_univ i)

/-- A product of two finite families whose sums of squares are at least `1`
again has sum of squares at least `1`. -/
theorem seedCover_one_le_sum_sq_prod {X Y ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (χ₁ : ι₁ → X → ℝ) (χ₂ : ι₂ → Y → ℝ) {x : X} {y : Y}
    (h₁ : 1 ≤ ∑ i, (χ₁ i x) ^ 2) (h₂ : 1 ≤ ∑ j, (χ₂ j y) ^ 2) :
    1 ≤ ∑ p : ι₁ × ι₂, (χ₁ p.1 x * χ₂ p.2 y) ^ 2 := by
  have heq : (∑ p : ι₁ × ι₂, (χ₁ p.1 x * χ₂ p.2 y) ^ 2) =
      (∑ i, (χ₁ i x) ^ 2) * (∑ j, (χ₂ j y) ^ 2) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [heq]
  nlinarith only [h₁, h₂]

/-- On any compact subset `K` of a finite-dimensional real normed space `E`,
there exists a finite family of smooth compactly supported cutoffs built from
`ContDiffBump` functions of inner radius `r` and outer radius `2 * r`, such
that every point of `K` lies in the open ball `ball (c i) r` (hence in the
interior of `closedBall (c i) (2 * r)`) and the sum of squares is at least
`1` throughout `K`. -/
theorem exists_seedCompactCover_cutoffs {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K)
    {r : ℝ} (hr : 0 < r) :
    ∃ (n : ℕ) (c : Fin n → E) (χ : Fin n → E → ℝ),
      (∀ i, ContDiff ℝ ∞ (χ i)) ∧
      (∀ i, HasCompactSupport (χ i)) ∧
      (∀ i x, 0 ≤ χ i x ∧ χ i x ≤ 1) ∧
      (∀ i, support (χ i) = ball (c i) (2 * r)) ∧
      (∀ x ∈ K, ∃ i, x ∈ ball (c i) r ∧ χ i x = 1) ∧
      (∀ x ∈ K, 1 ≤ ∑ i, (χ i x) ^ 2) := by
  classical
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun c : E ↦ ball c r)
    (fun c ↦ isOpen_ball) (fun x _ ↦ mem_iUnion.mpr ⟨x, mem_ball_self hr⟩)
  let e : Fin t.card ≃ t := t.equivFin.symm
  let c : Fin t.card → E := fun i ↦ (e i).val
  let b : Fin t.card → ContDiffBump (0 : E) := fun _ ↦
    { rIn := r
      rOut := 2 * r
      rIn_pos := hr
      rIn_lt_rOut := by linarith }
  let χ : Fin t.card → E → ℝ := fun i x ↦ b i (x - c i)
  have hcont : ∀ i, ContDiff ℝ ∞ (χ i) := fun i ↦
    (b i).contDiff.comp (contDiff_id.sub contDiff_const)
  have hsupp : ∀ i, support (χ i) = ball (c i) (2 * r) := by
    intro i
    ext x
    change x - c i ∈ support (b i) ↔ x ∈ ball (c i) (2 * r)
    rw [(b i).support_eq, mem_ball_iff_norm, mem_ball_iff_norm, sub_zero]
  have hcompact : ∀ i, HasCompactSupport (χ i) := by
    intro i
    refine HasCompactSupport.intro (isCompact_closedBall (c i) (2 * r)) ?_
    intro x hx
    by_contra hne
    have hmem : x ∈ support (χ i) := hne
    rw [hsupp i] at hmem
    exact hx (ball_subset_closedBall hmem)
  have hmem : ∀ x ∈ K, ∃ i, x ∈ ball (c i) r ∧ χ i x = 1 := by
    intro x hx
    obtain ⟨y, hy⟩ := mem_iUnion.mp (ht hx)
    obtain ⟨hyt, hxy⟩ := mem_iUnion.mp hy
    let i := e.symm ⟨y, hyt⟩
    have hci : c i = y := by simp [c, i]
    refine ⟨i, hci.symm ▸ hxy, ?_⟩
    apply (b i).one_of_mem_closedBall
    rw [mem_closedBall_iff_norm, sub_zero, hci]
    exact (mem_ball_iff_norm.mp hxy).le
  refine ⟨t.card, c, χ, hcont, hcompact, fun i x ↦ ⟨(b i).nonneg, (b i).le_one⟩,
    hsupp, hmem, seedCover_one_le_sum_sq_of_exists_eq_one χ K (fun x hx ↦ ?_)⟩
  obtain ⟨i, _, hi⟩ := hmem x hx
  exact ⟨i, hi⟩

/-- **The exact phase inside the cone** (Section 6.1): covering cutoffs on the closed trial ball
`closedBall (0 : Space) R`. The index `none` is the Cartesian chart `hyperbolicChartBump r₀`
centered at the axis `0` (equal to `1` on `closedBall 0 (Real.sinh r₀)`). The finitely many indices
`some i` are smooth compactly supported bump cutoffs whose supports stay strictly away from the axis
`0` and cover the remainder of the closed trial ball. Their sum of squares is at least `1`
everywhere on the ball. -/
theorem exists_seedTrialBall_cover_cutoffs {R r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ (n : ℕ) (c : Fin n → Space) (χ : Option (Fin n) → Space → ℝ),
      χ none = hyperbolicChartBump r₀ ∧
      (∀ i, ContDiff ℝ ∞ (χ i)) ∧
      (∀ i, HasCompactSupport (χ i)) ∧
      (∀ i x, 0 ≤ χ i x ∧ χ i x ≤ 1) ∧
      (∀ j, support (χ (some j)) = ball (c j) (Real.sinh r₀ / 2)) ∧
      (∀ j, 0 ∉ support (χ (some j))) ∧
      (∀ x ∈ closedBall (0 : Space) R,
        (∃ j, x ∈ ball (c j) (Real.sinh r₀ / 4) ∧ χ (some j) x = 1) ∨
        (x ∈ closedBall (0 : Space) (Real.sinh r₀) ∧ χ none x = 1)) ∧
      (∀ x ∈ closedBall (0 : Space) R, 1 ≤ ∑ i, (χ i x) ^ 2) := by
  classical
  have hs : 0 < Real.sinh r₀ := Real.sinh_pos_iff.mpr hr₀
  have hr₁ : 0 < Real.sinh r₀ / 4 := by positivity
  let A : Set Space := closedBall (0 : Space) R \ ball (0 : Space) (Real.sinh r₀)
  have hA : IsCompact A := (isCompact_closedBall (0 : Space) R).diff isOpen_ball
  obtain ⟨t, ht⟩ := hA.elim_finite_subcover
    (fun y : A ↦ ball y.val (Real.sinh r₀ / 4))
    (fun _ ↦ isOpen_ball)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self hr₁⟩)
  let e : Fin t.card ≃ t := t.equivFin.symm
  let c : Fin t.card → Space := fun j ↦ (e j).val.val
  have hc_norm (j : Fin t.card) : Real.sinh r₀ ≤ ‖c j‖ := by
    have hm := (e j).val.property.2
    simpa only [mem_ball_iff_norm, sub_zero, not_lt] using hm
  let b : ContDiffBump (0 : Space) :=
    { rIn := Real.sinh r₀ / 4
      rOut := Real.sinh r₀ / 2
      rIn_pos := hr₁
      rIn_lt_rOut := by linarith }
  let χ : Option (Fin t.card) → Space → ℝ := fun i x ↦
    match i with
    | none => hyperbolicChartBump r₀ x
    | some j => b (x - c j)
  have hcont : ∀ i, ContDiff ℝ ∞ (χ i) := by
    intro i
    cases i with
    | none => exact contDiff_hyperbolicChartBump r₀
    | some j => exact b.contDiff.comp (contDiff_id.sub contDiff_const)
  have hsupp_some (j : Fin t.card) : support (χ (some j)) = ball (c j) (Real.sinh r₀ / 2) := by
    ext x
    change x - c j ∈ support b ↔ x ∈ ball (c j) (Real.sinh r₀ / 2)
    rw [b.support_eq, mem_ball_iff_norm, mem_ball_iff_norm, sub_zero]
  have hcompact : ∀ i, HasCompactSupport (χ i) := by
    intro i
    cases i with
    | none =>
      refine HasCompactSupport.intro (isCompact_closedBall (0 : Space) (2 * Real.sinh r₀)) ?_
      intro x hx
      by_contra hne
      have hmem : x ∈ support (hyperbolicChartBump r₀) := hne
      rw [support_hyperbolicChartBump hr₀] at hmem
      exact hx (ball_subset_closedBall hmem)
    | some j =>
      refine HasCompactSupport.intro (isCompact_closedBall (c j) (Real.sinh r₀ / 2)) ?_
      intro x hx
      by_contra hne
      have hmem : x ∈ support (χ (some j)) := hne
      rw [hsupp_some j] at hmem
      exact hx (ball_subset_closedBall hmem)
  have hbounds : ∀ i x, 0 ≤ χ i x ∧ χ i x ≤ 1 := by
    intro i x
    cases i with
    | none => exact ⟨unitChartBump.nonneg, unitChartBump.le_one⟩
    | some _ => exact ⟨b.nonneg, b.le_one⟩
  have hzero_out : ∀ j, 0 ∉ support (χ (some j)) := by
    intro j hj
    rw [hsupp_some j, mem_ball_iff_norm, zero_sub, norm_neg] at hj
    linarith only [hc_norm j, hj, hs]
  have hcov : ∀ x ∈ closedBall (0 : Space) R,
      (∃ j, x ∈ ball (c j) (Real.sinh r₀ / 4) ∧ χ (some j) x = 1) ∨
      (x ∈ closedBall (0 : Space) (Real.sinh r₀) ∧ χ none x = 1) := by
    intro x hx
    by_cases hax : x ∈ ball (0 : Space) (Real.sinh r₀)
    · right
      have hcl : x ∈ closedBall (0 : Space) (Real.sinh r₀) := ball_subset_closedBall hax
      have hxn : ‖x‖ ≤ Real.sinh r₀ := by simpa only [mem_closedBall_iff_norm, sub_zero] using hcl
      exact ⟨hcl, hyperbolicChartBump_eq_one hr₀ hxn⟩
    · left
      have hxA : x ∈ A := ⟨hx, hax⟩
      obtain ⟨y, hy⟩ := mem_iUnion.mp (ht hxA)
      obtain ⟨hyt, hxy⟩ := mem_iUnion.mp hy
      let j := e.symm ⟨y, hyt⟩
      have hcj : c j = y.val := by simp [c, j]
      refine ⟨j, hcj.symm ▸ hxy, ?_⟩
      apply b.one_of_mem_closedBall
      rw [mem_closedBall_iff_norm, sub_zero, hcj]
      exact (mem_ball_iff_norm.mp hxy).le
  refine ⟨t.card, c, χ, rfl, hcont, hcompact, hbounds, hsupp_some, hzero_out, hcov,
    seedCover_one_le_sum_sq_of_exists_eq_one χ (closedBall 0 R) (fun x hx ↦ ?_)⟩
  rcases hcov x hx with ⟨j, _, hj⟩ | ⟨_, h0⟩
  · exact ⟨some j, hj⟩
  · exact ⟨none, h0⟩

/-- **The exact phase inside the cone** (Section 6.1): product cover of a compact angular rectangle
`Icc 0 L₁ ×ˢ Icc 0 L₂` times the closed trial ball `closedBall (0 : Space) R`. Every point lies in
the interior of a compact product patch `Kc p`, and the sum of squares of the smooth compactly
supported product cutoffs is at least `1` everywhere on the product. -/
theorem exists_seedTorusBall_cover_cutoffs {L₁ L₂ R r₀ rθ : ℝ}
    (hr₀ : 0 < r₀) (hrθ : 0 < rθ) :
    ∃ (nθ n : ℕ) (Kc : Fin nθ × Option (Fin n) → Set ((ℝ × ℝ) × Space))
      (χ : Fin nθ × Option (Fin n) → (ℝ × ℝ) × Space → ℝ),
      (∀ p, IsCompact (Kc p)) ∧
      (∀ p, ContDiff ℝ ∞ (χ p)) ∧
      (∀ p, HasCompactSupport (χ p)) ∧
      (∀ p z, 0 ≤ χ p z ∧ χ p z ≤ 1) ∧
      (∀ θ ∈ Icc (0 : ℝ) L₁ ×ˢ Icc (0 : ℝ) L₂, ∀ x ∈ closedBall (0 : Space) R,
        ∃ p, (θ, x) ∈ interior (Kc p)) ∧
      (∀ θ ∈ Icc (0 : ℝ) L₁ ×ˢ Icc (0 : ℝ) L₂, ∀ x ∈ closedBall (0 : Space) R,
        1 ≤ ∑ p, (χ p (θ, x)) ^ 2) := by
  let Kθ : Set (ℝ × ℝ) := Icc 0 L₁ ×ˢ Icc 0 L₂
  have hKθ : IsCompact Kθ := isCompact_Icc.prod isCompact_Icc
  obtain ⟨nθ, cθ, χθ, hcontθ, hcompθ, hbdθ, hsuppθ, hcovθ, hsumθ⟩ :=
    exists_seedCompactCover_cutoffs hKθ hrθ
  obtain ⟨n, c, χx, hχ0, hcontx, hcompx, hbdx, hsuppx, _, hcovx, hsumx⟩ :=
    exists_seedTrialBall_cover_cutoffs (R := R) hr₀
  let Kx : Option (Fin n) → Set Space := fun i ↦
    match i with
    | none => closedBall (0 : Space) (2 * Real.sinh r₀)
    | some j => closedBall (c j) (Real.sinh r₀ / 2)
  let Kc : Fin nθ × Option (Fin n) → Set ((ℝ × ℝ) × Space) := fun p ↦
    closedBall (cθ p.1) (2 * rθ) ×ˢ Kx p.2
  let χ : Fin nθ × Option (Fin n) → (ℝ × ℝ) × Space → ℝ := fun p z ↦
    χθ p.1 z.1 * χx p.2 z.2
  have hKcomp : ∀ p, IsCompact (Kc p) := fun p ↦ by
    refine (isCompact_closedBall _ _).prod ?_
    cases p.2 <;> exact isCompact_closedBall _ _
  have hcont : ∀ p, ContDiff ℝ ∞ (χ p) := fun p ↦
    ((hcontθ p.1).comp contDiff_fst).mul ((hcontx p.2).comp contDiff_snd)
  have hcomp : ∀ p, HasCompactSupport (χ p) := fun p ↦ by
    refine HasCompactSupport.intro (hKcomp p) ?_
    intro z hz
    by_contra hne
    have hm : χθ p.1 z.1 ≠ 0 ∧ χx p.2 z.2 ≠ 0 := mul_ne_zero_iff.mp hne
    have h1 : z.1 ∈ closedBall (cθ p.1) (2 * rθ) := by
      have : z.1 ∈ support (χθ p.1) := hm.1
      rw [hsuppθ p.1] at this
      exact ball_subset_closedBall this
    have h2 : z.2 ∈ Kx p.2 := by
      cases hp : p.2 with
      | none =>
        have hnz : χx none z.2 ≠ 0 := by simpa only [hp] using hm.2
        have : z.2 ∈ support (hyperbolicChartBump r₀) := by rwa [← hχ0]
        rw [support_hyperbolicChartBump hr₀] at this
        exact ball_subset_closedBall this
      | some j =>
        have hnz : χx (some j) z.2 ≠ 0 := by simpa only [hp] using hm.2
        have : z.2 ∈ support (χx (some j)) := hnz
        rw [hsuppx j] at this
        exact ball_subset_closedBall this
    exact hz ⟨h1, h2⟩
  have hbd : ∀ p z, 0 ≤ χ p z ∧ χ p z ≤ 1 := fun p z ↦
    ⟨mul_nonneg (hbdθ p.1 z.1).1 (hbdx p.2 z.2).1,
      (mul_le_mul_of_nonneg_right (hbdθ p.1 z.1).2 (hbdx p.2 z.2).1).trans
        (by simpa only [one_mul] using (hbdx p.2 z.2).2)⟩
  have hcov : ∀ θ ∈ Kθ, ∀ x ∈ closedBall (0 : Space) R, ∃ p, (θ, x) ∈ interior (Kc p) := by
    intro θ hθ x hx
    obtain ⟨iθ, hiθ, _⟩ := hcovθ θ hθ
    have hθ_int : θ ∈ interior (closedBall (cθ iθ) (2 * rθ)) :=
      interior_maximal ball_subset_closedBall isOpen_ball
        (ball_subset_ball (by linarith) hiθ)
    rcases hcovx x hx with ⟨j, hj, _⟩ | ⟨hx0, _⟩
    · have hs : 0 < Real.sinh r₀ := Real.sinh_pos_iff.mpr hr₀
      have hx_int : x ∈ interior (Kx (some j)) :=
        interior_maximal ball_subset_closedBall isOpen_ball
          (ball_subset_ball (by linarith) hj)
      refine ⟨(iθ, some j), ?_⟩
      rw [interior_prod_eq]
      exact ⟨hθ_int, hx_int⟩
    · have hs : 0 < Real.sinh r₀ := Real.sinh_pos_iff.mpr hr₀
      have hx_ball : x ∈ ball (0 : Space) (2 * Real.sinh r₀) :=
        closedBall_subset_ball (by linarith) hx0
      have hx_int : x ∈ interior (Kx none) :=
        interior_maximal ball_subset_closedBall isOpen_ball hx_ball
      refine ⟨(iθ, none), ?_⟩
      rw [interior_prod_eq]
      exact ⟨hθ_int, hx_int⟩
  have hsum : ∀ θ ∈ Kθ, ∀ x ∈ closedBall (0 : Space) R,
      1 ≤ ∑ p, (χ p (θ, x)) ^ 2 :=
    fun θ hθ x hx ↦ seedCover_one_le_sum_sq_prod χθ χx (hsumθ θ hθ) (hsumx x hx)
  exact ⟨nθ, n, Kc, χ, hKcomp, hcont, hcomp, hbd, hcov, hsum⟩

end SmoothCutoffs

section MeasureDomination

/-- Pull back a measure domination inequality along a measurable chart
embedding `Φ` into the product domain, returning the exact
`ENNReal.ofReal (D ^ 2) • μ` form consumed by
`norm_seedChartRep_le_of_concrete_slots`. -/
theorem seed_map_comp_le_ofReal_sq_smul
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μX : Measure X} {μY : Measure Y} {μZ : Measure Z}
    {Φ : X → Y} {S : Y → Z} (hΦ : Measurable Φ) (hS : Measurable S)
    {K D : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hΦm : Measure.map Φ μX ≤ ENNReal.ofReal K • μY)
    (hSm : Measure.map S μY ≤ ENNReal.ofReal (D ^ 2) • μZ) :
    Measure.map (S ∘ Φ) μX ≤ ENNReal.ofReal ((Real.sqrt K * D) ^ 2) • μZ := by
  have hsq : (Real.sqrt K * D) ^ 2 = K * D ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hK]
  rw [hsq, ENNReal.ofReal_mul hK, mul_smul, ← Measure.map_map hS hΦ]
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.map_apply hS hs, smul_apply, smul_eq_mul]
  calc
    (Measure.map Φ μX) (S ⁻¹' s) ≤ (ENNReal.ofReal K • μY) (S ⁻¹' s) :=
      Measure.le_iff.mp hΦm _ (hS hs)
    _ = ENNReal.ofReal K * (Measure.map S μY) s := by
      rw [smul_apply, smul_eq_mul, Measure.map_apply hS hs]
    _ ≤ ENNReal.ofReal K * (ENNReal.ofReal (D ^ 2) • μZ) s :=
      mul_le_mul_of_nonneg_left (Measure.le_iff.mp hSm s hs) zero_le
    _ = ENNReal.ofReal K * (ENNReal.ofReal (D ^ 2) * μZ s) := rfl

/-- Boosted Cartesian ball chart measure domination with an auxiliary `SFinite`
measure (such as the two torus angles), written in the exact
`ENNReal.ofReal (D ^ 2) • μ` form consumed by
`norm_seedChartRep_le_of_concrete_slots`. -/
theorem seed_map_boosted_ball_prod_le_ofReal_sq_smul
    {Θ : Type*} [MeasurableSpace Θ] (ρ : Measure Θ) [SFinite ρ]
    (ε : ℝ) (N : ℕ) {ψ : ℝ → ℝ} (hψ : ∀ s, 0 ≤ ψ s) (hmψ : Measurable ψ) (c : Space)
    {r B A : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hB : 0 ≤ B)
    (hscale : B * ((2 * r) * Real.cosh 2) ≤ A)
    (hd : ∀ y ∈ closedBall (0 : Space) (Real.sinh (2 * r)),
      DifferentiableAt ℝ (fun u ↦ Real.log
        (hyperbolicBallRho ε N ψ (‖c‖⁻¹ • c) (joinedHyperboloidBoost u (-c)))) y)
    (hgrad : ∀ y ∈ closedBall (0 : Space) (Real.sinh (2 * r)),
      ‖fderiv ℝ (fun u ↦ Real.log
        (hyperbolicBallRho ε N ψ (‖c‖⁻¹ • c) (joinedHyperboloidBoost u (-c)))) y‖ ≤ B) :
    let D := Real.sqrt (Real.cosh (2 * r) * Real.exp A)
    Measure.map (Prod.map (fun y ↦ joinedHyperboloidBoost y (-c)) (id : Θ → Θ))
      ((volume.restrict (closedBall (0 : Space) (Real.sinh (2 * r)))).prod ρ) ≤
      ENNReal.ofReal (D ^ 2) •
        (((hyperbolicChartVolume.restrict (hyperbolicChartClosedBall c (2 * r))).withDensity
          (fun y ↦ ENNReal.ofReal (hyperbolicBallRho ε N ψ (‖c‖⁻¹ • c) y))).prod ρ) := by
  dsimp only
  have hnonneg : 0 ≤ Real.cosh (2 * r) * Real.exp A :=
    mul_nonneg (Real.cosh_pos _).le (Real.exp_pos _).le
  rw [Real.sq_sqrt hnonneg]
  exact seed_map_prod_chart_le_smul ρ
    (contDiff_joinedHyperboloidBoost_fixed (-c)).continuous.measurable
    (seed_map_boosted_ball_le_weighted ε N hψ hmψ c hr hr1 hB hscale hd hgrad)

/-- Scaled radial-angular cap chart measure domination with an auxiliary
`SFinite` measure (such as the radial variable and the two torus angles),
written in the exact `ENNReal.ofReal (D ^ 2) • μ` form consumed by
`norm_seedChartRep_le_of_concrete_slots`. -/
theorem seed_map_scaled_cap_prod_le_ofReal_sq_smul
    {Θ : Type*} [MeasurableSpace Θ] (ρ : Measure Θ) [SFinite ρ]
    {ε ℓ α θ : ℝ} (N : ℕ) (hε : 0 ≤ ε) (hJ : 0 < radialOuterRadius ε ℓ α)
    (hθ : 0 ≤ θ) (hθπ : θ < Real.pi / 2) (p : UnitSphere) :
    let J := radialOuterRadius ε ℓ α
    let H := ε ^ N * Real.exp ((1 - ε ^ 3) * radialXi α (ε ^ 2 * ℓ) (radialCut ε))
    let D := Real.sqrt (1 + (H * θ) ^ 2)
    Measure.map (Prod.map (frameChartDirection p J) (id : Θ → Θ))
      ((volume.restrict (frameChartDisk (J * Real.sin θ))).prod ρ) ≤
      ENNReal.ofReal (D ^ 2) •
        ((((physicalSphereArea J).restrict (physicalRoundDisk p J (J * Real.sin θ))).withDensity
          (fun w ↦ ENNReal.ofReal (radialOuterRho ε ℓ α N p w))).prod ρ) := by
  dsimp only
  have hnonneg : 0 ≤ 1 + (ε ^ N * Real.exp ((1 - ε ^ 3) *
      radialXi α (ε ^ 2 * ℓ) (radialCut ε)) * θ) ^ 2 := by positivity
  rw [Real.sq_sqrt hnonneg]
  exact seed_map_prod_chart_le_smul ρ (measurable_frameChartDirection p _)
    (seed_map_scaled_cap_le_weighted N hε hJ hθ hθπ p)

/-- An affine scaling map `y ↦ a + s • y` (`s > 0`) carrying a measurable
subset `U` into `B` pushes `volume.restrict U` forward to at most
`ENNReal.ofReal ((s ^ finrank ℝ E)⁻¹) • volume.restrict B`. -/
theorem seed_map_affine_restrict_le_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    (a : E) {s : ℝ} (hs : 0 < s) {U B : Set E} (hB : MeasurableSet B)
    (hsub : ∀ y ∈ U, a + s • y ∈ B) :
    Measure.map (fun y : E ↦ a + s • y) (volume.restrict U) ≤
      ENNReal.ofReal ((s ^ Module.finrank ℝ E)⁻¹) • volume.restrict B := by
  let T : E → E := fun y ↦ a + s • y
  have hT : Measurable T := (continuous_const.add (continuous_const.smul continuous_id)).measurable
  apply Measure.le_iff.mpr
  intro t ht
  rw [Measure.map_apply hT ht, Measure.restrict_apply (hT ht),
    smul_apply, smul_eq_mul, Measure.restrict_apply ht]
  have hpre : T ⁻¹' t ∩ U ⊆ T ⁻¹' (t ∩ B) := by
    intro y ⟨hyt, hyU⟩
    exact ⟨hyt, hsub y hyU⟩
  calc
    volume (T ⁻¹' t ∩ U) ≤ volume (T ⁻¹' (t ∩ B)) := measure_mono hpre
    _ = volume ((s • ·) ⁻¹' ((a + ·) ⁻¹' (t ∩ B))) := rfl
    _ = ENNReal.ofReal |(s ^ Module.finrank ℝ E)⁻¹| * volume ((a + ·) ⁻¹' (t ∩ B)) := by
      rw [Measure.addHaar_preimage_smul volume hs.ne']
    _ = ENNReal.ofReal ((s ^ Module.finrank ℝ E)⁻¹) * volume (t ∩ B) := by
      rw [abs_of_pos (inv_pos.mpr (pow_pos hs _)), measure_preimage_add]

end MeasureDomination

end NLW
