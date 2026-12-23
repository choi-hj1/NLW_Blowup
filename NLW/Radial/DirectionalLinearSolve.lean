module

public import NLW.Radial.ApriorSolveLimit
public import NLW.Radial.DirectionalLinearSpace

import NLW.Radial.ApriorSolve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The directional solution operator at fixed parameters

Section 5.6. Suppose that the a priori estimate from the sources with `m` to the fields with `m + 1`
directional derivatives holds on the smooth joined fields for the operators with the directional
averages, uniformly for the coefficients `s P₁`, `s E`, `0 ≤ s ≤ 1`, and for the widths `0 ≤ τ ≤
1/200`. Suppose also that the unperturbed operator is injective on the smooth joined fields, and
that the hypotheses of `nonempty_directionalJoinedLinear` hold. For `τ > 0` the perturbation is
bounded without loss of derivatives, and the equation is solved by continuation in `s`. No
compactness is used. For `τ → 0` the operators converge in norm, and the solutions converge weakly.
The limit is a solution operator with the same bound for the operator without averages, in the sense
of the closure of its graph.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

section Abstract

variable {Z X Y W : Type*} [AddCommGroup Z] [Module ℝ Z] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Section 5.6, `τ > 0`, in Banach spaces. The maps `e` and `b` send a smooth field to its jet and
to the source of the unperturbed operator, both with dense range, and `f` is the perturbation,
bounded by the jet of the field. If the a priori estimate with the constant `C` holds for `b + s f`,
`0 ≤ s ≤ 1`, then the equation `L u = κ g` has a bounded solution operator with the same constant,
where the bounded map `L` is given on the jets by `L (e z) = κ (b z + f z)`. -/
theorem exists_line_solve_of_dense [CompleteSpace X] [CompleteSpace Y] {e : Z →ₗ[ℝ] X} {b f : Z →ₗ[ℝ] Y}
    (he : DenseRange e) (hb : DenseRange b) {C D : ℝ} (hC : 0 ≤ C) (hf : ∀ z, ‖f z‖ ≤ D * ‖e z‖)
    (hest : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, ‖e z‖ ≤ C * ‖b z + s • f z‖) {L : X →L[ℝ] W} {κ : Y →L[ℝ] W}
    (hL : ∀ z, L (e z) = κ (b z + f z)) :
    ∃ S : Y →L[ℝ] X, (∀ g, ‖S g‖ ≤ C * ‖g‖) ∧ ∀ g, L (S g) = κ g := by
  let G : Y →L[ℝ] X := e.extendOfNorm b
  have hG (z : Z) : G (b z) = e z := LinearMap.extendOfNorm_eq hb ⟨C, fun z => by
    have h := hest 0 ⟨le_rfl, zero_le_one⟩ z
    rwa [zero_smul, add_zero] at h⟩ z
  let T : X →L[ℝ] Y := f.extendOfNorm e
  have hT (z : Z) : T (e z) = f z := LinearMap.extendOfNorm_eq he ⟨D, hf⟩ z
  obtain ⟨S, hS, hS'⟩ := exists_solve_of_apriori G T (K := C) hC hb fun s hs y hy => by
    obtain ⟨z, rfl⟩ := hy
    rw [hG, hT]
    exact hest s hs z
  refine ⟨G.comp S, hS', fun g => ?_⟩
  have h₁ (y : Y) : L (G y) = κ (y + T (G y)) := by
    refine hb.induction_on (p := fun y => L (G y) = κ (y + T (G y))) y (isClosed_eq ?_ ?_) fun z => ?_
    · exact L.continuous.comp G.continuous
    · exact κ.continuous.comp (continuous_id.add (T.continuous.comp G.continuous))
    · rw [hG, hT, hL]
  have h₂ := h₁ (S g)
  rwa [hS g] at h₂

/-- Bounded maps which differ from `A₀` by `O(τ)` converge to `A₀` in norm as `τ → 0`. -/
private theorem tendsto_of_norm_sub_le {A : ℝ → X →L[ℝ] W} {A₀ : X →L[ℝ] W} {C : ℝ}
    (h : ∀ᶠ τ : ℝ in 𝓝[>] 0, ‖A τ - A₀‖ ≤ C * τ) : Tendsto A (𝓝[>] 0) (𝓝 A₀) := by
  have hlim : Tendsto (fun τ : ℝ => C * τ) (𝓝 0) (𝓝 (C * 0)) :=
    (continuous_const.mul continuous_id).tendsto 0
  rw [mul_zero] at hlim
  exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun τ =>
    norm_nonneg _) h (hlim.mono_left nhdsWithin_le_nhds))

/-- The combination of two elements of a subspace whose values are those of a linear map. -/
private theorem coe_add_smul_eq {P : Submodule ℝ W} (j : Z →ₗ[ℝ] W) {a b : P} {x y : Z} (ha : (a : W) = j x)
    (hb : (b : W) = j y) (s : ℝ) : ((a + s • b : P) : W) = j (x + s • y) := by
  rw [Submodule.coe_add, Submodule.coe_smul, ha, hb, map_add, map_smul]

private theorem norm_eq_of_coe {P : Submodule ℝ W} {a : P} {x : W} (h : (a : W) = x) : ‖a‖ = ‖x‖ := by
  rw [← h]
  rfl

private theorem sub_apply_eq {A A' : X →L[ℝ] W} {u : X} {a a' : W} (h : A u = a) (h' : A' u = a') :
    (A - A') u = a - a' := by
  rw [← h, ← h']
  rfl

/-- A bound on a dense set of jets gives the bound of the operator norm. -/
private theorem opNorm_le_of_dense {e : Z →ₗ[ℝ] X} (he : DenseRange e) (A : X →L[ℝ] W) {D : ℝ}
    (hD : 0 ≤ D) (h : ∀ z, ‖A (e z)‖ ≤ D * ‖e z‖) : ‖A‖ ≤ D :=
  ContinuousLinearMap.opNorm_le_bound _ hD fun u => he.induction_on (p := fun u => ‖A u‖ ≤ D * ‖u‖) u
    (isClosed_le A.continuous.norm (continuous_const.mul continuous_norm)) h

end Abstract

namespace JoinedParams

variable {q : JoinedParams} {m : ℕ}

section Closed

/-- The bounded extension to the fields with `k` directional derivatives of an operator on the smooth
joined fields, with values in the slots of order zero. It is determined by the operator when this is
bounded in the norm of the directional jets. -/
@[expose] noncomputable def lineClosed (q : JoinedParams) (M : Ball × Smooth →ₗ[ℝ] Ball × Smooth)
    (k : ℕ) : q.LineField k →L[ℝ] q.LineSlots 0 :=
  joinedLinearExtend (V := q.fieldSpace) (q.lineFieldJet k) (q.lineJet 0 ∘ₗ M ∘ₗ q.fieldSpace.subtype)

theorem lineClosed_baseField {M : Ball × Smooth →ₗ[ℝ] Ball × Smooth} {k : ℕ} {C : ℝ}
    (h : ∀ z : q.fieldSpace, ‖q.lineJet 0 (M z)‖ ≤ C * ‖q.lineFieldJet k z‖) (z : q.fieldSpace) :
    q.lineClosed M k (q.lineBaseField k z) = q.lineJet 0 (M z) :=
  joinedLinearExtend_jet (V := q.fieldSpace) (C := C) h z

theorem norm_lineClosed_sub_le {M M' : Ball × Smooth →ₗ[ℝ] Ball × Smooth} {k : ℕ} {C C' D : ℝ}
    (h : ∀ z : q.fieldSpace, ‖q.lineJet 0 (M z)‖ ≤ C * ‖q.lineFieldJet k z‖)
    (h' : ∀ z : q.fieldSpace, ‖q.lineJet 0 (M' z)‖ ≤ C' * ‖q.lineFieldJet k z‖) (hD : 0 ≤ D)
    (hd : ∀ z : q.fieldSpace, ‖q.lineJet 0 (M z - M' z)‖ ≤ D * ‖q.lineFieldJet k z‖) :
    ‖q.lineClosed M k - q.lineClosed M' k‖ ≤ D :=
  opNorm_le_of_dense (q.denseRange_lineBaseField k) _ hD fun z => by
    have e : (q.lineClosed M k - q.lineClosed M' k) (q.lineBaseField k z) =
        q.lineJet 0 (M z - M' z) :=
      (sub_apply_eq (lineClosed_baseField h z) (lineClosed_baseField h' z)).trans
        ((q.lineJet 0).map_sub _ _).symm
    rw [e]
    exact hd z

end Closed

/-- Section 5.6, `τ > 0`, in the directional norms: let `V` map the smooth joined fields to the
smooth joined sources, with a bound from the directional jets of order `m + 1` to those of order
`m`. If the a priori estimate with the constant `C ≥ 0` holds for the unperturbed operator plus `s
V`, `0 ≤ s ≤ 1`, if the unperturbed operator is injective on the smooth joined fields, and if the
operator with `V` is bounded from the jets of order `m + 1` to `L²`, then the equation with `V` has
a bounded solution operator with the same constant. The equation is read in the slots of order zero,
for the bounded extension of the operator. -/
theorem exists_line_solve_perturbed (hinj : q.BaseInjective) {V : Ball × Smooth →ₗ[ℝ] Ball × Smooth}
    (hV : ∀ z ∈ q.fieldSpace, V z ∈ q.sourceSpace) {C D D₀ : ℝ} (hC : 0 ≤ C)
    (hb : ∀ z : q.fieldSpace, ‖q.lineJet m (V z)‖ ≤ D * ‖q.lineFieldJet (m + 1) z‖)
    (hest : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : q.fieldSpace,
      ‖q.lineFieldJet (m + 1) z‖ ≤ C * ‖q.lineJet m (q.baseOperator z + s • V z)‖)
    (h₀ : ∀ z : q.fieldSpace,
      ‖q.lineJet 0 ((q.baseOperator + V) z)‖ ≤ D₀ * ‖q.lineFieldJet (m + 1) z‖) :
    ∃ S : q.LineSource m →L[ℝ] q.LineField (m + 1), (∀ g, ‖S g‖ ≤ C * ‖g‖) ∧
      ∀ g, q.lineClosed (q.baseOperator + V) (m + 1) (S g) =
        ((q.lineLower m).comp (q.LineSource m).subtypeL) g := by
  let f : q.fieldSpace →ₗ[ℝ] q.LineSource m :=
    q.lineSourceOf m ∘ₗ (V ∘ₗ q.fieldSpace.subtype).codRestrict q.sourceSpace fun z => hV z z.2
  have hfcoe (z : q.fieldSpace) : (f z : q.LineSlots m) = q.lineJet m (V z) := rfl
  have hsource (s : ℝ) (z : q.fieldSpace) :
      ((q.lineBaseSource m z + s • f z : q.LineSource m) : q.LineSlots m) =
        q.lineJet m (q.baseOperator z + s • V z) :=
    coe_add_smul_eq (q.lineJet m) (q.coe_lineBaseSource m z) (hfcoe z) s
  have hfield (z : q.fieldSpace) : ‖q.lineBaseField (m + 1) z‖ = ‖q.lineFieldJet (m + 1) z‖ :=
    norm_joinedHigherSourceOf (V := q.fieldSpace) (q.lineFieldJet (m + 1)) z
  have k₁ (z : q.fieldSpace) : ‖f z‖ ≤ D * ‖q.lineBaseField (m + 1) z‖ := by
    rw [hfield, norm_eq_of_coe (hfcoe z)]
    exact hb z
  have k₂ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : q.fieldSpace,
      ‖q.lineBaseField (m + 1) z‖ ≤ C * ‖q.lineBaseSource m z + s • f z‖ := fun s hs z => by
    rw [hfield, norm_eq_of_coe (hsource s z)]
    exact hest s hs z
  have k₃ (z : q.fieldSpace) : q.lineClosed (q.baseOperator + V) (m + 1) (q.lineBaseField (m + 1) z) =
      ((q.lineLower m).comp (q.LineSource m).subtypeL) (q.lineBaseSource m z + f z) := by
    have h₂ := hsource 1 z
    rw [one_smul, one_smul] at h₂
    refine (lineClosed_baseField h₀ z).trans ?_
    refine Eq.trans ?_ (congrArg (q.lineLower m) h₂).symm
    exact (q.lineLower_jet m _).symm
  exact exists_line_solve_of_dense (q.denseRange_lineBaseField (m + 1))
    (q.denseRange_lineBaseSource hinj m) hC k₁ k₂ k₃

/-- The bounded extension of the operator without averages lies in the closure of the graph. -/
private theorem mem_lineGraph {P₁ : Smooth} {E : JoinedSmallOperator} {k : ℕ}
    {T₀ : q.LineField k →L[ℝ] q.LineSlots 0}
    (hT₀ : ∀ z, T₀ (q.lineBaseField k z) = q.lineJet 0 (q.smoothOperator P₁ E 0 0 z)) (u : q.LineField k) :
    ((u : q.LineSlots k), T₀ u) ∈ q.lineGraph P₁ E k := by
  refine (q.denseRange_lineBaseField k).induction_on
    (p := fun u : q.LineField k => ((u : q.LineSlots k), T₀ u) ∈ q.lineGraph P₁ E k) u
      (isClosed_closure.preimage (continuous_subtypeVal.prodMk T₀.continuous)) fun z => ?_
  rw [hT₀]
  exact subset_closure ⟨z, rfl⟩

/-- Proposition 5.3(ii), (5.13), at fixed parameters. Let the parameters satisfy
`JoinedLinearOrderRange`, `SmallTransferRange m` and `|Ω₁| + |Ω₂| ≤ 1`. Let the large coefficient
`P₁` be periodic and supported in `1/2 ≤ κ ≤ K/2`, and let the coefficients of `E` be periodic and,
on the outer interval, vanish for `κ < 1/4`. Assume that the unperturbed operator is injective on
the smooth joined fields, and that for `0 ≤ τ ≤ 1/200` and `0 ≤ s ≤ 1` the norm of the directional
jet of order `m + 1 ≥ 3` of every smooth joined field is at most `C ≥ 0` times the one of order `m`
of the operator with the directional averages of width `τ` and the coefficients `s P₁`, `s E`,
applied to the field. Then there is a directional solution operator of order `m` with the constant
`C` for the operator without averages. -/
theorem nonempty_directionalJoinedLinear (hm : 2 ≤ m) (hq : JoinedLinearOrderRange q)
    (ht : SmallTransferRange m q) (hΩ : |q.Ω.1| + |q.Ω.2| ≤ 1) {P₁ : Smooth} (hP₁ : P₁ ∈ smallPeriodic)
    (hP : JoinedRadialSupport (Icc (-(1 / 2) / q.ε) ((q.K / 2 - 1) / q.ε)) P₁) {E : JoinedSmallOperator}
    (hE : E.OuterForall (· ∈ smallPeriodic)) (hE' : E.BallForall (· ∈ joinedLinearBallPeriodic))
    (hE₀ : E.OuterForall fun e => ∀ z : Outer, 1 + q.ε * z.1 < 1 / 4 → (e : Outer → ℝ) z = 0)
    (hinj : q.BaseInjective) {C : ℝ} (hC : 0 ≤ C)
    (hest : ∀ τ ∈ Icc (0 : ℝ) (1 / 200), ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : q.fieldSpace,
      ‖q.lineFieldJet (m + 1) z‖ ≤ C * ‖q.lineJet m (q.directionalOperator (s • P₁) (s • E) τ 0 z)‖) :
    Nonempty (DirectionalJoinedLinear q P₁ E m C) := by
  obtain ⟨A, hA, hnorm⟩ := q.exists_lineNorm_le (m + 1)
  obtain ⟨B, hB, hbase⟩ := q.exists_baseOperator_line_le
  obtain ⟨D, hD, hsub⟩ := exists_directionalPart_sub_le hq ht hΩ hP₁ hP hE hE' hE₀
  let M (τ : ℝ) : Ball × Smooth →ₗ[ℝ] Ball × Smooth := q.baseOperator + q.directionalPart P₁ E τ
  have hMop (τ : ℝ) : M τ = q.directionalOperator P₁ E τ 0 := add_sub_cancel _ _
  have hmono {k : ℕ} (hk : k ≤ m + 1) (z : q.fieldSpace) :
      q.lineNorm k z ≤ A * ‖q.lineFieldJet (m + 1) z‖ :=
    (add_le_add (q.lineBallNorm_mono hk _) (q.lineOuterNorm_mono hk _)).trans (hnorm z)
  -- the perturbation at a fixed width without loss of derivatives
  have hpart {τ : ℝ} (hτ : τ ∈ Ioc (0 : ℝ) (1 / 200)) : ∃ D : ℝ, 0 ≤ D ∧ ∀ z : q.fieldSpace,
      ‖q.lineJet m (q.directionalPart P₁ E τ z)‖ ≤ D * ‖q.lineFieldJet (m + 1) z‖ := by
    obtain ⟨D, hD, h⟩ := exists_directionalPart_le hq ht hΩ hP₁ hP hE hE' hE₀ hτ
    refine ⟨D * A, mul_nonneg hD hA, fun z => ((q.norm_lineJet_le m _).trans (h z z.2)).trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hmono le_rfl z) hD
  -- the operators in the slots of order zero
  have hdiff {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) (1 / 200)) (z : q.fieldSpace) :
      ‖q.lineJet 0 (M τ z - M 0 z)‖ ≤ D * A * τ * ‖q.lineFieldJet (m + 1) z‖ := by
    have e : M τ z - M 0 z = q.directionalPart P₁ E τ z - q.directionalPart P₁ E 0 z :=
      add_sub_add_left_eq_sub _ _ _
    rw [e]
    refine ((q.norm_lineJet_le 0 _).trans (hsub τ hτ z z.2)).trans ?_
    refine (mul_le_mul_of_nonneg_left (hmono (by omega) z) (mul_nonneg hD hτ.1)).trans (le_of_eq ?_)
    ring
  have hfix : ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ z : q.fieldSpace,
      ‖q.lineJet 0 (M (1 / 200) z)‖ ≤ B₀ * ‖q.lineFieldJet (m + 1) z‖ := by
    obtain ⟨D₁, hD₁, h⟩ := hpart (τ := 1 / 200) ⟨by norm_num, le_rfl⟩
    refine ⟨B * A + ‖q.lineLower m‖ * D₁, by positivity, fun z => ?_⟩
    have h₁ : ‖q.lineJet 0 (q.baseOperator z)‖ ≤ B * (A * ‖q.lineFieldJet (m + 1) z‖) :=
      ((q.norm_lineJet_le 0 _).trans (hbase z)).trans (mul_le_mul_of_nonneg_left (hmono (by omega) z) hB)
    have h₂ : ‖q.lineJet 0 (q.directionalPart P₁ E (1 / 200) z)‖ ≤
        ‖q.lineLower m‖ * (D₁ * ‖q.lineFieldJet (m + 1) z‖) := by
      rw [← q.lineLower_jet m]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left (h z) (norm_nonneg _))
    change ‖q.lineJet 0 (q.baseOperator z + q.directionalPart P₁ E (1 / 200) z)‖ ≤ _
    rw [map_add, add_mul, mul_assoc, mul_assoc]
    exact (norm_add_le _ _).trans (add_le_add h₁ h₂)
  obtain ⟨B₀, hB₀, hfix⟩ := hfix
  have hzero (z : q.fieldSpace) : ‖q.lineJet 0 (M 0 z)‖ ≤
      (B₀ + D * A * (1 / 200)) * ‖q.lineFieldJet (m + 1) z‖ := by
    have h := norm_sub_norm_le (q.lineJet 0 (M 0 z)) (q.lineJet 0 (M (1 / 200) z))
    rw [norm_sub_rev, ← map_sub] at h
    have h₁ := hdiff (τ := 1 / 200) ⟨by norm_num, le_rfl⟩ z
    rw [add_mul]
    linarith only [h, h₁, hfix z]
  have hjet {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) (1 / 200)) (z : q.fieldSpace) : ‖q.lineJet 0 (M τ z)‖ ≤
      (B₀ + D * A * (1 / 200) + D * A * τ) * ‖q.lineFieldJet (m + 1) z‖ := by
    have h := norm_sub_norm_le (q.lineJet 0 (M τ z)) (q.lineJet 0 (M 0 z))
    rw [← map_sub] at h
    rw [add_mul]
    linarith only [h, hdiff hτ z, hzero z]
  -- the solution operators for positive widths
  have hex : ∀ᶠ τ : ℝ in 𝓝[>] 0, ∃ S : q.LineSource m →L[ℝ] q.LineField (m + 1),
      (∀ g, ‖S g‖ ≤ C * ‖g‖) ∧ ∀ g, q.lineClosed (M τ) (m + 1) (S g) =
        ((q.lineLower m).comp (q.LineSource m).subtypeL) g := by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 200 by norm_num)] with τ hτ
    have hτ' : τ ∈ Icc (0 : ℝ) (1 / 200) := ⟨hτ.1.le, hτ.2⟩
    obtain ⟨D', -, hD'⟩ := hpart hτ
    refine exists_line_solve_perturbed hinj (V := q.directionalPart P₁ E τ) (fun z hz => ?_) hC hD'
      (fun s hs z => ?_) (hjet hτ')
    · exact sub_mem (directionalOperator_mem_sourceSpace hq hP₁ hP hE hE'
        (by rw [abs_of_pos hτ.1]; exact hτ.2.trans (by norm_num)) 0 ⟨z, hz⟩)
          (q.baseOperator_mem_sourceSpace hz)
    · rw [← q.directionalOperator_smul]
      exact hest τ hτ' s hs z
  obtain ⟨S, hS⟩ := hex.choice
  have hlim : Tendsto (fun τ : ℝ => q.lineClosed (M τ) (m + 1)) (𝓝[>] 0)
      (𝓝 (q.lineClosed (M 0) (m + 1))) := by
    refine tendsto_of_norm_sub_le (C := D * A) ?_
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 200 by norm_num)] with τ hτ
    have hτ' : τ ∈ Icc (0 : ℝ) (1 / 200) := ⟨hτ.1.le, hτ.2⟩
    exact norm_lineClosed_sub_le (hjet hτ') hzero (mul_nonneg (mul_nonneg hD hA) hτ.1.le) (hdiff hτ')
  obtain ⟨S₀, h₁, -, h₂⟩ := exists_limit_solve (l := 𝓝[>] (0 : ℝ)) (W := Empty) (H := fun _ => ℝ) S
    (fun τ => q.lineClosed (M τ) (m + 1)) (q.lineClosed (M 0) (m + 1))
    ((q.lineLower m).comp (q.LineSource m).subtypeL) (fun a => a.elim) (fun a => a.elim) (K := C)
    (hS.mono fun τ h => h.1) (Eventually.of_forall fun _ a => a.elim) hlim (hS.mono fun τ h => h.2)
  refine ⟨⟨S₀, h₁, fun h => ?_⟩⟩
  have h₃ := mem_lineGraph (T₀ := q.lineClosed (M 0) (m + 1)) (P₁ := P₁) (E := E) (fun z => by
    rw [lineClosed_baseField hzero, hMop, q.directionalOperator_zero]) (S₀ h)
  rw [h₂ h] at h₃
  exact h₃

end JoinedParams

end NLW
