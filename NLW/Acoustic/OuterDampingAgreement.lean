module

public import NLW.Acoustic.FiniteNonlinearOverlap
public import NLW.Acoustic.FiniteNonlinearLocalSolution
import all NLW.Acoustic.FiniteFlowCharts
import all NLW.Acoustic.FiniteNonlinearOverlap
import all NLW.Acoustic.FiniteNonlinearUniqueness
import all NLW.Acoustic.FiniteNonlinearEvolution
import all NLW.Acoustic.FiniteNonlinearCauchy
import all NLW.Acoustic.FiniteNonlinearTrace
import all NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.FiniteNonlinearLocalSolution
import all NLW.Acoustic.ShiftedWordLimitAssembly
import all NLW.Acoustic.AcousticOverlapEnergy
import all NLW.Acoustic.TorusSphereProjectionSobolev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Finite speed with an explicit constant

Section 6.3, uniqueness near the initial surface, and the limit `δ → 0` in Corollary 6.4, at fixed
parameters. The rotations are divided by the generator radius `J`, so the angular fluxes of size
`S₀` and a time matrix bounded below by `c` control the shrinking of a cap in the squared chord
distance. An evolution on the whole section agrees with every solution given on a cap
`acousticChordSq pole x < R₀`, at the points with `acousticChordSq pole x + 72 * S₀ / (J * c) * (t -
a) < R`, where `R < R₀`.
-/

public section

namespace NLW

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff InnerProductSpace Matrix NNReal Topology

local notation "X" => OuterTorus × UnitSphere
local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ
local notation "lift" => shiftedAcousticArrayToL2
local notation "mult" => continuousMatrixMultiplier (ν := outerTransverseMeasure)
local notation "act" => acousticContinuousMatrixAction
local notation "flow" => finiteAcousticTangentialFlow

local instance instCompactSpaceUnitSphereOuterDampingAgreement : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- The squared chord distance is constant along the torus translations and
changes along a rotation divided by `J` at the rate at most `4 / J`. -/
private theorem acousticChordSq_flow_derivative_le {pole : UnitSphere} {J : ℝ} (hJ : 0 < J)
    {q : Letter → ℝ → C(X, ℝ)}
    (hq : ∀ j s x, HasDerivAt (fun r ↦ acousticChordSq pole (flow J j r x)) (q j s x) s) (x : X) :
    (∀ i : Fin 2, q (.inl i) 0 x = 0) ∧ ∀ i : Fin 3, |q (.inr i) 0 x| ≤ 4 / J := by
  constructor
  · intro i
    refine (hq (.inl i) 0 x).unique ((hasDerivAt_const (0 : ℝ) (acousticChordSq pole x)).congr_of_eventuallyEq ?_)
    exact Eventually.of_forall fun r ↦ rfl
  · intro i
    let y : Space := x.2
    let v : Space := J⁻¹ • (y i • EuclideanSpace.basisFun (Fin 3) ℝ (i + 1) -
      y (i + 1) • EuclideanSpace.basisFun (Fin 3) ℝ i)
    have hflow : HasDerivAt (fun r ↦ shiftedAcousticTangentialRotation J (.inr i) r y) v 0 := by
      have h := hasDerivAt_ambientFlow J (((0, 0), y) : (ℝ × ℝ) × Space) (.inr i)
      exact h.snd
    have hc : HasDerivAt (fun r ↦ acousticChordSq pole (flow J (.inr i) r x))
        (2 * ⟪y - (pole : Space), v⟫_ℝ) 0 := by
      have h := (hflow.sub_const (pole : Space)).norm_sq
      have h₀ : shiftedAcousticTangentialRotation J (.inr i) 0 y = y := by
        have := congrArg Prod.snd (traceAmbientFlow_zero J (.inr i) (((0, 0), y) : (ℝ × ℝ) × Space))
        exact this
      rw [h₀] at h
      exact h
    rw [(hq (.inr i) 0 x).unique hc]
    have hy : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp x.2.property
    have hp : ‖(pole : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp pole.property
    have h₁ : ‖y - (pole : Space)‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [hy, hp]; norm_num)
    have h₂ : ‖v‖ ≤ J⁻¹ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hJ).le]
      refine mul_le_of_le_one_right (inv_pos.mpr hJ).le ?_
      refine (sq_le_one_iff₀ (norm_nonneg _)).mp ?_
      have hsum : ‖y‖ ^ 2 = ∑ k, y k ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]
      have hexp : ‖y i • EuclideanSpace.basisFun (Fin 3) ℝ (i + 1) -
          y (i + 1) • EuclideanSpace.basisFun (Fin 3) ℝ i‖ ^ 2 = y i ^ 2 + y (i + 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        fin_cases i <;> simp [Fin.sum_univ_three] <;> ring
      rw [hexp, ← one_pow (M := ℝ) 2, ← hy, hsum]
      fin_cases i <;> simp [Fin.sum_univ_three] <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]
    rw [abs_mul, abs_of_pos two_pos]
    have h₃ := (abs_real_inner_le_norm (y - (pole : Space)) v).trans
      (mul_le_mul h₁ h₂ (norm_nonneg _) two_pos.le)
    rw [div_eq_mul_inv]
    linarith only [h₃]

/-- A time matrix bounded below by `c` dominates the flux across the chord
spheres which move at the speed `72 S₀ / (J c)`, when the angular fluxes are at
most `S₀`. -/
private theorem damping_chord_speed {pole : UnitSphere} {J c S₀ : ℝ} (hJ : 0 < J) (hc : 0 < c)
    (hS₀ : 0 ≤ S₀) {q : Letter → ℝ → C(X, ℝ)}
    (hq : ∀ j s x, HasDerivAt (fun r ↦ acousticChordSq pole (flow J j r x)) (q j s x) s) (x : X)
    (m : Mat) (s : Letter → Mat)
    (hm : ∀ z : Vec, c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of m *ᵥ z))
    (hs : ∀ i : Fin 3, ∀ k l, |s (.inr i) k l| ≤ S₀) (z : Vec) :
    0 ≤ z ⬝ᵥ (Matrix.of ((72 * S₀ / (J * c)) • m + ∑ j, q j 0 x • s j) *ᵥ z) := by
  obtain ⟨hq₀, hq₁⟩ := acousticChordSq_flow_derivative_le hJ hq x
  let Q : Mat := ∑ j, q j 0 x • s j
  have hQ (k l : Fin 6) : |Q k l| ≤ 12 * S₀ / J := by
    have he : Q k l = ∑ i : Fin 3, q (.inr i) 0 x * s (.inr i) k l := by
      have hQe : Q = ∑ i : Fin 3, q (.inr i) 0 x • s (.inr i) := by
        simp only [Q, Fintype.sum_sum_type, hq₀, zero_smul, Finset.sum_const_zero, zero_add]
      rw [hQe, Finset.sum_apply, Finset.sum_apply]
      rfl
    rw [he]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin 3, 4 / J * S₀ := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (hq₁ i) (hs i k l) (abs_nonneg _) (by positivity)
      _ = 12 * S₀ / J := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
  have h := matrix_quadratic_lower Q z (by positivity) hQ
  have hsum : Matrix.of ((72 * S₀ / (J * c)) • m + ∑ j, q j 0 x • s j) =
      (72 * S₀ / (J * c)) • Matrix.of m + Matrix.of Q := by
    ext i k
    rfl
  rw [hsum, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have h₁ := mul_le_mul_of_nonneg_left (hm z) (by positivity : 0 ≤ 72 * S₀ / (J * c))
  have h₂ : 72 * S₀ / (J * c) * (c * ∑ i, z i ^ 2) = 6 * (12 * S₀ / J) * ∑ i, z i ^ 2 := by
    field_simp
    ring
  rw [h₂] at h₁
  linarith only [h, h₁]

/-- Section 6.3, uniqueness near the initial surface, with an explicit speed. Let `G` be an
evolution on the whole section whose time matrix is at least `c` and whose angular fluxes are at
most `S₀` on a cap. Let `v` be a section with continuous first derivatives which satisfies the point
equations with the coefficients of the same background on this cap only. If the initial values agree
on the cap, then `G = v` on the caps shrinking in squared chord at the rate `72 S₀ / (J c)`. -/
theorem FiniteAcousticLocalEvolution.eq_on_shrinking_cap_of_section
    {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0} {α ℓ δ γ J : ℝ} {Ω : ℝ × ℝ}
    {a b c R R₀ S₀ : ℝ} (hab : a ≤ b) (hc : 0 < c) (hJ : 0 < J) (hS₀ : 0 ≤ S₀) (hR : R < R₀)
    (pole : UnitSphere) {k : ℕ} (hk : 1 ≤ k) {B : ℝ → C(X, FiniteAcousticBackground)}
    (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = F (t, (θ, y)))
    {g : C(X, Vec)} {G : List Letter → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
    (h : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V)
    {v vt : ℝ → C(X, Vec)} {vx : Letter → ℝ → C(X, Vec)} (hvtc : ContinuousOn vt (Icc a b))
    (hvxc : ∀ j, ContinuousOn (vx j) (Icc a b))
    (hvt : ∀ t ∈ Icc a b, HasDerivWithinAt v (vt t) (Icc a b) t)
    (hvx : ∀ t ∈ Icc a b, ∀ j, HasDerivAt (fun s ↦ (v t).comp (flow J j s)) (vx j t) 0)
    (heq : ∀ t ∈ Icc a b, ∀ x : X, acousticChordSq pole x < R₀ →
      (B t x, v t x) ∈ finiteAcousticPointDomain mode ε α ℓ γ ∧
        let C := finiteAcousticPointCoefficients mode ε α ℓ δ γ (B t x, v t x)
        Matrix.of C.1 *ᵥ vt t x + (∑ j, Matrix.of (C.2.1 j) *ᵥ
          finiteAcousticClockDirections Ω (fun i ↦ vx i t x) j) =
          Matrix.of C.2.2.1 *ᵥ v t x + C.2.2.2)
    (hflux : ∀ t ∈ Icc a b, ∀ x : X, acousticChordSq pole x < R₀ → ∀ i : Fin 3, ∀ m l,
      |(finiteAcousticPointCoefficients mode ε α ℓ δ γ (B t x, G [] t x)).2.1 i.succ m l| ≤ S₀)
    (hinit : ∀ x : X, acousticChordSq pole x < R₀ → g x = v a x) :
    ∀ t ∈ Icc a b, ∀ x : X,
      acousticChordSq pole x + 72 * S₀ / (J * c) * (t - a) < R → G [] t x = v t x := by
  let I := Icc a b
  have hB₁ : ContDiff ℝ 1 B := (finiteAcousticBackground_regular_of_ambient J B F hF hB).1.of_le
    (by simp)
  obtain ⟨Bx, hBxc, hBx⟩ := exists_finiteAcousticBackground_flow_words J B F hF hB
  let u := G []
  let ux (j : Letter) := G [j]
  let P (w : ℝ → C(X, Vec)) (t : ℝ) := (B t).prodMk (w t)
  let C (t : ℝ) := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ (P u t)
  have hu := h.2.2.1 [] (Nat.zero_le _)
  have hv : ContinuousOn v I := fun t ht ↦ (hvt t ht).continuousWithinAt
  have hut (t : ℝ) (ht : t ∈ I) := (h.2.2.2.2 t ht).1
  have hux (t : ℝ) (ht : t ∈ I) (j : Letter) :
      HasDerivAt (fun s ↦ (u t).comp (flow J j s)) (ux j t) 0 := by
    simpa only [finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id] using
      h.2.2.2.1 t ht [] (show 0 < k by omega) j 0
  have hPc (w : ℝ → C(X, Vec)) (hw : ContinuousOn w I) : ContinuousOn (P w) I :=
    section_pair_continuousOn hB₁.continuous.continuousOn hw
  have hpu (t : ℝ) (ht : t ∈ I) (x : X) :
      P u t x ∈ finiteAcousticPointDomain mode ε α ℓ γ := ((h.2.2.2.2 t ht).2 x).1
  let D := {y : I × X | acousticChordSq pole y.2 ≤ R}
  have hD : IsCompact D :=
    (isClosed_le ((acousticChordSq pole).continuous.comp continuous_snd) continuous_const).isCompact
  let p (w : ℝ → C(X, Vec)) (y : I × X) : FiniteAcousticPoint := P w y.1 y.2
  have hpc (w : ℝ → C(X, Vec)) (hw : ContinuousOn w I) : Continuous (p w) :=
    continuous_section_eval (hPc w hw)
  let K := range (p u) ∪ p v '' D
  have hK : IsCompact K := (isCompact_range (hpc u hu)).union (hD.image (hpc v hv))
  have hKU : K ⊆ finiteAcousticPointDomain mode ε α ℓ γ := by
    rintro _ (⟨⟨t, x⟩, rfl⟩ | ⟨⟨t, x⟩, hx, rfl⟩)
    · exact hpu t t.property x
    · exact (heq t t.property x (lt_of_le_of_lt (show acousticChordSq pole x ≤ R from hx) hR)).1
  obtain ⟨N, _, hKN, F₀, hF₀, hFN⟩ := exists_smooth_eqOn_open_near_compact
    (isOpen_finiteAcousticPointDomain mode hε α ℓ γ) hK hKU
    (contDiffOn_finiteAcousticPointCoefficients mode hε α ℓ δ γ)
  have hFu₀ (t : ℝ) (ht : t ∈ I) (x : X) :
      F₀ (P u t x) = ((C t).1 x, fun j ↦ (C t).2.1 j x, (C t).2.2.1 x, (C t).2.2.2 x) := by
    have he : P u t x ∈ K := Or.inl (mem_range_self (f := p u) (⟨t, ht⟩, x))
    exact (hFN (hKN he)).trans
      (finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ (P u t) (hpu t ht) x).symm
  have hFv₀ (t : ℝ) (ht : t ∈ I) (x : X) (hx : acousticChordSq pole x ≤ R) :
      F₀ (P v t x) = finiteAcousticPointCoefficients mode ε α ℓ δ γ (P v t x) :=
    hFN (hKN (Or.inr (mem_image_of_mem (p v) (show (⟨t, ht⟩, x) ∈ D from hx))))
  let s₁ (t : ℝ) := finiteAcousticGeneratorFlux Ω (C t).2.1
  let F' := expandAcousticPointCoefficients Ω ∘ F₀
  have hF₁ : ContDiff ℝ 1 F' :=
    (contDiff_expandAcousticPointCoefficients Ω).comp (hF₀.of_le (by simp))
  have hFu (t : ℝ) (ht : t ∈ I) (x : X) :
      F' (P u t x) = ((C t).1 x, fun j ↦ s₁ t j x, (C t).2.2.1 x, (C t).2.2.2 x) := by
    change expandAcousticPointCoefficients Ω (F₀ (P u t x)) = _
    rw [hFu₀ t ht x]
    exact expandAcousticPointCoefficients_readback Ω (C t) x
  let pt (t : ℝ) := (deriv B t).prodMk (V t)
  let px (j : Letter) (t : ℝ) := (Bx j t).prodMk (ux j t)
  have hpt (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt (P u) (pt t) t :=
    section_pair_derivative (hB₁.differentiable one_ne_zero t).hasDerivAt
      ((hut t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  have hpx (t : ℝ) (ht : t ∈ I) (j : Letter) :
      HasDerivAt (fun s ↦ (P u t).comp (flow J j s)) (px j t) 0 :=
    section_pair_derivative (hBx t j) (hux t ht j)
  obtain ⟨A, A', S, S', M, B', hA, hS, hAc, hAd, hSd, hM, hB', hAb, hSb⟩ :=
    coefficient_operators hF₁ (hPc u hu) hpt hpx
      (section_pair_continuousOn (hB₁.continuous_deriv le_rfl).continuousOn h.2.1)
      (fun j ↦ section_pair_continuousOn (hBxc j).continuousOn (h.2.2.1 [j] hk))
      (fun t ht x ↦ congrArg Prod.fst (hFu t ht x))
      (fun t ht j x ↦ congrArg (fun z : GeneratorCoefficients ↦ z.2.1 j) (hFu t ht x))
  let rest (w : ℝ → C(X, Vec)) (y : I × X) :
      FiniteAcousticPoint × (Vec × (Letter → Vec)) :=
    (P w y.1 y.2, vt y.1 y.2, fun j ↦ vx j y.1 y.2)
  have hrest (w : ℝ → C(X, Vec)) (hw : ContinuousOn w I) : Continuous (rest w) :=
    (hpc w hw).prodMk ((continuous_section_eval hvtc).prodMk
      (continuous_pi fun j ↦ continuous_section_eval (hvxc j)))
  let K' := range (rest u) ∪ range (rest v)
  have hK' : IsCompact K' := (isCompact_range (hrest u hu)).union (isCompact_range (hrest v hv))
  have hrC : Continuous (point_residual F') := (contDiff_point_residual hF₁).continuous
  have hloc : LocallyLipschitzOn K' (point_residual F') := by
    intro x _
    obtain ⟨L, Z, hZ, hLip⟩ := ((contDiff_point_residual hF₁).contDiffAt
      (x := x)).exists_lipschitzOnWith
    exact ⟨L, Z, mem_nhdsWithin_of_mem_nhds hZ, hLip⟩
  obtain ⟨L, hLip⟩ := hloc.exists_lipschitzOnWith_of_compact hK'
  let r (t : ℝ) : C(X, Vec) :=
    ⟨fun x ↦ point_residual F' (P u t x, vt t x, fun j ↦ vx j t x) -
      point_residual F' (P v t x, vt t x, fun j ↦ vx j t x),
      (hrC.comp ((P u t).continuous.prodMk ((vt t).continuous.prodMk
        (continuous_pi fun j ↦ (vx j t).continuous)))).sub
      (hrC.comp ((P v t).continuous.prodMk ((vt t).continuous.prodMk
        (continuous_pi fun j ↦ (vx j t).continuous))))⟩
  have hr (t : ℝ) (ht : t ∈ I) (x : X) : ‖r t x‖ ≤ (L : ℝ) * ‖(u t - v t) x‖ := by
    let y : I × X := (⟨t, ht⟩, x)
    have hl := hLip.dist_le_mul (x := rest u y) (y := rest v y)
      (Or.inl (mem_range_self y)) (Or.inr (mem_range_self y))
    change dist (point_residual F' (rest u y)) (point_residual F' (rest v y)) ≤ (L : ℝ) *
      dist ((B t x, u t x), vt t x, fun j ↦ vx j t x)
        ((B t x, v t x), vt t x, fun j ↦ vx j t x) at hl
    rw [dist_eq_norm, Prod.dist_eq, Prod.dist_eq, dist_self, dist_self,
      max_eq_right dist_nonneg, max_eq_left dist_nonneg, dist_eq_norm] at hl
    exact hl
  have hpv (t : ℝ) (ht : t ∈ I) (x : X) (hx : acousticChordSq pole x < R) :
      point_residual F' (P v t x, vt t x, fun j ↦ vx j t x) = 0 := by
    have hvE := (heq t ht x (hx.trans hR)).2
    dsimp only at hvE
    rw [sum_finiteAcousticClockDirections_mulVec] at hvE
    have hF'v : F' (P v t x) = expandAcousticPointCoefficients Ω
        (finiteAcousticPointCoefficients mode ε α ℓ δ γ (P v t x)) :=
      congrArg (expandAcousticPointCoefficients Ω) (hFv₀ t ht x hx.le)
    have hfl (C : Coefficients) (j : Letter) : Matrix.of (finiteAcousticGeneratorFlux Ω C.2.1 j) =
        finiteAcousticGeneratorFlux Ω (fun j ↦ Matrix.of (C.2.1 j)) j :=
      map_finiteAcousticGeneratorFlux (Matrix.ofLinearEquiv ℝ).toLinearMap Ω C.2.1 j
    simp only [point_residual, hF'v, expandAcousticPointCoefficients, hfl]
    exact sub_eq_zero.mpr hvE.symm
  have heq' (t : ℝ) (ht : t ∈ I) (x : X) (hx : acousticChordSq pole x < R) :
      Matrix.of ((C t).1 x) *ᵥ (V t - vt t) x +
        ∑ j, Matrix.of (s₁ t j x) *ᵥ (ux j t - vx j t) x = r t x := by
    change _ = point_residual F' (P u t x, vt t x, fun j ↦ vx j t x) -
      point_residual F' (P v t x, vt t x, fun j ↦ vx j t x)
    rw [hpv t ht x hx, sub_zero]
    have huE := ((h.2.2.2.2 t ht).2 x).2.2
    change Matrix.of ((C t).1 x) *ᵥ V t x +
      (∑ j, Matrix.of ((C t).2.1 j x) *ᵥ finiteAcousticClockDirections Ω (fun i ↦ ux i t x) j) =
      Matrix.of ((C t).2.2.1 x) *ᵥ u t x + (C t).2.2.2 x at huE
    rw [sum_physicalFlux_eq_generator Ω _ (fun i ↦ ux i t x) x] at huE
    simp only [point_residual, hFu t ht x, sub_apply, Matrix.mulVec_sub, Finset.sum_sub_distrib]
    change _ = Matrix.of ((C t).2.2.1 x) *ᵥ u t x + (C t).2.2.2 x -
        (Matrix.of ((C t).1 x) *ᵥ vt t x + ∑ j, Matrix.of (s₁ t j x) *ᵥ vx j t x)
    rw [← huE]
    abel
  have hMass (t : ℝ) (ht : t ∈ I) (x : X) (z : Vec) :
      c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of ((C t).1 x) *ᵥ z) := ((h.2.2.2.2 t ht).2 x).2.1 z
  have hcoer (t : ℝ) (ht : t ∈ I) (z : H) : c * ‖z‖ ^ 2 ≤ inner ℝ z (mult (C t).1 z) := by
    apply finiteAcousticSectionCoefficientsOfPoint_coercive mode hε α ℓ δ γ (P u t) (hpu t ht)
    intro x y
    rw [← congrArg Prod.fst (finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ
      (P u t) (hpu t ht) x)]
    exact hMass t ht x y
  have hms (t : ℝ) (ht : t ∈ I) := actual_section_symmetry mode hε α ℓ δ γ Ω (P u t) (hpu t ht)
  obtain ⟨q, hqc, hq⟩ := exists_acousticChordSq_flow_derivative pole J
  have hflux' (t : ℝ) (ht : t ∈ I) (x : X) (hx : acousticChordSq pole x < R) (i : Fin 3)
      (m l : Fin 6) : |s₁ t (.inr i) x m l| ≤ S₀ := by
    have h₁ := hflux t ht x (hx.trans hR) i m l
    have h₂ : (C t).2.1 i.succ x =
        (finiteAcousticPointCoefficients mode ε α ℓ δ γ (P u t x)).2.1 i.succ :=
      congrArg (fun T : Coefficients ↦ T.2.1 i.succ)
        (finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ (P u t) (hpu t ht) x)
    have h₃ : s₁ t (.inr i) x = (C t).2.1 i.succ x := by
      simp only [s₁, finiteAcousticGeneratorFlux_inr]
    rw [h₃, h₂]
    exact h₁
  have huniq := chordCutoff_hilbert pole hab hc hM hB' L.coe_nonneg
    (show 0 ≤ 72 * S₀ / (J * c) by positivity) q hqc hq
    (fun t ↦ u t - v t) (fun t ↦ V t - vt t) r (fun j t ↦ ux j t - vx j t)
    (fun t ↦ (C t).1) (fun j t ↦ s₁ t j) A' S' (hu.sub hv)
    (hAc.congr fun t ht ↦ (hA t ht).symm)
    (fun t ht ↦ ((hut t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).sub
      ((hvt t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)))
    (fun t ht ↦ (hAd t ht).congr_of_eventuallyEq
      (mem_of_superset (Icc_mem_nhds ht.1 ht.2) fun s hs ↦ (hA s hs).symm))
    hcoer (fun t ht ↦ (hms t (Ioo_subset_Icc_self ht)).1)
    (fun t ht ↦ (hms t (Ioo_subset_Icc_self ht)).2)
    (fun t ht j ↦ hS t (Ioo_subset_Icc_self ht) j ▸ hSd t (Ioo_subset_Icc_self ht) j)
    (fun t ht j ↦ (hux t (Ioo_subset_Icc_self ht) j).sub (hvx t (Ioo_subset_Icc_self ht) j))
    (fun t ht ↦ hAb t (Ioo_subset_Icc_self ht))
    (fun t ht ↦ hSb t (Ioo_subset_Icc_self ht))
    (fun t ht x hx ↦ heq' t (Ioo_subset_Icc_self ht) x hx)
    (fun t ht x _ ↦ hr t (Ioo_subset_Icc_self ht) x)
    (fun t ht x hx z ↦ by
      have htI := Ioo_subset_Icc_self ht
      exact damping_chord_speed hJ hc hS₀ hq x ((C t).1 x) (fun j ↦ s₁ t j x) (hMass t htI x)
        (hflux' t htI x hx) z)
    (fun x hx ↦ by
      change (G [] a - v a) x = 0
      rw [h.1, sub_apply, hinit x (hx.trans hR), sub_self])
  exact fun t ht x hx ↦ sub_eq_zero.mp (huniq t ht x hx)

end NLW
