module

public import NLW.Acoustic.OuterExactField
import all NLW.Acoustic.OuterExactField
import all NLW.Acoustic.OuterExactSlab
import all NLW.Acoustic.FiniteNonlinearUniqueness
import all NLW.Acoustic.FinitePhysicalDiskEnergy
import all NLW.Acoustic.OuterExactDifference

/-! # Uniqueness of the solution on the whole sphere

Section 6.2, uniqueness. Two solutions of the finite system on the torus times the whole sphere, for
the same graphs and the same comparison, agree on the interval if they agree on the initial graph.
The proof is the energy of the difference without derivatives. The constants of the proof depend on
the two solutions; no bound of `b₁`, no propagation speed and no size of the radius `J` enters.

The results summarized here hold under the hypotheses of `OuterExactSolution.eq_of_initial_eq`.
-/

public section

open Filter Function Metric Set
open scoped ContDiff Matrix Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Coef" => Mat × (Letter → Mat) × Mat × Vec

local instance instCompactSpaceUnitSphereOuterExactUnique : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

private theorem outerExactCoefficients_symm (mode : FiniteGraphNormalization) (ε α ℓ δ γ : ℝ)
    (Ω : Angles) (p : FiniteAcousticPoint) :
    (Matrix.of (outerExactCoefficients mode ε α ℓ δ γ Ω p).1).IsSymm ∧
      ∀ j, (Matrix.of ((outerExactCoefficients mode ε α ℓ δ γ Ω p).2.1 j)).IsSymm := by
  obtain ⟨h₁, h₂⟩ := finite_point_coefficients_symmetric mode ε α ℓ δ γ p
  refine ⟨h₁, fun j ↦ ?_⟩
  rcases j with j | j
  · fin_cases j
    · exact (h₂ 0).smul Ω.1
    · exact (h₂ 0).smul Ω.2
  · exact h₂ j.succ

private theorem abs_dotProduct_le_norm (u v : Vec) : |u ⬝ᵥ v| ≤ 6 * (‖u‖ * ‖v‖) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _i : Fin 6, ‖u‖ * ‖v‖ := Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (norm_le_pi_norm u i) (norm_le_pi_norm v i) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp

private theorem norm_sq_le_sum_sq (u : Vec) : ‖u‖ ^ 2 ≤ ∑ i, u i ^ 2 := by
  have h : ‖u‖ ≤ Real.sqrt (∑ i, u i ^ 2) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    fun i ↦ Real.abs_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg (u j)) (Finset.mem_univ i))
  calc _ ≤ Real.sqrt (∑ i, u i ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (u i))

private theorem outerExact_eval_continuous {E : Type} [NormedAddCommGroup E] {u : ℝ → C(X, E)}
    (hu : Continuous u) : Continuous (fun z : ℝ × X ↦ u z.1 z.2) :=
  continuous_eval.comp ((hu.comp continuous_fst).prodMk continuous_snd)

variable {mode : FiniteGraphNormalization} {ε α L δ J : ℝ} {Ω : Angles}
  {height reference : Phys → ℝ} {a b μ₁ μ₂ : ℝ} {k₁ k₂ : ℕ} {G₁ G₂ : List Letter → ℝ → C(X, Vec)}
  {V₁ V₂ : ℝ → C(X, Vec)}

/-- The coefficients along the first solution, applied to the difference of the
derivatives, are bounded by the difference of the solutions, near every pole. -/
private theorem exists_residual_bound_near
    (h₁ : OuterExactSolution mode ε α L δ J Ω height reference a b μ₁ k₁ G₁ V₁)
    (h₂ : OuterExactSolution mode ε α L δ J Ω height reference a b μ₂ k₂ G₂ V₂)
    (hε : ε ≠ 0) (hh : ContDiff ℝ ∞ height) (hhp : AcousticPhysicalPeriodic height)
    (href : ContDiff ℝ ∞ reference) (hrefp : AcousticPhysicalPeriodic reference)
    (hrate : ∀ x, fderiv ℝ height x (1, (0, 0), 0) ≠ 0) {C : ℝ → X → Coef}
    (hC : ∀ t ∈ Icc a b, ∀ (θ : Angles) (pole y : UnitSphere),
      (y : Space) ∈ acousticSphericalCap pole (1 / 4) →
      C t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        outerExactCoefficients mode ε α L δ 0 Ω (acousticCapBackground pole y
          (acousticPhysicalTensorBackground mode ε J Ω height reference (t, θ, y)),
            G₁ [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y))) (pole : UnitSphere) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc a b, ∀ x : X, x.2 ∈ closedBall pole (1 / 16) →
      ‖Matrix.of (C t x).1 *ᵥ (V₁ t x - V₂ t x) +
        ∑ j, Matrix.of ((C t x).2.1 j) *ᵥ (G₁ [j] t x - G₂ [j] t x)‖ ≤
          K * ‖G₁ [] t x - G₂ [] t x‖ := by
  let Φ := outerExactCoefficients mode ε α L δ 0 Ω
  obtain ⟨B, -, hB, -, -, hBv⟩ :=
    exists_outerExact_capSection (mode := mode) hε J Ω hh hhp href hrefp hrate pole
  let P (G : List Letter → ℝ → C(X, Vec)) (z : ℝ × X) : FiniteAcousticPoint :=
    (B z.1 z.2, G [] z.1 z.2)
  let S : Set (ℝ × X) := Icc a b ×ˢ {x : X | x.2 ∈ closedBall pole (1 / 16)}
  have hS : IsCompact S :=
    isCompact_Icc.prod ((isClosed_closedBall.preimage continuous_snd).isCompact)
  have hcap {y : UnitSphere} (hy : y ∈ closedBall pole (1 / 16)) :
      (y : Space) ∈ acousticSphericalCap pole (1 / 4) :=
    outerExact_ball_subset_cap pole (ρ := 1 / 8) le_rfl
      ((mem_closedBall.mp hy).trans_lt (by norm_num))
  have hPc {G : List Letter → ℝ → C(X, Vec)} (hG : Continuous (G [])) : Continuous (P G) :=
    (outerExact_eval_continuous hB.continuous).prodMk (outerExact_eval_continuous hG)
  -- The values and the equations at the points of the ball.
  have hread {μ : ℝ} {k : ℕ} {G : List Letter → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
      (h : OuterExactSolution mode ε α L δ J Ω height reference a b μ k G V) {z : ℝ × X}
      (hz : z ∈ S) : P G z ∈ finiteAcousticPointDomain mode ε α L 0 ∧
        Matrix.of (Φ (P G z)).1 *ᵥ V z.1 z.2 + (∑ j, Matrix.of ((Φ (P G z)).2.1 j) *ᵥ
          G [j] z.1 z.2) = Matrix.of (Φ (P G z)).2.2.1 *ᵥ G [] z.1 z.2 + (Φ (P G z)).2.2.2 := by
    obtain ⟨t, x⟩ := z
    obtain ⟨⟨θ, y⟩, rfl⟩ := isOpenQuotientMap_traceCoverMap.surjective x
    have he := h.cap_equation href hz.1 θ pole y (hcap hz.2)
    have hb : B t (traceCoverMap (θ, y)) = _ := hBv t θ y (hcap hz.2)
    simp only [P, hb]
    exact ⟨he.1, he.2.2⟩
  let Q := P G₁ '' S ∪ P G₂ '' S
  have hQ : IsCompact Q := (hS.image (hPc (h₁.continuous_words []))).union
    (hS.image (hPc (h₂.continuous_words [])))
  have hQU : Q ⊆ finiteAcousticPointDomain mode ε α L 0 := by
    rintro _ (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact (hread h₁ hz).1
    · exact (hread h₂ hz).1
  obtain ⟨N, -, hQN, F, hF, hFN⟩ := exists_smooth_eqOn_open_near_compact
    (isOpen_finiteAcousticPointDomain mode hε α L 0) hQ hQU
    (contDiffOn_outerExactCoefficients (mode := mode) (α := α) (ℓ := L) (δ := δ) (γ := 0)
      (Ω := Ω) hε)
  have hF₁ : ContDiff ℝ 1 F := hF.of_le (by simp)
  let rest (G : List Letter → ℝ → C(X, Vec)) (z : ℝ × X) :
      FiniteAcousticPoint × (Vec × (Letter → Vec)) :=
    (P G z, V₂ z.1 z.2, fun j ↦ G₂ [j] z.1 z.2)
  have hrc {G : List Letter → ℝ → C(X, Vec)} (hG : Continuous (G [])) : Continuous (rest G) :=
    (hPc hG).prodMk ((outerExact_eval_continuous h₂.continuous_velocity).prodMk
      (continuous_pi fun j ↦ outerExact_eval_continuous (h₂.continuous_words [j])))
  let Q' := rest G₁ '' S ∪ rest G₂ '' S
  have hQ' : IsCompact Q' := (hS.image (hrc (h₁.continuous_words []))).union
    (hS.image (hrc (h₂.continuous_words [])))
  have hloc : LocallyLipschitzOn Q' (point_residual F) := by
    intro x _
    obtain ⟨K, Z, hZ, hLip⟩ := ((contDiff_point_residual hF₁).contDiffAt
      (x := x)).exists_lipschitzOnWith
    exact ⟨K, Z, mem_nhdsWithin_of_mem_nhds hZ, hLip⟩
  obtain ⟨K, hLip⟩ := hloc.exists_lipschitzOnWith_of_compact hQ'
  refine ⟨K, K.coe_nonneg, fun t ht x hx ↦ ?_⟩
  have hz : ((t, x) : ℝ × X) ∈ S := ⟨ht, hx⟩
  have hl := hLip.dist_le_mul (rest G₁ (t, x)) (Or.inl (mem_image_of_mem _ hz))
    (rest G₂ (t, x)) (Or.inr (mem_image_of_mem _ hz))
  have hd : dist (rest G₁ (t, x)) (rest G₂ (t, x)) = ‖G₁ [] t x - G₂ [] t x‖ := by
    change dist (((B t x, G₁ [] t x), V₂ t x, fun j ↦ G₂ [j] t x) :
      FiniteAcousticPoint × (Vec × (Letter → Vec)))
      ((B t x, G₂ [] t x), V₂ t x, fun j ↦ G₂ [j] t x) = _
    rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, max_eq_right dist_nonneg,
      max_eq_left dist_nonneg, dist_eq_norm]
  rw [hd, dist_eq_norm] at hl
  refine Eq.trans_le (congrArg norm ?_) hl
  have hv₁ : F (P G₁ (t, x)) = Φ (P G₁ (t, x)) := hFN (hQN (Or.inl (mem_image_of_mem _ hz)))
  have hv₂ : F (P G₂ (t, x)) = Φ (P G₂ (t, x)) := hFN (hQN (Or.inr (mem_image_of_mem _ hz)))
  have hCx : C t x = Φ (P G₁ (t, x)) := by
    obtain ⟨⟨θ, y⟩, rfl⟩ := isOpenQuotientMap_traceCoverMap.surjective x
    have hb : B t (traceCoverMap (θ, y)) = _ := hBv t θ y (hcap hx)
    simp only [P, hb]
    exact hC t ht θ pole y (hcap hx)
  have e₁ := (hread h₁ hz).2
  have e₂ := (hread h₂ hz).2
  dsimp only at e₁ e₂
  simp only [rest, point_residual, hv₁, hv₂, hCx]
  change _ = (Matrix.of (Φ (P G₁ (t, x))).2.2.1 *ᵥ G₁ [] t x + (Φ (P G₁ (t, x))).2.2.2 -
      (Matrix.of (Φ (P G₁ (t, x))).1 *ᵥ V₂ t x +
        ∑ j, Matrix.of ((Φ (P G₁ (t, x))).2.1 j) *ᵥ G₂ [j] t x)) -
    (Matrix.of (Φ (P G₂ (t, x))).2.2.1 *ᵥ G₂ [] t x + (Φ (P G₂ (t, x))).2.2.2 -
      (Matrix.of (Φ (P G₂ (t, x))).1 *ᵥ V₂ t x +
        ∑ j, Matrix.of ((Φ (P G₂ (t, x))).2.1 j) *ᵥ G₂ [j] t x))
  rw [← e₁, ← e₂]
  simp only [Matrix.mulVec_sub, Finset.sum_sub_distrib]
  abel

/-- The bound of the residual on the whole sphere, by compactness. -/
private theorem exists_residual_bound
    (h₁ : OuterExactSolution mode ε α L δ J Ω height reference a b μ₁ k₁ G₁ V₁)
    (h₂ : OuterExactSolution mode ε α L δ J Ω height reference a b μ₂ k₂ G₂ V₂)
    (hε : ε ≠ 0) (hh : ContDiff ℝ ∞ height) (hhp : AcousticPhysicalPeriodic height)
    (href : ContDiff ℝ ∞ reference) (hrefp : AcousticPhysicalPeriodic reference)
    (hrate : ∀ x, fderiv ℝ height x (1, (0, 0), 0) ≠ 0) {C : ℝ → X → Coef}
    (hC : ∀ t ∈ Icc a b, ∀ (θ : Angles) (pole y : UnitSphere),
      (y : Space) ∈ acousticSphericalCap pole (1 / 4) →
      C t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        outerExactCoefficients mode ε α L δ 0 Ω (acousticCapBackground pole y
          (acousticPhysicalTensorBackground mode ε J Ω height reference (t, θ, y)),
            G₁ [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc a b, ∀ x : X, x.2 ∈ (univ : Set UnitSphere) →
      ‖Matrix.of (C t x).1 *ᵥ (V₁ t x - V₂ t x) +
        ∑ j, Matrix.of ((C t x).2.1 j) *ᵥ (G₁ [j] t x - G₂ [j] t x)‖ ≤
          K * ‖G₁ [] t x - G₂ [] t x‖ := by
  refine isCompact_univ.induction_on (p := fun S : Set UnitSphere ↦ ∃ K : ℝ, 0 ≤ K ∧
    ∀ t ∈ Icc a b, ∀ x : X, x.2 ∈ S → ‖Matrix.of (C t x).1 *ᵥ (V₁ t x - V₂ t x) +
      ∑ j, Matrix.of ((C t x).2.1 j) *ᵥ (G₁ [j] t x - G₂ [j] t x)‖ ≤
        K * ‖G₁ [] t x - G₂ [] t x‖) ⟨0, le_rfl, fun _ _ _ h ↦ h.elim⟩ ?_ ?_ ?_
  · rintro S T hST ⟨K, hK₀, hK⟩
    exact ⟨K, hK₀, fun t ht x hx ↦ hK t ht x (hST hx)⟩
  · rintro S T ⟨K, hK₀, hK⟩ ⟨K', hK₀', hK'⟩
    refine ⟨max K K', le_max_of_le_left hK₀, fun t ht x hx ↦ ?_⟩
    rcases hx with hx | hx
    · exact (hK t ht x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · exact (hK' t ht x hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · intro pole _
    obtain ⟨K, hK₀, hK⟩ := exists_residual_bound_near h₁ h₂ hε hh hhp href hrefp hrate hC pole
    exact ⟨closedBall pole (1 / 16),
      mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds pole (by norm_num)), K, hK₀, hK⟩

/-- Symmetry and positivity of the coefficients, in the frame of the cap of the point. -/
private theorem coefficient_at_point
    (h₁ : OuterExactSolution mode ε α L δ J Ω height reference a b μ₁ k₁ G₁ V₁)
    (href : ContDiff ℝ ∞ reference) {C : ℝ → X → Coef}
    (hC : ∀ t ∈ Icc a b, ∀ (θ : Angles) (pole y : UnitSphere),
      (y : Space) ∈ acousticSphericalCap pole (1 / 4) →
      C t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        outerExactCoefficients mode ε α L δ 0 Ω (acousticCapBackground pole y
          (acousticPhysicalTensorBackground mode ε J Ω height reference (t, θ, y)),
            G₁ [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)))
    {t : ℝ} (ht : t ∈ Icc a b) (x : X) : (Matrix.of (C t x).1).IsSymm ∧
      (∀ j, (Matrix.of ((C t x).2.1 j)).IsSymm) ∧
      ∀ z : Vec, μ₁ * (∑ i, z i ^ 2) ≤ finiteAcousticDiskDensity (C t x).1 z := by
  obtain ⟨⟨θ, y⟩, rfl⟩ := isOpenQuotientMap_traceCoverMap.surjective x
  have hy : (y : Space) ∈ acousticSphericalCap y (1 / 4) := acousticPole_mem_cap y (by norm_num)
  have hc : C t (traceCoverMap (θ, y)) = _ := hC t ht θ y y hy
  rw [hc]
  obtain ⟨s₁, s₂⟩ := outerExactCoefficients_symm mode ε α L δ 0 Ω (acousticCapBackground y y
    (acousticPhysicalTensorBackground mode ε J Ω height reference (t, θ, y)),
      G₁ [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y))
  exact ⟨s₁, s₂, (h₁.cap_equation href ht θ y y hy).2.1⟩

/-- The derivatives of the coefficients are bounded on the compact slab. -/
private theorem exists_derivative_bound {Ct : ℝ → X → Coef} {Cx : Letter → ℝ → X → Coef}
    (hCt : ContinuousOn (uncurry Ct) (Icc a b ×ˢ (univ : Set X)))
    (hCx : ∀ j, ContinuousOn (uncurry (Cx j)) (Icc a b ×ˢ (univ : Set X))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc a b, ∀ (x : X) (w : Vec), finiteAcousticDiskDensity (Ct t x).1 w +
      ∑ j, finiteAcousticDiskDensity ((Cx j t x).2.1 j) w ≤ K * ∑ i, w i ^ 2 := by
  have hcomp : IsCompact (Icc a b ×ˢ (univ : Set X)) := isCompact_Icc.prod isCompact_univ
  obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn hCt
  choose M₁ hM₁ using fun j ↦ hcomp.exists_bound_of_continuousOn (hCx j)
  refine ⟨36 * (max M₀ 0 + ∑ j, max (M₁ j) 0), mul_nonneg (by norm_num)
    (add_nonneg (le_max_right _ _) (Finset.sum_nonneg fun j _ ↦ le_max_right _ _)), ?_⟩
  intro t ht x w
  have hz : ((t, x) : ℝ × X) ∈ Icc a b ×ˢ (univ : Set X) := ⟨ht, mem_univ _⟩
  have hw₀ : 0 ≤ ∑ i, w i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have b₀ : finiteAcousticDiskDensity (Ct t x).1 w ≤ 36 * max M₀ 0 * ∑ i, w i ^ 2 :=
    (disk_density_le_norm _ _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((norm_fst_le _).trans ((hM₀ _ hz).trans (le_max_left _ _))) (by norm_num)) hw₀)
  have b₁ (j : Letter) : finiteAcousticDiskDensity ((Cx j t x).2.1 j) w ≤
      36 * max (M₁ j) 0 * ∑ i, w i ^ 2 :=
    (disk_density_le_norm _ _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (((norm_le_pi_norm (Cx j t x).2.1 j).trans ((norm_fst_le _).trans (norm_snd_le _))).trans
        ((hM₁ j _ hz).trans (le_max_left _ _))) (by norm_num)) hw₀)
  refine (add_le_add b₀ (Finset.sum_le_sum fun j _ ↦ b₁ j)).trans_eq ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

/-- The derivatives of a solution at a point, inside the interval and along every orbit. -/
theorem OuterExactSolution.pointwise_derivatives
    (h : OuterExactSolution mode ε α L δ J Ω height reference a b μ₁ k₁ G₁ V₁) (hk : 1 ≤ k₁)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : X) : HasDerivAt (fun s ↦ G₁ [] s x) (V₁ t x) t ∧
      ∀ j s, HasDerivAt (fun r ↦ G₁ [] t (finiteAcousticTangentialFlow J j r x))
        (G₁ [j] t (finiteAcousticTangentialFlow J j s x)) s := by
  let ev : C(X, Vec) →L[ℝ] Vec := ContinuousMap.evalCLM ℝ x
  exact ⟨ev.hasFDerivAt.comp_hasDerivAt t ((h.time_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)), fun j s ↦ ev.hasFDerivAt.comp_hasDerivAt s
      (h.flow_deriv t (Ioo_subset_Icc_self ht) [] (Nat.lt_of_lt_of_le Nat.zero_lt_one hk) j s)⟩

/-- Section 6.2, uniqueness for (6.6) on the whole sphere. Two solutions on `[a, b]` for the same
graphs and the same comparison which agree on the initial graph agree on the interval. The time
matrix of the first one is positive; for the second one only the domain is used. One derivative of
each solution suffices. -/
theorem OuterExactSolution.eq_of_initial_eq
    (h₁ : OuterExactSolution mode ε α L δ J Ω height reference a b μ₁ k₁ G₁ V₁)
    (h₂ : OuterExactSolution mode ε α L δ J Ω height reference a b μ₂ k₂ G₂ V₂)
    (hε : ε ≠ 0) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hμ : 0 < μ₁) (hh : ContDiff ℝ ∞ height)
    (hhp : AcousticPhysicalPeriodic height) (href : ContDiff ℝ ∞ reference)
    (hrefp : AcousticPhysicalPeriodic reference)
    (hrate : ∀ x, fderiv ℝ height x (1, (0, 0), 0) ≠ 0) (hinit : G₁ [] a = G₂ [] a) :
    ∀ t ∈ Icc a b, G₁ [] t = G₂ [] t := by
  intro t₀ ht₀
  rcases (ht₀.1.trans ht₀.2).eq_or_lt with hab | hab
  · rw [show t₀ = a from le_antisymm (ht₀.2.trans hab.ge) ht₀.1]
    exact hinit
  obtain ⟨C, Ct, Cx, hCc, hCtc, hCxc, hCt, hCx, hC⟩ :=
    h₁.exists_coefficient_field hε hab hk₁ hh hhp href hrefp hrate
  obtain ⟨M, hM₀, hM⟩ := exists_derivative_bound hCtc hCxc
  obtain ⟨K, hK₀, hK⟩ := exists_residual_bound h₁ h₂ hε hh hhp href hrefp hrate hC
  have hpt {t : ℝ} (ht : t ∈ Icc a b) (x : X) := coefficient_at_point h₁ href hC ht x
  let A (t : ℝ) (x : X) : Mat := (C t x).1
  let At (t : ℝ) (x : X) : Mat := (Ct t x).1
  let S (j : Letter) (t : ℝ) (x : X) : Mat := (C t x).2.1 j
  let Sx (j : Letter) (t : ℝ) (x : X) : Mat := (Cx j t x).2.1 j
  let w (t : ℝ) (x : X) : Vec := G₁ [] t x - G₂ [] t x
  let wt (t : ℝ) (x : X) : Vec := V₁ t x - V₂ t x
  let wx (j : Letter) (t : ℝ) (x : X) : Vec := G₁ [j] t x - G₂ [j] t x
  have hwc : Continuous (uncurry w) := (outerExact_eval_continuous (h₁.continuous_words [])).sub
    (outerExact_eval_continuous (h₂.continuous_words []))
  have hwtc : Continuous (uncurry wt) := (outerExact_eval_continuous h₁.continuous_velocity).sub
    (outerExact_eval_continuous h₂.continuous_velocity)
  have hSc (j : Letter) (t : ℝ) (ht : t ∈ Icc a b) : Continuous (S j t) :=
    (continuous_apply j).comp (outerExact_continuous_slice hCc ht).snd.fst
  have hSxc (j : Letter) (t : ℝ) (ht : t ∈ Icc a b) : Continuous (Sx j t) :=
    (continuous_apply j).comp (outerExact_continuous_slice (hCxc j) ht).snd.fst
  have hAd (t : ℝ) (ht : t ∈ Ioo a b) (x : X) : HasDerivAt (fun s ↦ A s x) (At t x) t :=
    ((hCt t (Ioo_subset_Icc_self ht) x).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).fst
  have hSd (t : ℝ) (ht : t ∈ Ioo a b) (j : Letter) (s : ℝ) (x : X) :
      HasDerivAt (fun r ↦ S j t (finiteAcousticTangentialFlow J j r x))
        (Sx j t (finiteAcousticTangentialFlow J j s x)) s :=
    hasDerivAt_pi.mp (hCx t (Ioo_subset_Icc_self ht) j s x).snd.fst j
  have heq (t : ℝ) (ht : t ∈ Ioo a b) (x : X) : w t x ⬝ᵥ (Matrix.of (A t x) *ᵥ wt t x +
      ∑ j, Matrix.of (S j t x) *ᵥ wx j t x) ≤ 6 * K * ∑ i, w t x i ^ 2 := by
    refine (le_abs_self _).trans ((abs_dotProduct_le_norm _ _).trans ?_)
    have h₃ := hK t (Ioo_subset_Icc_self ht) x (mem_univ _)
    have h₄ := mul_le_mul_of_nonneg_left h₃ (norm_nonneg (w t x))
    calc _ ≤ 6 * (‖w t x‖ * (K * ‖w t x‖)) := mul_le_mul_of_nonneg_left h₄ (by norm_num)
      _ = 6 * K * ‖w t x‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (norm_sq_le_sum_sq (w t x)) (by positivity)
  have hw : ∀ t ∈ Icc a b, ∀ x, w t x = 0 :=
    outerExact_difference_eq_zero (J := J) (K := M) (L := 6 * K) (A := A) (At := At) (S := S)
      (Sx := Sx) (w := w) (wt := wt) (wx := wx) hμ hM₀ (mul_nonneg (by norm_num) hK₀) hCc.fst
      hCtc.fst hwc.continuousOn hwtc.continuousOn hSc hSxc
      (fun j t _ ↦ (G₁ [j] t).continuous.sub (G₂ [j] t).continuous) hAd
      (fun t ht x ↦ (h₁.pointwise_derivatives hk₁ ht x).1.sub (h₂.pointwise_derivatives hk₂ ht x).1)
      hSd
      (fun t ht j s x ↦ ((h₁.pointwise_derivatives hk₁ ht x).2 j s).sub
        ((h₂.pointwise_derivatives hk₂ ht x).2 j s))
      (fun t ht x ↦ (hpt ht x).1) (fun t ht j x ↦ (hpt ht x).2.1 j) (fun t ht x ↦ (hpt ht x).2.2)
      (fun t ht x ↦ hM t (Ioo_subset_Icc_self ht) x (w t x)) heq
      (fun x ↦ by simp only [w, hinit, sub_self])
  ext x : 1
  exact sub_eq_zero.mp (hw t₀ ht₀ x)

end NLW
