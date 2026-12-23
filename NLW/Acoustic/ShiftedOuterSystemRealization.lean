module

public import NLW.Acoustic.TorusSphereProjectionSobolev
public import NLW.Acoustic.OuterPhysicalPhaseBounds
import all NLW.Acoustic.AcousticOverlapEnergy
import all NLW.Acoustic.ShiftedTorusContinuation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/-! # Shifted outer continuation coefficients

The second-jet slots determine the principal tensor before the moving-section
change of variables. The exponential shift acts only on lower-order terms.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix NNReal Topology

namespace NLW

/-- The doubled radial slots and the single phase and angular slots of the
outer residual, evaluated on a unit second jet. -/
@[expose] noncomputable def acousticOuterSecondSlot (α L κ : ℝ)
    (p : AcousticOuterFirstJet) (i : Fin 10) : ℝ :=
  acousticOuterPrincipal α L κ p (Pi.single i 1)

/-- The principal part appearing in the derivative of the outer operator is
the sum of its ten second-jet slots. -/
theorem acoustic_outer_principal_eq_sum_slots (α L κ : ℝ) (p : AcousticOuterFirstJet)
    (K : AcousticOuterSecondJet) :
    acousticOuterPrincipal α L κ p K =
      ∑ i, acousticOuterSecondSlot α L κ p i * K i := by
  let b : AcousticOuterSecondJet →ₗ[ℝ] ℝ :=
    { toFun := acousticOuterPrincipal α L κ p
      map_add' := fun H J => by
        have h := acousticOuterResidual_add_smul α L κ 0 1 p H J
        rw [one_smul, one_mul] at h
        unfold acousticOuterPrincipal at *
        linarith only [h]
      map_smul' := fun c J => by
        have h := acousticOuterResidual_add_smul α L κ 0 c p 0 J
        rw [zero_add] at h
        unfold acousticOuterPrincipal
        rw [h, smul_eq_mul, add_sub_cancel_left, RingHom.id_apply]
        rfl }
  have hK : (∑ i, K i • Pi.single i (1 : ℝ)) = K := by
    funext j
    simp [Pi.single_apply, smul_eq_mul, mul_ite]
  change b K = _
  conv_lhs => rw [← hK]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

/-- The scalar radial term in the normalized potential equation has
coefficient `b` in both continuation intervals. -/
theorem finite_graph_normalization_b_ne_zero (mode : FiniteGraphNormalization)
    {ε d : ℝ} (hε : ε ≠ 0) (hd : d ≠ 0) : mode.b ε d ≠ 0 := by
  cases mode
  · exact div_ne_zero hd two_ne_zero
  · exact div_ne_zero hd (mul_ne_zero two_ne_zero hε)

/-- The explicit correction to the normalized scalar graph equation from the
exponential shift. The clock rate is one in the selected slot. -/
theorem acoustic_outer_eval_shift_sub
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : AcousticVariationCoefficients (Fin 5) E) (k : Fin 5) (γ : ℝ)
    (W : Fin 5 → E → E) (h : E → ℝ) (x : E) :
    (L.shift (fun i => if i = k then 1 else 0) γ).eval W h x - L.eval W h x =
      (∑ i, (-γ * (L.principal x i k + L.principal x k i)) *
        acousticFieldDeriv (W i) h x) +
      (-γ * L.first x k + γ ^ 2 * L.principal x k k) * h x := by
  rw [L.eval_shift_sub]
  obtain ⟨h₁, h₀⟩ := L.shift_time_coefficients k γ x
  simp_rw [h₁, h₀]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · ring

/-- Recover the unshifted velocity from a velocity slot and the first
rescaled gradient slot. -/
@[expose] noncomputable def finiteGraphOrdinaryVelocity (ε η : ℝ) (v : ℝ)
    (q : Fin 4 → ℝ) : ℝ :=
  v - η * (finiteGraphWeight ε 0)⁻¹ * q 0

/-- The lower-order terms of the augmented system. The potential is the first
slot. The gradient source is multiplied by the same matrix as its equation. -/
@[expose] noncomputable def finiteGraphLowerAction (ε η A b c z : ℝ)
    (e Yb : Fin 4 → ℝ) (N : Matrix (Fin 4) (Fin 4) ℝ)
    (h v : ℝ) (q : Fin 4 → ℝ) : Fin 6 → ℝ :=
  let u := finiteGraphOrdinaryVelocity ε η v q
  let cShift := finiteGraphModifiedC η A c (Yb 0)
  Fin.cases (b * u) (Fin.cases
    (-cShift * v + finiteGraphSourceVector ε η cShift e ⬝ᵥ q - z * h)
    (N *ᵥ (u • (finiteGraphJ ε *ᵥ Yb))))

/-- The lower-order multiplier before lifting pointwise multiplication to
the section space. Its columns are the actions on coordinate vectors. -/
@[expose] noncomputable def finiteGraphLowerMatrix (ε η A b c z : ℝ)
    (e Yb : Fin 4 → ℝ) (N : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  let cShift := finiteGraphModifiedC η A c (Yb 0)
  let g := finiteGraphSourceVector ε η cShift e
  let n := N *ᵥ (finiteGraphJ ε *ᵥ Yb)
  let w := η * (finiteGraphWeight ε 0)⁻¹
  Matrix.of <| Fin.cases (Fin.cases 0 (Fin.cases b fun j => -b * w * finiteGraphE0 j))
    (Fin.cases (Fin.cases (-z) (Fin.cases (-cShift) g))
      (fun i => Fin.cases 0 (Fin.cases (n i) fun j => -n i * w * finiteGraphE0 j)))

/-- The lower-order matrix implements the augmented lower-order equations
on the potential, velocity and four rescaled derivatives. -/
theorem finite_graph_lower_matrix_mulVec
    (ε η A b c z : ℝ) (e Yb : Fin 4 → ℝ) (N : Matrix (Fin 4) (Fin 4) ℝ)
    (h v : ℝ) (q : Fin 4 → ℝ) :
    finiteGraphLowerMatrix ε η A b c z e Yb N *ᵥ Fin.cases h (Fin.cases v q) =
      finiteGraphLowerAction ε η A b c z e Yb N h v q := by
  have h0 (r : ℝ) : (∑ j, (r * finiteGraphE0 j) * q j) = r * q 0 := by
    simp [finiteGraphE0, mul_ite]
  funext i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
  all_goals
    simp only [finiteGraphLowerMatrix, finiteGraphLowerAction, finiteGraphOrdinaryVelocity,
      Matrix.mulVec, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, dotProduct,
      Fin.sum_univ_succ (n := 5), Fin.sum_univ_succ (n := 4), zero_mul, zero_add]
  · rw [h0]
    ring
  · ring
  · rw [h0]
    have hmul (r : ℝ) : (N *ᵥ (r • (finiteGraphJ ε *ᵥ Yb))) i =
        r * (N *ᵥ (finiteGraphJ ε *ᵥ Yb)) i := by
      rw [Matrix.mulVec_smul]
      rfl
    let n := (N *ᵥ (finiteGraphJ ε *ᵥ Yb)) i
    change n * v + (-n) * (η * (finiteGraphWeight ε 0)⁻¹) * q 0 =
      (N *ᵥ ((v - η * (finiteGraphWeight ε 0)⁻¹ * q 0) • (finiteGraphJ ε *ᵥ Yb))) i
    rw [hmul]
    change _ = (v - η * (finiteGraphWeight ε 0)⁻¹ * q 0) * n
    ring

/-- The ordinary velocity is recovered exactly on an actual gradient jet. -/
theorem finite_graph_ordinary_velocity_eq {ε η u : ℝ} (p : Fin 4 → ℝ) (hε : ε ≠ 0) :
    finiteGraphOrdinaryVelocity ε η (u + η * p 0)
      (fun i => finiteGraphWeight ε i * p i) = u := by
  unfold finiteGraphOrdinaryVelocity
  have hw : finiteGraphWeight ε 0 ≠ 0 := by
    simpa only [finiteGraphWeight, ite_true] using pow_ne_zero 2 hε
  rw [mul_assoc η, ← mul_assoc ((finiteGraphWeight ε 0)⁻¹), inv_mul_cancel₀ hw, one_mul]
  exact add_sub_cancel_right _ _


private theorem quadratic_sub_le_of_entrywise {n : Type*} [Fintype n]
    (C D : Matrix n n ℝ) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i j, ‖C i j - D i j‖ ≤ a) (z : n → ℝ) :
    z ⬝ᵥ (C *ᵥ z) - z ⬝ᵥ (D *ᵥ z) ≤
      (Fintype.card n : ℝ) * a * ∑ i, z i ^ 2 := by
  have ht (i j : n) : z i * ((C i j - D i j) * z j) ≤ a * ((z i ^ 2 + z j ^ 2) / 2) := by
    have hp : |z i| * |z j| ≤ (z i ^ 2 + z j ^ 2) / 2 := by
      nlinarith only [sq_nonneg (|z i| - |z j|), sq_abs (z i), sq_abs (z j)]
    calc
      _ ≤ |z i * ((C i j - D i j) * z j)| := le_abs_self _
      _ = |C i j - D i j| * (|z i| * |z j|) := by simp only [abs_mul]; ring
      _ ≤ _ := mul_le_mul (h i j) hp (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ha
  calc
    _ = ∑ i, ∑ j, z i * ((C i j - D i j) * z j) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, sub_mul, mul_sub,
        Finset.sum_sub_distrib]
    _ ≤ ∑ i, ∑ j, a * ((z i ^ 2 + z j ^ 2) / 2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ht i j
    _ = _ := by
      simp only [div_eq_mul_inv, add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, Finset.mul_sum, mul_assoc]
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      ring

/-- A positive mass margin at zero chirp persists uniformly over a compact
parameter set. The hypothesis concerns continuity of the actual matrix
entries in chirp and the parameters on the graph. -/
theorem eventually_finite_graph_mass_lower
    {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    (P : ℝ → X → Matrix (Fin 6) (Fin 6) ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hcont : ∀ x ∈ K, ∀ i j, ContinuousAt (fun y : ℝ × X => P y.1 y.2 i j) (0, x))
    (hzero : ∀ x ∈ K, ∀ z, μ * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (P 0 x *ᵥ z)) :
    ∀ᶠ δ : ℝ in 𝓝 0, ∀ x ∈ K, ∀ z,
      (μ / 2) * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (P δ x *ᵥ z) := by
  have hnear : ∀ᶠ δ : ℝ in 𝓝 0, ∀ x ∈ K, ∀ i j, ‖P 0 x i j - P δ x i j‖ ≤ μ / 12 := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    simp only [Filter.eventually_all]
    intro i j
    have hbase : ContinuousAt (fun y : ℝ × X => P 0 y.2 i j) (0, x) :=
      (hcont x hx i j).comp_of_eq (continuousAt_const.prodMk continuousAt_snd) rfl
    have hh := (hbase.sub (hcont x hx i j)).norm
    have he : ‖P 0 x i j - P 0 x i j‖ < μ / 12 := by
      rw [sub_self, norm_zero]
      positivity
    exact (hh.eventually_lt continuousAt_const he).mono fun _ h => h.le
  filter_upwards [hnear] with δ hδ
  intro x hx z
  have h := quadratic_sub_le_of_entrywise (P 0 x) (P δ x)
    (div_nonneg hμ.le (by norm_num)) (hδ x hx) z
  norm_num at h
  linarith only [h, hzero x hx z]

/-- The finite-graph quadratic estimate at zero chirp gives a uniform
positive mass on a compact family of continuation sections at small chirp. -/
theorem eventually_finite_graph_overlap_mass_lower
    {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    (mode : FiniteGraphNormalization) {ε d₀ a C_A C_B ρ : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hd₀ : 0 < d₀) (ha₀ : 0 < a)
    (d A : ℝ → X → ℝ) (T : ℝ → X → Fin 4 → ℝ)
    (M : ℝ → X → Matrix (Fin 4) (Fin 4) ℝ) (XB : X → Fin 3 → ℝ)
    (hcont : ∀ x ∈ K, ∀ i j, ContinuousAt (fun y : ℝ × X =>
      finiteGraphOverlapMass mode ε (d y.1 y.2) (A y.1 y.2) (T y.1 y.2) (M y.1 y.2) i j) (0, x))
    (hd : ∀ x ∈ K, d₀ ≤ d 0 x) (ha : ∀ x ∈ K, a ≤ A 0 x)
    (hA : ∀ x ∈ K, |A 0 x| ≤ C_A)
    (hB : ∀ x ∈ K, ∀ i, |XB x i| ≤ C_B * ε ^ 2)
    (hT : ∀ x ∈ K, ∀ i, |T 0 x i - finiteGraphTransport ε (d 0 x) (XB x) i| ≤ ρ)
    (hM : ∀ x ∈ K, ∀ i j, |M 0 x i j - finiteGraphSpatialIdentity i j| ≤ ρ)
    (hsmall : ρ / ε ^ 4 + 2 * ρ / d₀ + C_A * ε ^ 4 + C_B * ε ^ 3 / 2 ≤ 1 / 8) :
    ∀ᶠ δ : ℝ in 𝓝 0, ∀ x ∈ K, ∀ z,
      (min a (1 / 2) / 2) * (∑ i, z i ^ 2) ≤
        z ⬝ᵥ (finiteGraphOverlapMass mode ε (d δ x) (A δ x) (T δ x) (M δ x) *ᵥ z) := by
  apply eventually_finite_graph_mass_lower hK _ (lt_min ha₀ (by norm_num)) hcont
  intro x hx z
  exact finite_graph_potential_mass_quadratic_lower mode hε hε₁ hd₀
    (hd x hx) (ha x hx) (hA x hx) (XB x) (T 0 x) (M 0 x)
    (hB x hx) (hT x hx) (hM x hx) hsmall z


/-- Reorder the outer Hessian slots into a symmetric tensor in radial,
clock, and the two orthonormal tangent directions. Mixed slots are split
equally between the two orders, and doubled radial slots retain their scale. -/
@[expose] noncomputable def acousticOuterPhysicalTensor (α L κ : ℝ)
    (p : AcousticOuterFirstJet) : Matrix (Fin 4) (Fin 4) ℝ :=
  let s := acousticOuterSecondSlot α L κ p
  !![2 * s 0, s 1, s 3 / 2, s 4 / 2;
     s 1, s 2, s 5 / 2, s 6 / 2;
     s 3 / 2, s 5 / 2, s 7, s 8 / 2;
     s 4 / 2, s 6 / 2, s 8 / 2, s 9]

/-- The symmetric physical tensor contracts with the covariant Hessian to
give precisely the outer principal part. -/
theorem acoustic_outer_principal_eq_contract (α L κ : ℝ) (p : AcousticOuterFirstJet)
    (J : Matrix (Fin 4) (Fin 4) ℝ) (hs : J.IsSymm) :
    acousticOuterPrincipal α L κ p
      ![2 * J 0 0, 2 * J 1 0, J 1 1, J 0 2, J 0 3, J 1 2, J 1 3, J 2 2, J 2 3, J 3 3] =
      finiteGraphContract (acousticOuterPhysicalTensor α L κ p) J := by
  rw [acoustic_outer_principal_eq_sum_slots]
  simp [finiteGraphContract, acousticOuterPhysicalTensor, Fin.sum_univ_succ,
    hs.apply (0 : Fin 4) 1, hs.apply (2 : Fin 4) 0, hs.apply (3 : Fin 4) 0,
    hs.apply (2 : Fin 4) 1, hs.apply (3 : Fin 4) 1, hs.apply (3 : Fin 4) 2]
  ring

/-- Normal and tangential coefficients of the physical derivative fields
on the graph. The rows after the radial row describe the clock field and
the two tangent fields by their components in the four graph directions. -/
@[expose] noncomputable def acousticOuterSectionFrame (Bₜ : ℝ) (YB : Fin 4 → ℝ)
    (W : Matrix (Fin 3) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 5) ℝ :=
  Matrix.of <| Fin.cases (Fin.cases Bₜ⁻¹ (fun _ => 0))
    (fun i => Fin.cases (-(W i ⬝ᵥ YB) / Bₜ) (W i))

/-- The graph-frame coefficients implement the fixed-height chain rule
for an arbitrary physical radial and tangential direction. -/
theorem fderiv_acoustic_outer_section_frame
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B F : ℝ × E → ℝ} {x : ℝ × E} {ρ : ℝ × E → ℝ}
    (hB : DifferentiableAt ℝ B x) (hF : DifferentiableAt ℝ F x)
    (hρ : DifferentiableAt ℝ ρ (B x, x.2)) (hp : ρ (B x, x.2) = x.1)
    (hinv : (fun q => B (ρ q, q.2)) =ᶠ[𝓝 (B x, x.2)] Prod.fst)
    (hd : fderiv ℝ B x (1, 0) ≠ 0) (Y : Fin 4 → E)
    (W : Matrix (Fin 3) (Fin 4) ℝ) (i : Fin 4) :
    let w := Fin.cases (1, 0) (fun j => (0, ∑ k, W j k • Y k)) i
    let S := acousticOuterSectionFrame (fderiv ℝ B x (1, 0))
      (fun k => fderiv ℝ B x (0, Y k)) W
    fderiv ℝ (fun q => F (ρ q, q.2)) (B x, x.2) w =
      S i ⬝ᵥ Fin.cases (fderiv ℝ F x (1, 0)) (fun k => fderiv ℝ F x (0, Y k)) := by
  dsimp only
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Fin.cases_zero, fderiv_movingSection_pullback hB hF hρ hp hinv hd]
    simp only [acousticOuterSectionFrame, Matrix.of_apply, Fin.cases_zero, dotProduct,
      Fin.sum_univ_succ (n := 4), Fin.cases_succ, zero_mul, Finset.sum_const_zero, add_zero,
      show ((0, 0) : ℝ × E) = 0 from rfl, map_zero, sub_zero, zero_add, one_div]
  · rw [Fin.cases_succ, fderiv_movingSection_pullback hB hF hρ hp hinv hd]
    have hl (D : (ℝ × E) →L[ℝ] ℝ) :
        D (0, ∑ k, W j k • Y k) = W j ⬝ᵥ fun k => D (0, Y k) := by
      have he : ((0, ∑ k, W j k • Y k) : ℝ × E) = ∑ k, W j k • (0, Y k) := by
        ext
        · simp [Prod.fst_sum]
        · simp [Prod.snd_sum]
      rw [he, map_sum]
      simp only [dotProduct, map_smul, smul_eq_mul]
    rw [hl, hl]
    simp only [acousticOuterSectionFrame, Matrix.of_apply, Fin.cases_succ, dotProduct,
      Fin.sum_univ_succ (n := 4), Fin.cases_zero, zero_sub]
    exact add_comm _ _

/-- Pull the principal tensor back to the graph. The normal, mixed, and
spatial blocks of this congruence determine the coefficients of the system. -/
@[expose] noncomputable def acousticOuterSectionTensor (C : Matrix (Fin 4) (Fin 4) ℝ)
    (S : Matrix (Fin 4) (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  S.transpose * C * S

/-- The chart change preserves symmetry of the principal coefficient. -/
theorem acoustic_outer_section_tensor_isSymm {C : Matrix (Fin 4) (Fin 4) ℝ}
    (hC : C.IsSymm) (S : Matrix (Fin 4) (Fin 5) ℝ) :
    (acousticOuterSectionTensor C S).IsSymm := by
  change (S.transpose * C * S).transpose = _
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hC.eq]
  exact (Matrix.mul_assoc _ _ _).symm

/-- The three principal coefficients after replacing normal differentiation
of the potential by `b u`. The input tensor includes the scalar normalization
of the equation. -/
@[expose] noncomputable def acousticOuterGraphPrincipal (b : ℝ)
    (C : Matrix (Fin 5) (Fin 5) ℝ) :
    ℝ × (Fin 4 → ℝ) × Matrix (Fin 4) (Fin 4) ℝ :=
  (b * C 0 0, fun i => b * (C 0 i.succ + C i.succ 0),
    Matrix.of fun i j => -C i.succ j.succ / b)

/-- The terms from differentiating `b u` and the shifted first and zeroth
coefficients in the moving frame. The rate of the clock is one in the first
tangential direction and zero in the other chart directions. -/
@[expose] noncomputable def acousticOuterGraphLower (b bt : ℝ) (Yb : Fin 4 → ℝ)
    (C : Matrix (Fin 5) (Fin 5) ℝ) (D : Fin 5 → ℝ) (E γ : ℝ) :
    ℝ × (Fin 4 → ℝ) × ℝ :=
  let k : Fin 5 := 1
  (C 0 0 * bt + (∑ i : Fin 4, (C 0 i.succ + C i.succ 0) * Yb i) +
      b * (D 0 - γ * (C 0 k + C k 0)),
    fun i => D i.succ - γ * (C i.succ k + C k i.succ),
    E - γ * D k + γ ^ 2 * C k k)


/-- Rewrite the shifted scalar operator using ordinary derivatives of the
potential and the relation `hₜ = b u`. The ordered spatial jet is retained. -/
theorem acoustic_outer_graph_scalar_eq
    {R : Type*} [CommRing R] [Algebra ℝ R]
    (ev : R →ₐ[ℝ] ℝ) (Dₜ : Derivation ℝ R R) (Y : Fin 4 → Derivation ℝ R R)
    (b u h : R) (hb : ev b ≠ 0) (ht : Dₜ h = b * u)
    (htY : ∀ i, Function.Commute (Dₜ : R → R) (Y i : R → R))
    (C : Matrix (Fin 5) (Fin 5) ℝ) (D : Fin 5 → ℝ) (E γ : ℝ) :
    let W : Fin 5 → Derivation ℝ R R := Fin.cases Dₜ Y
    let P := acousticOuterGraphPrincipal (ev b) C
    let Q := acousticOuterGraphLower (ev b) (ev (Dₜ b)) (fun i => ev (Y i b)) C D E γ
    (∑ i, ∑ j, C i j * ev (W i (W j h))) +
      (∑ i, (D i - γ * (C i 1 + C 1 i)) * ev (W i h)) +
      (E - γ * D 1 + γ ^ 2 * C 1 1) * ev h =
    P.1 * ev (Dₜ u) + P.2.1 ⬝ᵥ (fun i => ev (Y i u)) -
      ev b * finiteGraphContract P.2.2 (Matrix.of fun i j => ev (Y i (Y j h))) +
      Q.1 * ev u + Q.2.1 ⬝ᵥ (fun i => ev (Y i h)) + Q.2.2 * ev h := by
  dsimp only [acousticOuterGraphPrincipal, acousticOuterGraphLower]
  have htime : ev (Dₜ (Dₜ h)) = ev b * ev (Dₜ u) + ev (Dₜ b) * ev u := by
    rw [ht, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      mul_comm (ev u)]
  have hmixed (i : Fin 4) : ev (Y i (Dₜ h)) = ev b * ev (Y i u) + ev (Y i b) * ev u := by
    rw [ht, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      mul_comm (ev u)]
  have hs : ev b * finiteGraphContract (Matrix.of fun i j : Fin 4 =>
        -C i.succ j.succ / ev b) (Matrix.of fun i j => ev (Y i (Y j h))) =
      -(∑ i : Fin 4, ∑ j : Fin 4, C i.succ j.succ * ev (Y i (Y j h))) := by
    simp only [finiteGraphContract, Matrix.of_apply, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    field_simp [hb]
  rw [hs]
  simp only [Fin.sum_univ_succ (n := 4), Fin.cases_zero, Fin.cases_succ, htime,
    htY _ h, hmixed, dotProduct]
  rw [ht, map_mul]
  simp only [mul_add, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  ring

/-- The ordinary potential gradient gives the two transformed first-order
equations with the exact lower-order action, including the shifted potential
term. The forcing remains in the velocity equation. -/
theorem finite_graph_shifted_system_at
    {R : Type*} [CommRing R] [Algebra ℝ R]
    (ev : R →ₐ[ℝ] ℝ) (Dₜ : Derivation ℝ R R) (Y : Fin 4 → Derivation ℝ R R)
    (b u h : R) {ε η : ℝ} (hε : ε ≠ 0) (hb : ev b ≠ 0)
    (ht : Dₜ h = b * u)
    (htY : ∀ i, Function.Commute (Dₜ : R → R) (Y i : R → R))
    (hY : ∀ i, Function.Commute (Y i : R → R) (Y 0 : R → R))
    (A c z f : ℝ) (T e : Fin 4 → ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hgraph : A * ev (Dₜ u) + T ⬝ᵥ (fun i => ev (Y i u)) -
      ev b * finiteGraphContract M (Matrix.of fun i j => ev (Y i (Y j h))) +
      c * ev u + e ⬝ᵥ (fun i => ev (Y i h)) + z * ev h = f) :
    let v := u + η • Y 0 h
    let q := fun i => finiteGraphWeight ε i • Y i h
    let N := finiteGraphModifiedMatrix ε η A (ev b) T M
    let S := finiteGraphLowerAction ε η A (ev b) c z e (fun i => ev (Y i b)) N
      (ev h) (ev v) (fun i => ev (q i))
    ev (Dₜ h) = S 0 ∧
    A * ev (Dₜ v) + finiteGraphModifiedTransport η A (ev b) T ⬝ᵥ (fun i => ev (Y i v)) -
      ev b * finiteGraphContract (finiteGraphJ ε * N)
        (Matrix.of fun i j => ev (Y i (q j))) = S 1 + f ∧
    (N *ᵥ (fun i => ev (Dₜ (q i)) + η * ev b * ev (Y 0 (q i)) -
        ev b * (finiteGraphJ ε *ᵥ (fun j => ev (Y j v))) i)) =
      fun i => S i.succ.succ := by
  dsimp only
  have heq := finite_graph_system_at ev Dₜ Y u b (fun i => Y i h) (η := η) hε hb A c
    (f - z * ev h) T e M (fun i => congrArg ev (hY i h))
    (fun i => congrArg ev ((htY i h).trans (congrArg (Y i) ht)))
    (eq_sub_of_add_eq hgraph)
  dsimp only at heq
  have hu :
      finiteGraphOrdinaryVelocity ε η (ev (u + η • Y 0 h))
        (fun i => ev (finiteGraphWeight ε i • Y i h)) = ev u := by
    simp only [map_add, map_smul, smul_eq_mul]
    exact finite_graph_ordinary_velocity_eq (fun i => ev (Y i h)) hε
  simp only [finiteGraphLowerAction, hu, Fin.cases_zero, Fin.cases_succ, show (1 : Fin 6) = (0 : Fin 5).succ from rfl]
  refine ⟨by rw [ht, map_mul], ?_, ?_⟩
  · linarith only [heq.1]
  · exact congrArg (fun w => finiteGraphModifiedMatrix ε η A (ev b) T M *ᵥ w)
      (funext fun i => by simpa only [Pi.smul_apply, smul_eq_mul, mul_comm (ev u)] using heq.2 i)


section ContinuousMultipliers

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X] {ν : Measure X}

omit [MeasurableSpace X] [BorelSpace X] in
private theorem continuous_matrix_entry_bound (P : C(X, Fin 6 → Fin 6 → ℝ))
    (x : X) (i j : Fin 6) : ‖P x i j‖ ≤ ‖P‖ :=
  (norm_le_pi_norm (P x i) j).trans
    ((norm_le_pi_norm (P x) i).trans (ContinuousMap.norm_coe_le_norm P x))

private noncomputable def continuousMatrixAction (P : C(X, Fin 6 → Fin 6 → ℝ)) :
    L2Array (Fin 6) ν →L[ℝ] L2Array (Fin 6) ν :=
  l2MatrixMultiplier (a := fun x => Matrix.of (P x))
    (fun i j => ((continuous_apply j).comp ((continuous_apply i).comp P.continuous)).measurable)
    (B := ‖P‖₊) (continuous_matrix_entry_bound P)

private theorem continuous_matrix_action_ae (P : C(X, Fin 6 → Fin 6 → ℝ))
    (u : L2Array (Fin 6) ν) :
    ∀ᵐ x ∂ν, ∀ i, continuousMatrixAction P u i x = ∑ j, P x i j * u j x :=
  l2MatrixMultiplier_apply_ae _ _ u

/-- Continuous matrices on compact sections act on square-integrable arrays
by a continuous linear map of the coefficients. -/
noncomputable def continuousMatrixMultiplier :
    C(X, Fin 6 → Fin 6 → ℝ) →L[ℝ] (L2Array (Fin 6) ν →L[ℝ] L2Array (Fin 6) ν) :=
  LinearMap.mkContinuous
    { toFun := continuousMatrixAction
      map_add' := fun P Q => by
        ext u : 1
        change _ = continuousMatrixAction P u + continuousMatrixAction Q u
        apply PiLp.ext
        intro i
        rw [PiLp.add_apply]
        apply Lp.ext
        filter_upwards [continuous_matrix_action_ae (P + Q) u, continuous_matrix_action_ae P u,
          continuous_matrix_action_ae Q u,
          Lp.coeFn_add (continuousMatrixAction P u i) (continuousMatrixAction Q u i)]
          with x h hP hQ hadd
        rw [h i, hadd]
        change _ = continuousMatrixAction P u i x + continuousMatrixAction Q u i x
        rw [hP i, hQ i]
        simp only [add_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c P => by
        ext u : 1
        rw [RingHom.id_apply]
        change _ = c • continuousMatrixAction P u
        apply PiLp.ext
        intro i
        rw [PiLp.smul_apply]
        apply Lp.ext
        filter_upwards [continuous_matrix_action_ae (c • P) u, continuous_matrix_action_ae P u,
          Lp.coeFn_smul c (continuousMatrixAction P u i)] with x h hP hsmul
        rw [h i, hsmul]
        change _ = c * continuousMatrixAction P u i x
        rw [hP i, Finset.mul_sum]
        simp only [smul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc] }
    6 (fun P => by
      change ‖continuousMatrixAction (ν := ν) P‖ ≤ _
      unfold continuousMatrixAction
      simpa only [Fintype.card_fin, Nat.cast_ofNat, coe_nnNorm] using
        norm_l2MatrixMultiplier_le (μ := ν)
          (a := fun x => Matrix.of (P x))
          (fun i j => ((continuous_apply j).comp ((continuous_apply i).comp P.continuous)).measurable)
          (B := ‖P‖₊) (continuous_matrix_entry_bound P))

/-- The lifted continuous matrix has its pointwise action almost everywhere. -/
theorem continuous_matrix_multiplier_ae (P : C(X, Fin 6 → Fin 6 → ℝ))
    (u : L2Array (Fin 6) ν) :
    ∀ᵐ x ∂ν, ∀ i, continuousMatrixMultiplier P u i x = ∑ j, P x i j * u j x :=
  continuous_matrix_action_ae P u

/-- An operator derivative follows by applying the continuous multiplier
map to a derivative in the uniform norm. -/
theorem hasDerivAt_continuous_matrix_multiplier
    {P : ℝ → C(X, Fin 6 → Fin 6 → ℝ)} {P' : C(X, Fin 6 → Fin 6 → ℝ)}
    {s : ℝ} (hP : HasDerivAt P P' s) :
    HasDerivAt (fun r => continuousMatrixMultiplier (ν := ν) (P r))
      (continuousMatrixMultiplier P') s :=
  (continuousMatrixMultiplier (ν := ν)).hasFDerivAt.comp_hasDerivAt s hP

end ContinuousMultipliers


section ContinuationInterval

local notation "Transverse" => OuterTorus × UnitSphere
local notation "SectionL2" => L2Array (Fin 6) outerTransverseMeasure

private theorem compact_matrix_family_bound
    {K X : Type*} [TopologicalSpace K] [CompactSpace K] [TopologicalSpace X] [CompactSpace X]
    (H : C(K × X, Fin 6 → Fin 6 → ℝ)) :
    ∃ B : ℝ≥0, ∀ t x i j, ‖H (t, x) i j‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_univ.bddAbove_image H.continuous.norm.continuousOn)
  refine ⟨⟨max B 0, le_max_right _ _⟩, fun t x i j => ?_⟩
  exact (norm_le_pi_norm (H (t, x) i) j).trans ((norm_le_pi_norm (H (t, x)) i).trans
    ((hB (mem_image_of_mem _ (mem_univ (t, x)))).trans (le_max_left _ _)))

/-- The continuation mass, four fluxes, and lower-order multiplier exist on a
closed interval with their pointwise values. Extending time by projection
onto the interval gives the globally bounded representatives required by the
Galerkin interface. -/
theorem exists_shifted_outer_interval_multipliers
    {l r : ℝ} (hlr : l ≤ r) (mode : FiniteGraphNormalization) (ε : ℝ)
    (d A : Icc l r → Transverse → ℝ) (T : Icc l r → Transverse → Fin 4 → ℝ)
    (M : Icc l r → Transverse → Matrix (Fin 4) (Fin 4) ℝ)
    (L : C(Icc l r × Transverse, Fin 6 → Fin 6 → ℝ))
    (hm : Continuous (fun y : Icc l r × Transverse => fun i j : Fin 6 =>
      finiteGraphOverlapMass mode ε (d y.1 y.2) (A y.1 y.2) (T y.1 y.2) (M y.1 y.2) i j))
    (hs : ∀ k, Continuous (fun y : Icc l r × Transverse => fun i j : Fin 6 =>
      finiteGraphOverlapFlux mode ε (d y.1 y.2) (A y.1 y.2) (T y.1 y.2) (M y.1 y.2) k i j)) :
    ∃ (P : FiniteGraphOverlapCoefficients Transverse) (Q : ℝ → SectionL2 →L[ℝ] SectionL2),
      P.mode = mode ∧ P.ε = ε ∧
      (∀ t x, P.d t x = d (projIcc l r hlr t) x ∧ P.A t x = A (projIcc l r hlr t) x ∧
        P.T t x = T (projIcc l r hlr t) x ∧ P.M t x = M (projIcc l r hlr t) x) ∧
      Continuous (P.mass (ν := outerTransverseMeasure)) ∧
      (∀ k, Continuous (P.flux (ν := outerTransverseMeasure) k)) ∧ Continuous Q ∧
      ∀ t u, ∀ᵐ x ∂outerTransverseMeasure, ∀ i,
        Q t u i x = ∑ j, L (projIcc l r hlr t, x) i j * u j x := by
  let Hm : C(Icc l r × Transverse, Fin 6 → Fin 6 → ℝ) := ⟨_, hm⟩
  let Hs (k : Fin 4) : C(Icc l r × Transverse, Fin 6 → Fin 6 → ℝ) := ⟨_, hs k⟩
  let p := projIcc l r hlr
  obtain ⟨Bm, hBm⟩ := compact_matrix_family_bound Hm
  have heach (k : Fin 4) := compact_matrix_family_bound (Hs k)
  choose Bs hBs using heach
  let BF : ℝ≥0 := ∑ k, Bs k
  have hBF (k : Fin 4) : Bs k ≤ BF :=
    Finset.single_le_sum (fun i _ => (bot_le : 0 ≤ Bs i)) (Finset.mem_univ k)
  let P : FiniteGraphOverlapCoefficients Transverse :=
    { mode := mode
      ε := ε
      d := d ∘ p
      A := A ∘ p
      T := T ∘ p
      M := M ∘ p
      massBound := Bm
      fluxBound := BF
      massMeasurable := fun t i j =>
        ((continuous_apply j).comp ((continuous_apply i).comp (Hm.curry (p t)).continuous)).measurable
      massBounded := fun t x i j => hBm (p t) x i j
      fluxMeasurable := fun k t i j =>
        ((continuous_apply j).comp
          ((continuous_apply i).comp ((Hs k).curry (p t)).continuous)).measurable
      fluxBounded := fun k t x i j => (hBs k (p t) x i j).trans (NNReal.coe_le_coe.mpr (hBF k)) }
  let Q (t : ℝ) : SectionL2 →L[ℝ] SectionL2 := continuousMatrixMultiplier (L.curry (p t))
  have hmul (H : C(Icc l r × Transverse, Fin 6 → Fin 6 → ℝ)) :
      Continuous (fun t => continuousMatrixMultiplier (ν := outerTransverseMeasure) (H.curry (p t))) :=
    continuousMatrixMultiplier.continuous.comp (H.curry.continuous.comp continuous_projIcc)
  refine ⟨P, Q, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, hmul L, ?_⟩
  · convert hmul Hm using 1
    funext t
    ext u : 1
    apply PiLp.ext
    intro i
    apply Lp.ext
    filter_upwards [l2MatrixMultiplier_apply_ae (P.massMeasurable t) (P.massBounded t) u,
      continuous_matrix_multiplier_ae (Hm.curry (p t)) u] with x h₁ h₂
    exact (h₁ i).trans (h₂ i).symm
  · intro k
    convert hmul (Hs k) using 1
    funext t
    ext u : 1
    apply PiLp.ext
    intro i
    apply Lp.ext
    filter_upwards [l2MatrixMultiplier_apply_ae (P.fluxMeasurable k t) (P.fluxBounded k t) u,
      continuous_matrix_multiplier_ae ((Hs k).curry (p t)) u] with x h₁ h₂
    exact (h₁ i).trans (h₂ i).symm
  · intro t u
    exact continuous_matrix_multiplier_ae (L.curry (p t)) u

end ContinuationInterval


section AngularMultipliers

local notation "Transverse" => OuterTorus × UnitSphere
local notation "SectionL2" => L2Array (Fin 6) outerTransverseMeasure

/-- Translation and rotation transport the multiplier by composition of its
entries with the same torus–sphere map. -/
theorem shifted_acoustic_pullback_matrix_multiplier
    (θ : OuterTorus) (Q : Space ≃ₗᵢ[ℝ] Space) (P : C(Transverse, Fin 6 → Fin 6 → ℝ))
    (u : SectionL2) :
    shiftedAcousticPullback θ Q (continuousMatrixMultiplier P u) =
      continuousMatrixMultiplier (P.comp (torusSphereTransform θ Q)) (shiftedAcousticPullback θ Q u) := by
  let F := torusSphereTransform θ Q
  let hF := measurePreserving_torusSphereTransform θ Q
  have ha (w : SectionL2) : ∀ᵐ x ∂outerTransverseMeasure, ∀ i,
      shiftedAcousticPullback θ Q w i x = w i (F x) :=
    eventually_all.mpr fun i => Lp.coeFn_compMeasurePreserving (w i) hF
  apply PiLp.ext
  intro i
  apply Lp.ext
  filter_upwards [ha (continuousMatrixMultiplier P u), ha u,
    hF.quasiMeasurePreserving.ae (continuous_matrix_multiplier_ae P u),
    continuous_matrix_multiplier_ae (P.comp F) (shiftedAcousticPullback θ Q u)]
    with x h₁ h₂ h₃ h₄
  rw [h₁ i, h₃ i, h₄ i]
  exact Finset.sum_congr rfl fun j _ => by rw [h₂ j]; rfl

private theorem shifted_acoustic_coefficient_flow_zero (J : ℝ)
    (i : ShiftedAcousticTangentialLetter) :
    torusSphereTransform (shiftedAcousticTangentialPhase i 0)
      (shiftedAcousticTangentialRotation J i 0) = ContinuousMap.id Transverse := by
  have hθ : shiftedAcousticTangentialPhase i 0 = 0 := by
    cases i with
    | inl j => simp [shiftedAcousticTangentialPhase, outerPhaseShift]
    | inr j => rfl
  have hQ : shiftedAcousticTangentialRotation J i 0 = LinearIsometryEquiv.refl ℝ Space := by
    cases i with
    | inl j => rfl
    | inr j =>
      apply LinearIsometryEquiv.ext
      intro x
      change rotPlane j (j + 1) (ne_fin_three_succ j) (J⁻¹ * 0) x = x
      rw [mul_zero, rot_plane_zero_apply]
  rw [hθ, hQ]
  ext x : 1
  change (x.1 + 0, sphereMap (LinearIsometryEquiv.refl ℝ Space) x.2) = x
  rw [add_zero]
  rfl

/-- Both independent angle flows and all three rotation flows give multiplier
derivatives from derivatives of the continuous matrix entries in the uniform
norm. The transported operators satisfy the product rule intertwining identity. -/
theorem shifted_acoustic_matrix_multiplier_flow
    (J : ℝ) (i : ShiftedAcousticTangentialLetter)
    (P P' : C(Transverse, Fin 6 → Fin 6 → ℝ))
    (hP : HasDerivAt (fun s : ℝ => P.comp
      (torusSphereTransform (shiftedAcousticTangentialPhase i s)
        (shiftedAcousticTangentialRotation J i s))) P' 0) :
    ∃ a : ℝ → SectionL2 →L[ℝ] SectionL2,
      a 0 = continuousMatrixMultiplier P ∧
      HasDerivAt a (continuousMatrixMultiplier P') 0 ∧
      ∀ r u, shiftedAcousticPullback (shiftedAcousticTangentialPhase i r)
        (shiftedAcousticTangentialRotation J i r) (continuousMatrixMultiplier P u) =
        a r (shiftedAcousticPullback (shiftedAcousticTangentialPhase i r)
          (shiftedAcousticTangentialRotation J i r) u) := by
  have hzero : P.comp (torusSphereTransform (shiftedAcousticTangentialPhase i 0)
      (shiftedAcousticTangentialRotation J i 0)) = P := by
    rw [shifted_acoustic_coefficient_flow_zero]
    exact ContinuousMap.comp_id _
  refine ⟨fun r => continuousMatrixMultiplier (P.comp
      (torusSphereTransform (shiftedAcousticTangentialPhase i r)
        (shiftedAcousticTangentialRotation J i r))), congrArg _ hzero,
      hasDerivAt_continuous_matrix_multiplier hP, ?_⟩
  intro r u
  exact shifted_acoustic_pullback_matrix_multiplier _ _ P u

/-- Bounds for the coefficient multipliers and all the selected derivative
multipliers are uniform on a compact family, including the shift parameter.
The finite label type can index arbitrary prescribed words in the angles and
rotations. -/
theorem exists_uniform_shifted_outer_multiplier_bound
    {K I : Type*} [TopologicalSpace K] [CompactSpace K] [Fintype I]
    (P : I → K → C(Transverse, Fin 6 → Fin 6 → ℝ)) (hP : ∀ i, Continuous (P i)) :
    ∃ B : ℝ≥0, ∀ i k, ‖continuousMatrixMultiplier (ν := outerTransverseMeasure) (P i k)‖ ≤ B := by
  have hb (i : I) : ∃ B : ℝ, ∀ k, ‖continuousMatrixMultiplier (ν := outerTransverseMeasure)
      (P i k)‖ ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image
      ((continuousMatrixMultiplier.continuous.comp (hP i)).norm.continuousOn)
    exact ⟨B, fun k => hB (mem_image_of_mem _ (mem_univ k))⟩
  choose C hC using hb
  refine ⟨⟨∑ i, max (C i) 0, Finset.sum_nonneg fun _ _ => le_max_right _ _⟩, fun i k => ?_⟩
  exact (hC i k).trans ((le_max_left _ _).trans
    (Finset.single_le_sum (fun j _ => le_max_right (C j) 0) (Finset.mem_univ i)))

end AngularMultipliers


/-- A jointly continuous pointwise derivative on a compact transverse space
is a derivative in the uniform norm. This applies to coefficient fields
pulled back by any of the five tangential flows. -/
theorem hasDerivAt_continuous_matrix_of_pointwise
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (P V : ℝ → C(X, Fin 6 → Fin 6 → ℝ))
    (hV : Continuous (fun y : ℝ × X => V y.1 y.2))
    (hP : ∀ r x, HasDerivAt (fun s => P s x) (V r x) r) :
    HasDerivAt P (V 0) 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hnear : ∀ᶠ s : ℝ in 𝓝 0, ∀ x : X, ‖V s x - V 0 x‖ ≤ c := by
    have h := isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun s x => ‖V s x - V 0 x‖ ≤ c) (x₀ := (0 : ℝ))
      (fun x _ => by
        have hD : Continuous (fun y : ℝ × X => ‖V y.1 y.2 - V 0 y.2‖) :=
          (hV.sub (hV.comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_snd))).norm
        have h₀ : ‖V 0 x - V 0 x‖ < c := by simpa using hc
        exact ((hD.continuousAt (x := (0, x))).eventually_lt continuousAt_const h₀).mono
          fun _ h => h.le)
    exact h.mono fun _ h x => h x (mem_univ _)
  obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff.mp hnear
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hd] with s hs
  simp only [zero_add]
  apply (ContinuousMap.norm_le _ (mul_nonneg hc.le (norm_nonneg _))).2
  intro x
  let g (t : ℝ) := P (t * s) x - (t * s) • V 0 x
  have hg (t : ℝ) :
      HasDerivAt g (s • (V (t * s) x - V 0 x)) t := by
    have ht := (hasDerivAt_id' t).mul_const s
    have h := ((hP (t * s) x).scomp t ht).sub (ht.smul_const (V 0 x))
    rw [smul_sub]
    exact (by simpa only [one_mul] using h :
      HasDerivAt (((fun r => P r x) ∘ fun r => r * s) - fun r => (r * s) • V 0 x)
        (s • V (t * s) x - s • V 0 x) t)
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖s • (V (t * s) x - V 0 x)‖ ≤ c * ‖s‖ := by
    rw [norm_smul, mul_comm c]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply hball (y := t * s) _ x
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg ht.1]
    have hz : |s| < d := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hs
    exact (mul_le_of_le_one_left (abs_nonneg s) ht.2).trans_lt hz
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hg t).hasDerivWithinAt) (fun t ht => hbound t ⟨ht.1, ht.2.le⟩)
  convert h using 1
  change ‖P s x - P 0 x - s • V 0 x‖ = ‖g 1 - g 0‖
  simp only [g, one_mul, zero_mul, zero_smul, sub_zero]
  rw [sub_right_comm]


/-- Read the coefficients of the first jet in the same physical frame as
the second-jet tensor. The radial entry contains the factor two in `R`. -/
@[expose] noncomputable def acousticOuterPhysicalFirst (α L κ δ : ℝ)
    (p : AcousticOuterFirstJet) (H : AcousticOuterSecondJet) : Fin 4 → ℝ :=
  let D := fderiv ℝ (fun q => acousticOuterResidual α L κ δ q H) p
  ![D (2, 0, 0, 0), D (0, 1, 0, 0), D (0, 0, 1, 0), D (0, 0, 0, 1)]

/-- The first differential of the residual contracts the physical first
derivatives with the four coefficients of the linearization. -/
theorem acoustic_outer_first_eq_dot (α L κ δ : ℝ)
    (p : AcousticOuterFirstJet) (H : AcousticOuterSecondJet) (v : Fin 4 → ℝ) :
    fderiv ℝ (fun q => acousticOuterResidual α L κ δ q H) p (2 * v 0, v 1, v 2, v 3) =
      acousticOuterPhysicalFirst α L κ δ p H ⬝ᵥ v := by
  let D := fderiv ℝ (fun q => acousticOuterResidual α L κ δ q H) p
  have he : (2 * v 0, v 1, v 2, v 3) =
      v 0 • ((2, 0, 0, 0) : AcousticOuterFirstJet) + v 1 • (0, 1, 0, 0) +
        v 2 • (0, 0, 1, 0) + v 3 • (0, 0, 0, 1) := by
    simp [smul_eq_mul, mul_comm]
  change D _ = _
  rw [he]
  simp only [map_add, map_smul, smul_eq_mul, acousticOuterPhysicalFirst, dotProduct,
    Fin.sum_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
    show (0 : Fin 3).succ = (1 : Fin 4) from rfl,
    show (0 : Fin 2).succ.succ = (2 : Fin 4) from rfl,
    show (0 : Fin 1).succ.succ.succ = (3 : Fin 4) from rfl,
    Finset.univ_eq_empty, Finset.sum_empty, add_zero, D]
  ring

/-- The chart derivative of the physical frame contributes a first-order
term in the moving variables. The connection coefficients may include the
covariant Hessian correction in the spherical directions. -/
@[expose] noncomputable def acousticOuterSectionFirst
    (C : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → ℝ) (S : Matrix (Fin 4) (Fin 5) ℝ)
    (Γ : Fin 4 → Fin 4 → Fin 5 → ℝ) (a : Fin 5) : ℝ :=
  ∑ i, D i * S i a + ∑ i, ∑ j, C i j * Γ i j a

/-- When differentiating a moving-frame expression, the first derivative of
the frame contributes once for every ordered pair of physical derivatives. -/
theorem acoustic_outer_ordered_section_derivative
    {R : Type*} [CommRing R] [Algebra ℝ R]
    (ev : R →ₐ[ℝ] ℝ) (W : Fin 5 → Derivation ℝ R R)
    (S : Fin 4 → Fin 5 → R) (h : R) (i j : Fin 4) :
    let V := fun i f => ∑ a, S i a * W a f
    ev (V i (V j h)) =
      (∑ a, ∑ b, ev (S i a) * ev (S j b) * ev (W a (W b h))) +
        ∑ b, (∑ a, ev (S i a) * ev (W a (S j b))) * ev (W b h) := by
  dsimp only
  simp only [map_sum, map_mul, Derivation.leibniz, smul_eq_mul, map_add,
    Finset.mul_sum, Finset.sum_mul, mul_add, Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

/-- The spatial graph coefficient is symmetric because it is a scalar
multiple of the tangential block of the pulled-back Hessian coefficient. -/
theorem acoustic_outer_graph_spatial_isSymm (b : ℝ)
    {C : Matrix (Fin 5) (Fin 5) ℝ} (hC : C.IsSymm) :
    (acousticOuterGraphPrincipal b C).2.2.IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [acousticOuterGraphPrincipal, Matrix.of_apply, hC.apply i.succ j.succ]

/-- The continuation forcing occupies the velocity row. Its scalar entry
uses the physical normalization in `acoustic_outer_continuation_source_eq`. -/
@[expose] noncomputable def acousticOuterContinuationForcing (α L κ d ε : ℝ)
    (p : AcousticOuterFirstJet) (F : ℝ) : Fin 6 → ℝ :=
  Fin.cases 0 (Fin.cases (acousticOuterContinuationSource α L κ d ε p F) fun _ => 0)

/-- Pointwise matrix coercivity on each section gives the operator bound
used by Galerkin evolution for the realized mass. -/
theorem shifted_outer_interval_mass_coercive
    (P : FiniteGraphOverlapCoefficients (OuterTorus × UnitSphere)) (t : ℝ) {c : ℝ}
    (hP : ∀ x z, c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (finiteGraphOverlapMass P.mode P.ε (P.d t x) (P.A t x) (P.T t x) (P.M t x) *ᵥ z))
    (u : L2Array (Fin 6) outerTransverseMeasure) :
    c * ‖u‖ ^ 2 ≤ inner ℝ u (P.mass t u) := by
  unfold FiniteGraphOverlapCoefficients.mass
  exact mul_norm_sq_le_inner_l2MatrixMultiplier (P.massMeasurable t) (P.massBounded t) hP u


/-- Rate of the height in the evolution parameter of each continuation
interval, where `d` is minus the derivative in the unscaled parameter. -/
@[expose] noncomputable def FiniteGraphNormalization.heightRate
    (mode : FiniteGraphNormalization) (ε d : ℝ) : ℝ :=
  match mode with
  | .transition => -ε ^ 2 * d
  | .outgoing => -d

/-- Scalar coefficient on the residual expressed in the normalized potential.
It incorporates both the potential and residual rescalings of the interval. -/
@[expose] noncomputable def FiniteGraphNormalization.residualScale
    (mode : FiniteGraphNormalization) (ε d : ℝ) : ℝ :=
  match mode with
  | .transition => d * ε ^ 2
  | .outgoing => d * ε

/-- Explicit normal and tangential frame coefficients for an outer
continuation interval. The clock field is the first graph derivation. -/
@[expose] noncomputable def acousticOuterContinuationFrame (mode : FiniteGraphNormalization)
    (ε d : ℝ) (YB : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ) :
    Matrix (Fin 4) (Fin 5) ℝ :=
  acousticOuterSectionFrame (mode.heightRate ε d) YB
    (Matrix.of (Fin.cases finiteGraphE0 (fun i => Fin.cases 0 (X i))))

/-- The concrete principal coefficient in a continuation interval, with
the normalization and fixed-height chain rule already incorporated. -/
@[expose] noncomputable def acousticOuterContinuationTensor (mode : FiniteGraphNormalization)
    (ε d α L κ : ℝ) (p : AcousticOuterFirstJet) (YB : Fin 4 → ℝ)
    (X : Matrix (Fin 2) (Fin 3) ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  mode.residualScale ε d • acousticOuterSectionTensor (acousticOuterPhysicalTensor α L κ p)
    (acousticOuterContinuationFrame mode ε d YB X)

/-- The fully normalized lower-order multiplier in a continuation interval.
`Γ` is the covariant derivative of the moving frame in the physical
directions, expressed in graph directions. -/
@[expose] noncomputable def acousticOuterContinuationLowerMatrix
    (mode : FiniteGraphNormalization) (ε d α L κ δ γ : ℝ)
    (p : AcousticOuterFirstJet) (H : AcousticOuterSecondJet)
    (YB Yb : Fin 4 → ℝ) (bt : ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ)
    (Γ : Fin 4 → Fin 4 → Fin 5 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  let b := mode.b ε d
  let η := mode.eta ε
  let C := acousticOuterContinuationTensor mode ε d α L κ p YB X
  let D := mode.residualScale ε d • acousticOuterSectionFirst (acousticOuterPhysicalTensor α L κ p)
    (acousticOuterPhysicalFirst α L κ δ p H) (acousticOuterContinuationFrame mode ε d YB X) Γ
  let (A, T, M) := acousticOuterGraphPrincipal b C
  let (c, e, z) := acousticOuterGraphLower b bt Yb C D 0 γ
  let N := finiteGraphModifiedMatrix ε η A b T M
  finiteGraphLowerMatrix ε η A b c z e Yb N

/-- The mass of the normalized shifted system in the moving frame. -/
@[expose] noncomputable def acousticOuterContinuationMass
    (mode : FiniteGraphNormalization) (ε d α L κ : ℝ) (p : AcousticOuterFirstJet)
    (YB : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  let (A, T, M) := acousticOuterGraphPrincipal (mode.b ε d)
    (acousticOuterContinuationTensor mode ε d α L κ p YB X)
  finiteGraphOverlapMass mode ε d A T M

/-- The four normalized fluxes, with no shift dependence in the principal part. -/
@[expose] noncomputable def acousticOuterContinuationFlux
    (mode : FiniteGraphNormalization) (ε d α L κ : ℝ) (p : AcousticOuterFirstJet)
    (YB : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ) (k : Fin 4) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  let (A, T, M) := acousticOuterGraphPrincipal (mode.b ε d)
    (acousticOuterContinuationTensor mode ε d α L κ p YB X)
  finiteGraphOverlapFlux mode ε d A T M k


private theorem finite_graph_contract_eq_trace
    (C J : Matrix (Fin 4) (Fin 4) ℝ) : finiteGraphContract C J = Matrix.trace (C * Jᵀ) := by
  simp only [finiteGraphContract, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.transpose_apply]

/-- Moving the frame map from the Hessian to the coefficient gives precisely
the congruence used in the normal, mixed, and tangential blocks. -/
theorem acoustic_outer_section_contract (C : Matrix (Fin 4) (Fin 4) ℝ)
    (S : Matrix (Fin 4) (Fin 5) ℝ) (J : Matrix (Fin 5) (Fin 5) ℝ) :
    finiteGraphContract C (S * J * Sᵀ) =
      Matrix.trace (acousticOuterSectionTensor C S * Jᵀ) := by
  simp only [finite_graph_contract_eq_trace, Matrix.transpose_mul, Matrix.transpose_transpose,
    acousticOuterSectionTensor]
  rw [← Matrix.mul_assoc C S, ← Matrix.mul_assoc (C * S) Jᵀ, Matrix.trace_mul_cycle,
    ← Matrix.mul_assoc Sᵀ C]

/-- Moving derivatives of the frame and the physical first-order term
collect into the first-order coefficient of the pulled-back equation. -/
theorem acoustic_outer_section_first_eq_dot
    (C : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → ℝ) (S : Matrix (Fin 4) (Fin 5) ℝ)
    (Γ : Fin 4 → Fin 4 → Fin 5 → ℝ) (v : Fin 5 → ℝ) :
    D ⬝ᵥ (S *ᵥ v) + finiteGraphContract C (Matrix.of fun i j => Γ i j ⬝ᵥ v) =
      (fun a => acousticOuterSectionFirst C D S Γ a) ⬝ᵥ v := by
  simp only [acousticOuterSectionFirst, dotProduct, Matrix.mulVec, finiteGraphContract,
    Matrix.of_apply, Finset.mul_sum, Finset.sum_mul, add_mul, Finset.sum_add_distrib]
  have h₁ : (∑ i : Fin 4, ∑ j : Fin 5, D i * (S i j * v j)) =
      ∑ j : Fin 5, ∑ i : Fin 4, D i * S i j * v j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h₂ : (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 5, C i j * (Γ i j k * v k)) =
      ∑ k : Fin 5, ∑ i : Fin 4, ∑ j : Fin 4, C i j * Γ i j k * v k := by
    calc
      _ = ∑ i : Fin 4, ∑ k : Fin 5, ∑ j : Fin 4, C i j * (Γ i j k * v k) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k : Fin 5, ∑ i : Fin 4, ∑ j : Fin 4, C i j * (Γ i j k * v k) :=
        Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by ring
  rw [← h₁, ← h₂]

/-- The physical first and second variation contracts against the pulled-back
coefficients, including the derivative of the moving frame. -/
theorem acoustic_outer_linearization_section_eq
    (α L κ δ : ℝ) (p : AcousticOuterFirstJet) (H : AcousticOuterSecondJet)
    (S : Matrix (Fin 4) (Fin 5) ℝ) (J : Matrix (Fin 5) (Fin 5) ℝ)
    (Γ : Fin 4 → Fin 4 → Fin 5 → ℝ) (v : Fin 5 → ℝ)
    (hs : (S * J * Sᵀ + Matrix.of fun i j => Γ i j ⬝ᵥ v).IsSymm) :
    let K := S * J * Sᵀ + Matrix.of fun i j => Γ i j ⬝ᵥ v
    let w := S *ᵥ v
    acousticOuterPrincipal α L κ p
        ![2 * K 0 0, 2 * K 1 0, K 1 1, K 0 2, K 0 3, K 1 2, K 1 3, K 2 2, K 2 3, K 3 3] +
      fderiv ℝ (fun b => acousticOuterResidual α L κ δ b H) p (2 * w 0, w 1, w 2, w 3) =
      Matrix.trace (acousticOuterSectionTensor (acousticOuterPhysicalTensor α L κ p) S * Jᵀ) +
        (fun a => acousticOuterSectionFirst (acousticOuterPhysicalTensor α L κ p)
          (acousticOuterPhysicalFirst α L κ δ p H) S Γ a) ⬝ᵥ v := by
  dsimp only
  rw [acoustic_outer_principal_eq_contract _ _ _ _ _ hs, acoustic_outer_first_eq_dot]
  have hadd (C K₁ K₂ : Matrix (Fin 4) (Fin 4) ℝ) :
      finiteGraphContract C (K₁ + K₂) = finiteGraphContract C K₁ + finiteGraphContract C K₂ := by
    simp only [finiteGraphContract, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  rw [hadd, acoustic_outer_section_contract, ← acoustic_outer_section_first_eq_dot]
  ring


/-- The physical Hessian tensor is symmetric in the orthonormal frame. -/
theorem acoustic_outer_physical_tensor_isSymm (α L κ : ℝ) (p : AcousticOuterFirstJet) :
    (acousticOuterPhysicalTensor α L κ p).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The spatial principal coefficient in either normalized moving frame is
symmetric, so the augmented graph mass and fluxes are symmetric. -/
theorem acoustic_outer_continuation_symmetrizer_isSymm
    (mode : FiniteGraphNormalization) (ε d α L κ : ℝ) (p : AcousticOuterFirstJet)
    (YB : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ) :
    (acousticOuterContinuationMass mode ε d α L κ p YB X).IsSymm ∧
      ∀ k, (acousticOuterContinuationFlux mode ε d α L κ p YB X k).IsSymm := by
  have hC := acoustic_outer_section_tensor_isSymm
    (acoustic_outer_physical_tensor_isSymm α L κ p) (acousticOuterContinuationFrame mode ε d YB X)
  have hCs : (acousticOuterContinuationTensor mode ε d α L κ p YB X).IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    unfold acousticOuterContinuationTensor
    rw [Matrix.smul_apply, Matrix.smul_apply, hC.apply i j]
  have hM := acoustic_outer_graph_spatial_isSymm (mode.b ε d) hCs
  exact finite_graph_potential_symmetrizer_isSymm mode ε d _ _ hM

/-- The velocity row of the forcing is the physical shifted trial source,
with the normalization obtained by differentiating the outer residual. -/
theorem acoustic_outer_continuation_forcing_velocity_eq {α L δ γ ε d : ℝ}
    {G V : ℝ × ℝ × Space → ℝ} {z : ℝ × Space} {e : OrthonormalBasis (Fin 3) ℝ Space}
    (he : e 0 = (sphereNormalize z.2 : Space))
    (hα : 0 < α) (hL : 0 < L) (hLam₁ : α * L < 1) (hy : z.2 ≠ 0)
    {v : AcousticOuterFirstJet} {K : AcousticOuterSecondJet} :
    let ψ := outerSimilarityGraph α L G
    let u : ℝ × Space → ℝ := fun y => V (y.1, (nullPlaneCoords (α * L) 1 ‖y.2‖).2,
      (sphereNormalize y.2 : Space))
    let κ := (nullPlaneCoords (α * L) 1 ‖z.2‖).2
    let ang := sphereNormalize z.2
    let q := (z.1, κ, (ang : Space))
    let P := fun s (x : ℝ × ℝ × Space) => G x +
      s * (ε / 2) * Real.exp (-γ * (x.1 - z.1)) * V x
    let j := fun s => scaledAcousticGraphJet (nullSphereRadius (α * L)) (P s) z.1 κ ang e
    let p := acousticOuterFirst ∘ j
    let H := acousticOuterSecond ∘ j
    ContDiffAt ℝ 2 ψ z → ContDiffAt ℝ 2 u z →
    1 + (trialDegreeJet δ (fun i : Fin 4 => Prod.fst (spacetimeBasisDirection i)) trialChartDirection 0 ψ z).2.1 0 ≠ 0 →
    (let J := trialDegreeJet δ (fun i : Fin 4 => Prod.fst (spacetimeBasisDirection i)) trialChartDirection 0 ψ z
     trialAcousticMassSq (z, J.1, J.2.1) ≠ 0) →
    ScaledAcousticJet.chartDenom α L κ ≠ 0 →
    (∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 (P s) q ∧
      0 < phaseGraphSlope α (P s) q ∧ 0 < phaseGraphMetricNumerator α L (P s) z.1 κ ang) →
    HasDerivAt p v 0 → HasDerivAt H K 0 →
    graphTrialAcoustic α δ (fun w : (ℝ × Space) × ℝ => ψ w.1) (z, 0) = 0 →
    d * ε * (acousticOuterPrincipal α L κ (p 0) K +
      fderiv ℝ (fun b => acousticOuterResidual α L κ δ b (H 0)) (p 0) v) =
      acousticOuterContinuationForcing α L κ d ε (p 0)
        (graphTrialShiftedPhaseLinearization α δ γ ψ u z) 1 := by
  intro ψ u κ ang q P j p H hψ hu hs hm hd hnear hp hH hzero
  change _ = acousticOuterContinuationSource α L κ d ε (p 0)
    (graphTrialShiftedPhaseLinearization α δ γ ψ u z)
  exact acoustic_outer_continuation_source_eq (δ := δ) (γ := γ) (ε := ε) (d := d)
    (G := G) (V := V) he hα hL hLam₁ hy hψ hu hs hm hd hnear hp hH hzero


private theorem finite_graph_potential_mass_mulVec (A : ℝ) (N : Matrix (Fin 4) (Fin 4) ℝ)
    (h : ℝ) (U : Fin 5 → ℝ) :
    finiteGraphPotentialMass A N *ᵥ Fin.cases h U = Fin.cases h (finiteGraphMass A N *ᵥ U) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp only [finiteGraphPotentialMass, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fin.sum_univ_succ (n := 5), Fin.cases_zero, Fin.cases_succ, zero_mul, one_mul,
      Finset.sum_const_zero, add_zero, zero_add]

private theorem finite_graph_potential_flux_mulVec (ε η A b : ℝ) (T : Fin 4 → ℝ)
    (N : Matrix (Fin 4) (Fin 4) ℝ) (k : Fin 4) (h : ℝ) (U : Fin 5 → ℝ) :
    finiteGraphPotentialPrincipal ε η A b T N k *ᵥ Fin.cases h U =
      Fin.cases 0 (finiteGraphPrincipal ε η A b T N k *ᵥ U) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp only [finiteGraphPotentialPrincipal, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fin.sum_univ_succ (n := 5), Fin.cases_zero, Fin.cases_succ, zero_mul,
      Finset.sum_const_zero, zero_add]

/-- Actual compatible potential jets satisfy the matrix system with the
potential row, the velocity forcing, and the symmetric gradient rows. -/
theorem finite_graph_shifted_matrix_system_at
    {R : Type*} [CommRing R] [Algebra ℝ R]
    (ev : R →ₐ[ℝ] ℝ) (Dₜ : Derivation ℝ R R) (Y : Fin 4 → Derivation ℝ R R)
    (b u h : R) {ε η : ℝ} (hε : ε ≠ 0) (hb : ev b ≠ 0)
    (ht : Dₜ h = b * u)
    (htY : ∀ i, Function.Commute (Dₜ : R → R) (Y i : R → R))
    (hY : ∀ i, Function.Commute (Y i : R → R) (Y 0 : R → R))
    (A c z f : ℝ) (T e : Fin 4 → ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hgraph : A * ev (Dₜ u) + T ⬝ᵥ (fun i => ev (Y i u)) -
      ev b * finiteGraphContract M (Matrix.of fun i j => ev (Y i (Y j h))) +
      c * ev u + e ⬝ᵥ (fun i => ev (Y i h)) + z * ev h = f) :
    let v := u + η • Y 0 h
    let q := fun i => finiteGraphWeight ε i • Y i h
    let U := fun g : R → ℝ => Fin.cases (g h) (Fin.cases (g v) (fun i => g (q i)))
    let N := finiteGraphModifiedMatrix ε η A (ev b) T M
    finiteGraphPotentialMass A N *ᵥ U (ev ∘ Dₜ) +
      (∑ k, finiteGraphPotentialPrincipal ε η A (ev b) T N k *ᵥ U (ev ∘ Y k)) =
      finiteGraphLowerMatrix ε η A (ev b) c z e (fun i => ev (Y i b)) N *ᵥ U ev +
        Fin.cases 0 (Fin.cases f fun _ => 0) := by
  dsimp only
  obtain ⟨hh, hv, hq⟩ := finite_graph_shifted_system_at ev Dₜ Y b u h hε hb ht htY hY
    A c z f T e M hgraph
  dsimp only at hh hv hq
  simp_rw [finite_graph_potential_mass_mulVec, finite_graph_potential_flux_mulVec,
    finite_graph_mass_mulVec, finite_graph_principal_mulVec, finite_graph_lower_matrix_mulVec]
  funext i
  rw [Pi.add_apply, Pi.add_apply, Finset.sum_apply]
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
  · simpa only [Fin.cases_zero, Finset.sum_const_zero, add_zero, Function.comp_apply] using hh
  · simp only [Fin.cases_succ, Fin.cases_zero, Function.comp_apply, dotProduct,
      Matrix.mulVec, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← add_sub_assoc]
    exact hv
  · have hi := congrFun hq i
    let N := finiteGraphModifiedMatrix ε η A (ev b) T M
    let vy : Fin 4 → ℝ := fun k => ev (Y k (u + η • Y 0 h))
    let qy : Fin 4 → Fin 4 → ℝ :=
      fun k j => ev (Y k (finiteGraphWeight ε j • Y j h))
    let qt : Fin 4 → ℝ := fun j => ev (Dₜ (finiteGraphWeight ε j • Y j h))
    change (N *ᵥ qt) i +
      (∑ k, (-ev b * (N * finiteGraphJ ε) i k * vy k +
        (if k = 0 then η * ev b * (N *ᵥ qy k) i else 0))) = _
    simp only [Fin.cases_succ, add_zero]
    change (N *ᵥ (fun j => qt j + η * ev b * qy 0 j -
      ev b * (finiteGraphJ ε *ᵥ vy) j)) i = _ at hi
    rw [← hi, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    have hc :
        (∑ k, -ev b * (N * finiteGraphJ ε) i k * vy k) =
          -ev b * (N *ᵥ (finiteGraphJ ε *ᵥ vy)) i := by
      rw [Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, mul_assoc, Finset.mul_sum]
    rw [hc]
    have hv' : (fun j => qt j + η * ev b * qy 0 j -
        ev b * (finiteGraphJ ε *ᵥ vy) j) =
        qt + ((η * ev b) • qy 0) - ev b • (finiteGraphJ ε *ᵥ vy) := rfl
    rw [hv', Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Realize the concrete continuation matrices at fixed chirp and shift on a
closed graph interval. The matrix fields are expressed in terms of the
background jets and moving-frame derivatives. -/
theorem exists_acoustic_outer_continuation_multipliers
    {l r : ℝ} (hlr : l ≤ r) (mode : FiniteGraphNormalization) (ε α L δ γ : ℝ)
    (d κ : Icc l r → (OuterTorus × UnitSphere) → ℝ)
    (p : Icc l r → (OuterTorus × UnitSphere) → AcousticOuterFirstJet)
    (H : Icc l r → (OuterTorus × UnitSphere) → AcousticOuterSecondJet)
    (YB Yb : Icc l r → (OuterTorus × UnitSphere) → Fin 4 → ℝ)
    (bt : Icc l r → (OuterTorus × UnitSphere) → ℝ)
    (X : Icc l r → (OuterTorus × UnitSphere) → Matrix (Fin 2) (Fin 3) ℝ)
    (Γ : Icc l r → (OuterTorus × UnitSphere) → Fin 4 → Fin 4 → Fin 5 → ℝ) :
    let mass := fun t x => acousticOuterContinuationMass mode ε (d t x) α L (κ t x)
      (p t x) (YB t x) (X t x)
    let flux := fun k t x => acousticOuterContinuationFlux mode ε (d t x) α L (κ t x)
      (p t x) (YB t x) (X t x) k
    let lower := fun t x => acousticOuterContinuationLowerMatrix mode ε (d t x) α L (κ t x)
      δ γ (p t x) (H t x) (YB t x) (Yb t x) (bt t x) (X t x) (Γ t x)
    Continuous (fun y : Icc l r × (OuterTorus × UnitSphere) => fun i j : Fin 6 => mass y.1 y.2 i j) →
    (∀ k, Continuous (fun y : Icc l r × (OuterTorus × UnitSphere) => fun i j : Fin 6 =>
      flux k y.1 y.2 i j)) →
    Continuous (fun y : Icc l r × (OuterTorus × UnitSphere) => fun i j : Fin 6 => lower y.1 y.2 i j) →
    ∃ (P : FiniteGraphOverlapCoefficients (OuterTorus × UnitSphere))
      (Q : ℝ → L2Array (Fin 6) outerTransverseMeasure →L[ℝ] L2Array (Fin 6) outerTransverseMeasure),
      Continuous (P.mass (ν := outerTransverseMeasure)) ∧
      (∀ k, Continuous (P.flux (ν := outerTransverseMeasure) k)) ∧ Continuous Q ∧
      (∀ t x, finiteGraphOverlapMass P.mode P.ε (P.d t x) (P.A t x) (P.T t x) (P.M t x) =
        mass (projIcc l r hlr t) x) ∧
      (∀ k t x, finiteGraphOverlapFlux P.mode P.ε (P.d t x) (P.A t x) (P.T t x) (P.M t x) k =
        flux k (projIcc l r hlr t) x) ∧
      ∀ t u, ∀ᵐ x ∂outerTransverseMeasure, ∀ i,
        Q t u i x = ∑ j, lower (projIcc l r hlr t) x i j * u j x := by
  intro mass flux lower hm hs hq
  let C := fun t x => acousticOuterGraphPrincipal (mode.b ε (d t x))
    (acousticOuterContinuationTensor mode ε (d t x) α L (κ t x) (p t x) (YB t x) (X t x))
  obtain ⟨P, Q, hmode, hε, hfields, hPm, hPs, hQ, hpoint⟩ :=
    exists_shifted_outer_interval_multipliers hlr mode ε d (fun t x => (C t x).1)
      (fun t x => (C t x).2.1) (fun t x => (C t x).2.2)
      ⟨fun y => fun i j => lower y.1 y.2 i j, hq⟩ hm hs
  refine ⟨P, Q, hPm, hPs, hQ, ?_, ?_, hpoint⟩
  · intro t x
    obtain ⟨hd, ha, ht, hj⟩ := hfields t x
    rw [hmode, hε, hd, ha, ht, hj]
    rfl
  · intro k t x
    obtain ⟨hd, ha, ht, hj⟩ := hfields t x
    rw [hmode, hε, hd, ha, ht, hj]
    rfl


/-- Joint continuity of translation in either angle and of rotation in each
of the three coordinate planes. -/
theorem continuous_shifted_acoustic_coefficient_flow (J : ℝ)
    (i : ShiftedAcousticTangentialLetter) :
    Continuous (fun y : ℝ × (OuterTorus × UnitSphere) =>
      torusSphereTransform (shiftedAcousticTangentialPhase i y.1)
        (shiftedAcousticTangentialRotation J i y.1) y.2) := by
  cases i with
  | inl k =>
    let Ω : ℝ × ℝ := if k = 0 then (1, 0) else (0, 1)
    have hΩ : Continuous (outerPhaseShift Ω) :=
      ((AddCircle.continuous_mk' 1).comp (continuous_const.mul continuous_id)).prodMk
        ((AddCircle.continuous_mk' 1).comp (continuous_const.mul continuous_id))
    change Continuous (fun y : ℝ × (OuterTorus × UnitSphere) =>
      (y.2.1 + outerPhaseShift Ω y.1, y.2.2))
    exact ((continuous_fst.comp continuous_snd).add (hΩ.comp continuous_fst)).prodMk
      (continuous_snd.comp continuous_snd)
  | inr k =>
    have h : Continuous (fun y : ℝ × (OuterTorus × UnitSphere) =>
        rotPlane k (k + 1) (ne_fin_three_succ k) (J⁻¹ * y.1) (y.2.2 : Space)) :=
      (continuous_rot_plane k (k + 1) (ne_fin_three_succ k)).comp
        ((continuous_fst.const_mul J⁻¹).prodMk
          (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)))
    change Continuous (fun y : ℝ × (OuterTorus × UnitSphere) =>
      (y.2.1 + 0, sphereMap (rotPlane k (k + 1) (ne_fin_three_succ k) (J⁻¹ * y.1)) y.2.2))
    exact ((continuous_fst.comp continuous_snd).add continuous_const).prodMk
      (h.subtype_mk _)

/-- The pointwise derivative of a matrix along either coordinate angle or
any of the three rotations gives the derivative of its multiplier in
operator norm. The derivative field is transported by the same flow. -/
theorem hasDerivAt_shifted_outer_multiplier_of_pointwise
    (J : ℝ) (i : ShiftedAcousticTangentialLetter)
    (P D : C(OuterTorus × UnitSphere, Fin 6 → Fin 6 → ℝ))
    (hD : ∀ s x, HasDerivAt (fun r => P (torusSphereTransform
        (shiftedAcousticTangentialPhase i r) (shiftedAcousticTangentialRotation J i r) x))
      (D (torusSphereTransform (shiftedAcousticTangentialPhase i s)
        (shiftedAcousticTangentialRotation J i s) x)) s) :
    HasDerivAt (fun r => continuousMatrixMultiplier (ν := outerTransverseMeasure)
      (P.comp (torusSphereTransform (shiftedAcousticTangentialPhase i r)
        (shiftedAcousticTangentialRotation J i r)))) (continuousMatrixMultiplier D) 0 := by
  let F (s : ℝ) := torusSphereTransform (shiftedAcousticTangentialPhase i s)
    (shiftedAcousticTangentialRotation J i s)
  have h := hasDerivAt_continuous_matrix_of_pointwise (fun s => P.comp (F s))
    (fun s => D.comp (F s)) (D.continuous.comp (continuous_shifted_acoustic_coefficient_flow J i)) hD
  have he : D.comp (F 0) = D := by
    dsimp only [F]
    rw [shifted_acoustic_coefficient_flow_zero]
    exact ContinuousMap.comp_id _
  exact he ▸ hasDerivAt_continuous_matrix_multiplier h


/-- The unscaled tangent vector of a cyclic rotation, with the orientation
of the tangential section flow. -/
@[expose] noncomputable def acousticOuterRotationVector (y : Space) (i : Fin 3) : Space :=
  y i • EuclideanSpace.basisFun (Fin 3) ℝ (i + 1) -
    y (i + 1) • EuclideanSpace.basisFun (Fin 3) ℝ i

/-- The three cyclic rotation fields resolve the tangent projection.
This identity allows a local orthonormal frame to use the same three fields
as the Galerkin section, including at points where one rotation vanishes. -/
theorem acoustic_outer_rotation_resolution (y v : Space) :
    (∑ i, inner ℝ (acousticOuterRotationVector y i) v • acousticOuterRotationVector y i) =
      ‖y‖ ^ 2 • v - inner ℝ y v • y := by
  have hcyc₀ : (0 : Fin 3) + 1 = 1 := rfl
  have hcyc₁ : (1 : Fin 3) + 1 = 2 := rfl
  have hcyc₂ : (2 : Fin 3) + 1 = 0 := rfl
  apply PiLp.ext
  intro k
  fin_cases k <;>
    simp [Fin.sum_univ_succ, acousticOuterRotationVector, hcyc₀, hcyc₁, hcyc₂,
      PiLp.inner_apply, PiLp.norm_sq_eq_of_L2, EuclideanSpace.basisFun_apply,
      PiLp.single_apply, Real.norm_eq_abs, sq_abs, RCLike.inner_apply, smul_eq_mul] <;> ring

/-- The orthonormal tangent fields of the covariant jet, written in terms of
the globally defined cyclic rotations. Both frames use the same inverse
radius scale. -/
@[expose] noncomputable def acousticOuterRotationCoordinates (y : Space)
    (e : OrthonormalBasis (Fin 3) ℝ Space) : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j => inner ℝ (acousticOuterRotationVector y j) (e i.succ)

/-- The frame coefficients reconstruct each orthonormal tangent direction
from the three rotation generators. -/
theorem acoustic_outer_rotation_coordinates_eq {y : UnitSphere}
    {e : OrthonormalBasis (Fin 3) ℝ Space} (he : e 0 = (y : Space))
    (J : ℝ) (i : Fin 2) :
    (∑ j, acousticOuterRotationCoordinates (y : Space) e i j •
      (J⁻¹ • acousticOuterRotationVector (y : Space) j)) = J⁻¹ • e i.succ := by
  have hn : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  have horth : inner ℝ (y : Space) (e i.succ) = 0 := by
    rw [← he, e.orthonormal.inner_eq_zero (Fin.succ_ne_zero i).symm]
  simp only [acousticOuterRotationCoordinates, Matrix.of_apply, smul_comm _ J⁻¹, ← Finset.smul_sum]
  rw [acoustic_outer_rotation_resolution, hn, one_pow, one_smul, horth, zero_smul, sub_zero]


/-- At a background solution the differential of the physical outer
operator uses the moved principal and first coefficients. The derivative
of its scalar prefactor vanishes by the background equation. -/
theorem hasDerivAt_acoustic_outer_operator_moving_frame
    {α L κ δ a t : ℝ} {ang : UnitSphere}
    {e : OrthonormalBasis (Fin 3) ℝ Space} {G : ℝ → ℝ × ℝ × Space → ℝ}
    (he : e 0 = (ang : Space))
    (hG : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 2 (G s) (a, κ, (ang : Space)))
    (hd : ScaledAcousticJet.chartDenom α L κ ≠ 0)
    (hw : ∀ᶠ s in 𝓝 t, phaseGraphSlope α (G s) (a, κ, (ang : Space)) ≠ 0)
    (hzero : scaledAcousticGraphRhs α L δ (G t) a κ ang = 0)
    (S : Matrix (Fin 4) (Fin 5) ℝ) (J : Matrix (Fin 5) (Fin 5) ℝ)
    (Γ : Fin 4 → Fin 4 → Fin 5 → ℝ) (v : Fin 5 → ℝ)
    (hs : (S * J * Sᵀ + Matrix.of fun i j => Γ i j ⬝ᵥ v).IsSymm) :
    let j := fun s => scaledAcousticGraphJet (nullSphereRadius (α * L)) (G s) a κ ang e
    let p := acousticOuterFirst ∘ j
    let H := acousticOuterSecond ∘ j
    let K := S * J * Sᵀ + Matrix.of fun i j => Γ i j ⬝ᵥ v
    let w := S *ᵥ v
    HasDerivAt p (2 * w 0, w 1, w 2, w 3) t →
    HasDerivAt H
      ![2 * K 0 0, 2 * K 1 0, K 1 1, K 0 2, K 0 3, K 1 2, K 1 3, K 2 2, K 2 3, K 3 3] t →
    acousticOuterNumerator α L κ (p t) ≠ 0 → acousticOuterSlope α (p t) ≠ 0 →
    HasDerivAt (fun s => acousticOuterPrefactor α L κ (p s) *
      scaledAcousticGraphRhs α L δ (G s) a κ ang)
      (acousticOuterPrefactor α L κ (p t) *
        (Matrix.trace (acousticOuterSectionTensor (acousticOuterPhysicalTensor α L κ (p t)) S * Jᵀ) +
          (fun a => acousticOuterSectionFirst (acousticOuterPhysicalTensor α L κ (p t))
            (acousticOuterPhysicalFirst α L κ δ (p t) (H t)) S Γ a) ⬝ᵥ v)) t := by
  intro j p H K w hp hH hN hwt
  have h := hasDerivAt_acousticOuterPhaseOperator (δ := δ) he hG hd hw hp hH hN hwt
  simp only [hzero, mul_zero, add_zero] at h
  exact h.congr_deriv (congrArg (acousticOuterPrefactor α L κ (p t) * ·)
    (acoustic_outer_linearization_section_eq α L κ δ (p t) (H t) S J Γ v hs))


/-- Derivative of the moving-frame coefficients with the physical connection
subtracted. In the radial and clock rows the physical connection is zero. -/
@[expose] noncomputable def acousticOuterCovariantFrameCorrection
    {R : Type*} [CommRing R] [Algebra ℝ R]
    (ev : R →ₐ[ℝ] ℝ) (W : Fin 5 → Derivation ℝ R R)
    (S : Fin 4 → Fin 5 → R) (ω : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (i j : Fin 4) (b : Fin 5) : ℝ :=
  (∑ a, ev (S i a) * ev (W a (S j b))) - ∑ k, ω i j k * ev (S k b)

/-- The covariant second jet contains both the Hessian congruence and the
frame derivative, including the connection term for the spherical Hessian. -/
theorem acoustic_outer_covariant_section_derivative
    {R : Type*} [CommRing R] [Algebra ℝ R]
    (ev : R →ₐ[ℝ] ℝ) (W : Fin 5 → Derivation ℝ R R)
    (S : Fin 4 → Fin 5 → R) (ω : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (h : R) (i j : Fin 4) :
    let V := fun i f => ∑ a, S i a * W a f
    let F := Matrix.of fun i a => ev (S i a)
    let J := Matrix.of fun a b => ev (W a (W b h))
    ev (V i (V j h)) - ∑ k, ω i j k * ev (V k h) =
      (F * J * Fᵀ) i j +
        (fun b => acousticOuterCovariantFrameCorrection ev W S ω i j b) ⬝ᵥ
          (fun b => ev (W b h)) := by
  dsimp only
  rw [acoustic_outer_ordered_section_derivative]
  have h₁ :
      (∑ a, ∑ b, ev (S i a) * ev (S j b) * ev (W a (W b h))) =
        ((Matrix.of fun i a => ev (S i a)) * (Matrix.of fun a b => ev (W a (W b h))) *
          (Matrix.of fun i a => ev (S i a))ᵀ) i j := by
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [h₁]
  simp only [acousticOuterCovariantFrameCorrection, dotProduct, sub_mul,
    Finset.sum_sub_distrib, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [add_sub_assoc]
  congr 2
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring


/-- Tangential derivatives restricted to the trial space for the four
continuation fluxes. In period-one coordinates the clock is the specified
linear combination of the two independent angle generators. -/
noncomputable def acousticOuterTrialFluxDeriv (N : ℕ) (J : ℝ) (Ω : ℝ × ℝ) :
    Fin 4 → shiftedAcousticTrial N →L[ℝ] L2Array (Fin 6) outerTransverseMeasure :=
  let V := shiftedAcousticTrial N
  let D := shiftedAcousticTrialTangentialDeriv N J
  Fin.cases (V.subtypeL.comp (Ω.1 • D (.inl 0) + Ω.2 • D (.inl 1)))
    (fun i => V.subtypeL.comp (D (.inr i)))


/-- The radial factor in the physical forcing identity after selecting the
scalar residual normalization of the interval. -/
@[expose] noncomputable def FiniteGraphNormalization.sourceRadialScale
    (mode : FiniteGraphNormalization) (ε d : ℝ) : ℝ :=
  match mode with
  | .transition => d / ε ^ 3
  | .outgoing => -d / ε

/-- Multiplying the physical continuation source by the radial normalization
gives the scalar residual multiplier of the selected interval. -/
theorem finite_graph_source_radial_scale_mul (mode : FiniteGraphNormalization)
    {ε : ℝ} (hε : ε ≠ 0) (d : ℝ) :
    mode.sourceRadialScale ε d * ε =
      match mode with
      | .transition => d / ε ^ 2
      | .outgoing => -d := by
  cases mode <;> unfold FiniteGraphNormalization.sourceRadialScale <;> field_simp [hε]

end NLW
