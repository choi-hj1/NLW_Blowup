module

public import NLW.Acoustic.OuterExactSphere
public import NLW.Acoustic.OuterExactSlab
import all NLW.Acoustic.FiniteClock
import all NLW.Acoustic.OuterExactReference
import all NLW.Acoustic.OuterExactCaps
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.SeedLocalFrameContinuation
import NLW.Acoustic.OuterDampingReadback
import NLW.Acoustic.OuterExactReadout
import NLW.Acoustic.OuterDampingRow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The time derivative of the exact solution

Section 6.2, (6.3). The derivative of the solution array in the evolution parameter is given by the
equation. By the bounds of the comparison function its product with the lower bound `c` of the time
matrix is at most a multiple of `ε ^ (-p)` times the array and its first tangential words, plus a
multiple of the residual of the comparison function.
-/

public section

open Filter Metric Set
open scoped ContDiff Matrix Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Phys" => AcousticPhysicalSectionPoint

private theorem mulVec_le (A : Fin 6 → Fin 6 → ℝ) (v : Vec) : ‖Matrix.of A *ᵥ v‖ ≤ 6 * (‖A‖ * ‖v‖) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  change ‖∑ j, A i j * v j‖ ≤ _
  have h : ∀ j ∈ Finset.univ, ‖A i j * v j‖ ≤ ‖A‖ * ‖v‖ := fun j _ ↦ by
    rw [norm_mul]
    exact mul_le_mul ((norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i)) (norm_le_pi_norm v j) (norm_nonneg _) (norm_nonneg _)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum h).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

private theorem dot_le (z w : Vec) : z ⬝ᵥ w ≤ 6 * (‖z‖ * ‖w‖) := by
  change ∑ j, z j * w j ≤ _
  have h : ∀ j ∈ Finset.univ, z j * w j ≤ ‖z‖ * ‖w‖ := fun j _ ↦ by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (norm_le_pi_norm z j) (norm_le_pi_norm w j) (abs_nonneg _) (norm_nonneg _)
  refine (Finset.sum_le_sum h).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

private theorem sq_norm_le_sum (z : Vec) : ‖z‖ ^ 2 ≤ ∑ j, z j ^ 2 := by
  have h₀ : 0 ≤ ∑ j, z j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h : ‖z‖ ≤ Real.sqrt (∑ j, z j ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j ↦ ?_
    refine Real.abs_le_sqrt ?_
    exact Finset.single_le_sum (f := fun j ↦ z j ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  calc ‖z‖ ^ 2 ≤ Real.sqrt (∑ j, z j ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := Real.sq_sqrt h₀

/-- The flux sum over the clock and the rotations as a sum over the five letters. -/
private theorem flux_sum (Ω : Angles) (S : Fin 4 → Fin 6 → Fin 6 → ℝ) (d : Letter → Vec) :
    ∑ j, Matrix.of (S j) *ᵥ finiteAcousticClockDirections Ω d j =
      ∑ l, Matrix.of (finiteAcousticGeneratorFlux Ω S l) *ᵥ d l := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_succ, Fin.sum_univ_two]
  congr 1
  change Matrix.of (S 0) *ᵥ (Ω.1 • d (.inl 0) + Ω.2 • d (.inl 1)) =
    (Ω.1 • Matrix.of (S 0)) *ᵥ d (.inl 0) + (Ω.2 • Matrix.of (S 0)) *ᵥ d (.inl 1)
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.smul_mulVec]

variable {mode : FiniteGraphNormalization} {M p : ℕ} {C : ℝ} {m₀ : ℝ → ℝ} {lam tau w σ ε α L J : ℝ} {Ω : Angles}
  {height ref : Phys → ℝ} {a b a' b' c s₀ Ctr μ : ℝ} {n k : ℕ} {pole : Fin n → UnitSphere} {ρ : Fin n → Space → UnitSphere}
  {G : List Letter → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}

/-- The coefficients of the comparison at a point near the pole of a cap: for states at most `ε ^ p` they and their first derivatives are at
most `ε ^ (-p)`, and the forcing at zero is at most the residual. -/
private theorem coefficients_le
    (h : OuterExactComparison mode M C m₀ lam tau w p σ ε α L J Ω height ref a b c s₀ Ctr pole ρ)
    (hnet : OuterExactNet pole ρ) (hε : 0 < ε) (i : Fin n) {t : ℝ} (ht : t ∈ Ioo a b) (θ : Angles) (y : UnitSphere)
    (hy : (y : Space) ∈ acousticSphericalCap (pole i) (1 / 4)) :
    let B := acousticCapBackground (pole i) y (acousticPhysicalTensorBackground mode ε J Ω height ref (t, θ, y))
    ‖(outerExactCoefficients mode ε α L 0 0 Ω (B, 0)).2.2.2‖ ≤ σ ∧ ∀ u : Vec, ‖u‖ ≤ ε ^ p →
      (B, u) ∈ finiteAcousticPointDomain mode ε α L 0 ∧ ∀ i ≤ M + 1,
        ‖iteratedFDeriv ℝ i (outerExactCoefficients mode ε α L 0 0 Ω) (B, u)‖ ≤ (ε ^ p)⁻¹ := by
  intro B
  let F := outerExactCapBackground mode ε J Ω height ref (pole i) (ρ i)
  have hF : ContDiff ℝ ∞ F := contDiff_outerExactCapBackground hε.ne' h.height_smooth
    h.reference_smooth h.height_rate (hnet.smooth i) (hnet.mem i)
  have hper := acousticPhysicalTensorBackground_periodic mode ε J Ω h.height_periodic h.reference_periodic
  obtain ⟨B', hB⟩ := exists_finiteAcousticBackground_of_periodic F hF.continuous
    (fun t s y u ↦ congrArg (acousticCapBackground (pole i) (ρ i y))
      (acousticPhysicalPeriodic_firstAngle hper t s (ρ i y : Space) u))
    (fun t u y s ↦ congrArg (acousticCapBackground (pole i) (ρ i y))
      (acousticPhysicalPeriodic_secondAngle hper t u (ρ i y : Space) s))
  obtain ⟨bg, A₀, Rr, S₀, f₀, hE⟩ := h.bounds i B' hB
  let x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
  have hx : B' t x = B := by
    rw [hB t θ y]
    simp only [F, B, outerExactCapBackground, hnet.eq_self i y hy]
  refine ⟨?_, fun u hu ↦ ⟨?_, fun i hi ↦ ?_⟩⟩
  · have h₁ := congrArg (fun z : (Fin 6 → Fin 6 → ℝ) × (Letter → Fin 6 → Fin 6 → ℝ) × (Fin 6 → Fin 6 → ℝ) × Vec ↦
      z.2.2.2) (hE.read t ht x)
    rw [hx] at h₁
    change f₀ [] t x = _ at h₁
    rw [← h₁]
    exact hE.residual t ht x [] (Nat.zero_le _)
  · rw [← hx]
    exact hE.domain t ht x u hu
  · rw [← hx]
    exact hE.derivative_le t ht x u hu i hi

/-- The forcing at a small state is the residual up to a multiple of the state. -/
private theorem forcing_le {B : FiniteAcousticBackground} {Λ r r₀ : ℝ} (hε : 0 < ε) (hΛ : 0 ≤ Λ) (hr₀ : 0 ≤ r) (hr : r ≤ r₀)
    (hco : ∀ u : Vec, ‖u‖ ≤ r₀ → (B, u) ∈ finiteAcousticPointDomain mode ε α L 0 ∧
      ‖iteratedFDeriv ℝ 1 (outerExactCoefficients mode ε α L 0 0 Ω) (B, u)‖ ≤ Λ) {u : Vec} (hu : ‖u‖ ≤ r) :
    ‖(outerExactCoefficients mode ε α L 0 0 Ω (B, u)).2.2.2‖ ≤
      ‖(outerExactCoefficients mode ε α L 0 0 Ω (B, 0)).2.2.2‖ + Λ * r := by
  let Φ : Vec → (Fin 6 → Fin 6 → ℝ) × (Letter → Fin 6 → Fin 6 → ℝ) × (Fin 6 → Fin 6 → ℝ) × Vec :=
    fun u ↦ outerExactCoefficients mode ε α L 0 0 Ω (B, u)
  have hsub (v : Vec) (hv : v ∈ closedBall (0 : Vec) r) : ‖v‖ ≤ r₀ := (mem_closedBall_zero_iff.mp hv).trans hr
  have hder : ∀ v ∈ closedBall (0 : Vec) r, HasFDerivWithinAt Φ
      ((fderiv ℝ (outerExactCoefficients mode ε α L 0 0 Ω) (B, v)).comp (ContinuousLinearMap.inr ℝ _ Vec))
        (closedBall 0 r) v := fun v hv ↦ by
    have h₁ := (contDiffOn_outerExactCoefficients (δ := 0) (Ω := Ω) hε.ne' (B, v) (hco v (hsub v hv)).1).contDiffAt
      ((isOpen_finiteAcousticPointDomain mode hε.ne' α L 0).mem_nhds (hco v (hsub v hv)).1)
    exact ((h₁.differentiableAt (by simp)).hasFDerivAt.comp v
      ((hasFDerivAt_const B v).prodMk (hasFDerivAt_id v))).hasFDerivWithinAt
  have hle : ∀ v ∈ closedBall (0 : Vec) r, ‖(fderiv ℝ (outerExactCoefficients mode ε α L 0 0 Ω) (B, v)).comp
      (ContinuousLinearMap.inr ℝ FiniteAcousticBackground Vec)‖ ≤ Λ := fun v hv ↦ by
    have h₁ := (hco v (hsub v hv)).2
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at h₁
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul h₁ (ContinuousLinearMap.norm_inr_le_one ℝ _ _)
      (norm_nonneg _) hΛ).trans_eq (mul_one _))
  have h₂ := (convex_closedBall (0 : Vec) r).norm_image_sub_le_of_norm_hasFDerivWithin_le hder hle
    (mem_closedBall_self hr₀) (mem_closedBall_zero_iff.mpr hu)
  rw [sub_zero] at h₂
  have h₃ : ‖(Φ u).2.2.2 - (Φ 0).2.2.2‖ ≤ ‖Φ u - Φ 0‖ :=
    (norm_snd_le (Φ u - Φ 0).2.2).trans ((norm_snd_le (Φ u - Φ 0).2).trans (norm_snd_le (Φ u - Φ 0)))
  have h₄ : ‖(Φ u).2.2.2‖ ≤ ‖(Φ 0).2.2.2‖ + ‖(Φ u).2.2.2 - (Φ 0).2.2.2‖ := norm_le_norm_add_norm_sub' _ _
  have h₅ : Λ * ‖u‖ ≤ Λ * r := mul_le_mul_of_nonneg_left hu hΛ
  change ‖(Φ u).2.2.2‖ ≤ ‖(Φ 0).2.2.2‖ + _
  linarith only [h₂, h₃, h₄, h₅]

/-- **The time derivative of the solution.** Let the state and its first tangential words be at most `r ≤ ε ^ p` at a point of the slab of the
solution and in the interior of that of the comparison.
Then the derivative `V` of the state in the evolution parameter satisfies
`c |V| ≤ 6 (σ + 37 ε ^ (-p) r)` there, where `c` is the lower bound of the time matrix in the tube of the comparison and `σ` its residual. -/
theorem OuterExactSolution.outerFinal_velocity_le
    (hS : OuterExactSolution mode ε α L 0 J Ω height ref a' b' μ k G V)
    (h : OuterExactComparison mode M C m₀ lam tau w p σ ε α L J Ω height ref a b c s₀ Ctr pole ρ)
    (hnet : OuterExactNet pole ρ) (hε : 0 < ε) (hc : 0 < c) {r : ℝ} (hr₀ : 0 ≤ r) (hr : r ≤ ε ^ p) {t : ℝ} (ht : t ∈ Ioo a b)
    (ht' : t ∈ Icc a' b') (θ : Angles) (y : UnitSphere) (hG : ∀ v : List Letter, v.length ≤ 1 →
      ‖G v t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)‖ ≤ r) :
    c * ‖V t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)‖ ≤ 6 * (σ + 37 * ((ε ^ p)⁻¹ * r)) := by
  let x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
  obtain ⟨i, hi⟩ := hnet.net y
  have hy : (y : Space) ∈ acousticSphericalCap (pole i) (1 / 4) :=
    mem_cap_quarter_of_dist ((mem_ball.mp hi).trans (by norm_num))
  let B := acousticCapBackground (pole i) y (acousticPhysicalTensorBackground mode ε J Ω height ref (t, θ, y))
  let u : Vec := G [] t x
  have hu : ‖u‖ ≤ ε ^ p := (hG [] (Nat.zero_le _)).trans hr
  obtain ⟨hres, hco⟩ := coefficients_le h hnet hε i ht θ y hy
  have htI := Ioo_subset_Icc_self ht
  -- The equation in the frame of the cap.
  obtain ⟨p', hp', hd, -, heq⟩ := hS.equation t ht' θ y
  obtain ⟨-, hcap⟩ := seedPhysical_cap_domain_and_coefficients mode ε α L 0 J Ω height ref
    h.reference_smooth t θ y (pole i) p' hy hp' (G [] t x) hd
  let D := finiteAcousticPointCoefficients mode ε α L 0 0 (B, u)
  let N := outerExactCoefficients mode ε α L 0 0 Ω (B, u)
  have heq' : Matrix.of D.1 *ᵥ V t x + (∑ j, Matrix.of (D.2.1 j) *ᵥ finiteAcousticClockDirections Ω (fun l ↦ G [l] t x) j) =
      Matrix.of D.2.2.1 *ᵥ G [] t x + D.2.2.2 := by
    rw [← hcap] at heq
    exact heq
  rw [flux_sum] at heq'
  have hΛ : 0 ≤ (ε ^ p)⁻¹ := (inv_pos.mpr (pow_pos hε p)).le
  have hN : ‖N‖ ≤ (ε ^ p)⁻¹ := by
    have h₁ := (hco u hu).2 0 (Nat.zero_le _)
    rwa [norm_iteratedFDeriv_zero] at h₁
  have hN₂ : ‖N.2‖ ≤ (ε ^ p)⁻¹ := (norm_snd_le N).trans hN
  have hflux (l : Letter) : ‖Matrix.of (finiteAcousticGeneratorFlux Ω D.2.1 l) *ᵥ G [l] t x‖ ≤ 6 * ((ε ^ p)⁻¹ * r) := by
    refine (mulVec_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    refine mul_le_mul ?_ (hG [l] le_rfl) (norm_nonneg _) hΛ
    exact (norm_le_pi_norm N.2.1 l).trans ((norm_fst_le N.2).trans hN₂)
  have hreact : ‖Matrix.of D.2.2.1 *ᵥ G [] t x‖ ≤ 6 * ((ε ^ p)⁻¹ * r) := by
    refine (mulVec_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    refine mul_le_mul ?_ (hG [] (Nat.zero_le _)) (norm_nonneg _) hΛ
    exact (norm_fst_le N.2.2).trans ((norm_snd_le N.2).trans hN₂)
  have hforce : ‖D.2.2.2‖ ≤ σ + (ε ^ p)⁻¹ * r := by
    have h₁ : ‖D.2.2.2‖ ≤ _ := forcing_le (Ω := Ω) hε hΛ hr₀ hr
      (fun u hu ↦ ⟨(hco u hu).1, (hco u hu).2 1 (by omega)⟩) (hG [] (Nat.zero_le _))
    linarith only [h₁, hres]
  have hrhs : ‖Matrix.of D.1 *ᵥ V t x‖ ≤ σ + 37 * ((ε ^ p)⁻¹ * r) := by
    rw [eq_sub_of_add_eq heq']
    refine (norm_sub_le _ _).trans ?_
    have h₁ : ‖∑ l, Matrix.of (finiteAcousticGeneratorFlux Ω D.2.1 l) *ᵥ G [l] t x‖ ≤ 5 * (6 * ((ε ^ p)⁻¹ * r)) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ ↦ hflux l).trans_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rfl
    have h₂ := norm_add_le (Matrix.of D.2.2.1 *ᵥ G [] t x) D.2.2.2
    linarith only [h₁, h₂, hreact, hforce]
  -- The lower bound of the time matrix.
  obtain ⟨-, hmass⟩ := h.tube i t htI θ y (acousticSphericalCap_mono (by norm_num) hy) u hu
  have h₁ := (mul_le_mul_of_nonneg_left (sq_norm_le_sum (V t x)) hc.le).trans ((hmass (V t x)).trans (dot_le _ _))
  change c * ‖V t x‖ ≤ _
  by_cases hV : ‖V t x‖ = 0
  · rw [hV, mul_zero]
    exact mul_nonneg (by norm_num) ((norm_nonneg _).trans hrhs)
  · have hV₀ : 0 < ‖V t x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hV)
    have h₂ : c * ‖V t x‖ * ‖V t x‖ ≤ 6 * ‖Matrix.of D.1 *ᵥ V t x‖ * ‖V t x‖ := by
      calc _ = c * ‖V t x‖ ^ 2 := by ring
        _ ≤ 6 * (‖V t x‖ * ‖Matrix.of D.1 *ᵥ V t x‖) := h₁
        _ = _ := by ring
    exact (le_of_mul_le_mul_right h₂ hV₀).trans (mul_le_mul_of_nonneg_left hrhs (by norm_num))

end NLW
