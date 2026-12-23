module

public import NLW.Acoustic.ShiftedProjectedMassInversion
import all NLW.Acoustic.TorusSphereProjectionSobolev
import all NLW.Acoustic.ShiftedTorusContinuation
import all NLW.Acoustic.ShiftedOuterSystemRealization

/-!
# The two-frequency clock in finite acoustic evolution

The physical coefficient tuple has one clock flux and three rotation fluxes.
The clock acts by a fixed linear combination of the two angle generators.
The five generators themselves retain their independent torus and sphere
flows, including in ordered words.
-/

public section

namespace NLW

noncomputable section

open Filter Matrix
open scoped BigOperators InnerProductSpace Matrix Topology

local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "D" => shiftedAcousticTrialTangentialDeriv

section Adapter

variable {A : Type*} [AddCommMonoid A] [Module ℝ A]

/-- Read the physical clock and the three rotations from the five independent
generators. -/
def finiteAcousticClockDirections (Ω : ℝ × ℝ) (d : Letter → A) : Fin 4 → A :=
  Fin.cases (Ω.1 • d (.inl 0) + Ω.2 • d (.inl 1)) (fun j => d (.inr j))

@[simp] theorem finiteAcousticClockDirections_zero (Ω : ℝ × ℝ) (d : Letter → A) :
    finiteAcousticClockDirections Ω d 0 = Ω.1 • d (.inl 0) + Ω.2 • d (.inl 1) := by
  rfl

@[simp] theorem finiteAcousticClockDirections_succ (Ω : ℝ × ℝ) (d : Letter → A) (j : Fin 3) :
    finiteAcousticClockDirections Ω d j.succ = d (.inr j) := by
  rfl

/-- The first-angle clock recovers the earlier direction selection. -/
theorem finiteAcousticClockDirections_firstAngle (d : Letter → A) (j : Fin 4) :
    finiteAcousticClockDirections (1, 0) d j = d (shiftedAcousticFluxDirection j) := by
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [shiftedAcousticFluxDirection]
  · rfl

/-- Expand the four coefficient slots into the five generator slots. -/
def finiteAcousticGeneratorFlux (Ω : ℝ × ℝ) (S : Fin 4 → A) : Letter → A :=
  Sum.elim (Fin.cases (Ω.1 • S 0) (fun _ => Ω.2 • S 0)) (fun j => S j.succ)

@[simp] theorem finiteAcousticGeneratorFlux_inl_zero (Ω : ℝ × ℝ) (S : Fin 4 → A) :
    finiteAcousticGeneratorFlux Ω S (.inl 0) = Ω.1 • S 0 := by
  rfl

@[simp] theorem finiteAcousticGeneratorFlux_inl_one (Ω : ℝ × ℝ) (S : Fin 4 → A) :
    finiteAcousticGeneratorFlux Ω S (.inl 1) = Ω.2 • S 0 := by
  rfl

@[simp] theorem finiteAcousticGeneratorFlux_inr (Ω : ℝ × ℝ) (S : Fin 4 → A) (j : Fin 3) :
    finiteAcousticGeneratorFlux Ω S (.inr j) = S j.succ := by
  rfl

variable {B : Type*} [AddCommMonoid B] [Module ℝ B]

/-- Linear pushforward commutes with expansion to the independent fluxes. -/
theorem map_finiteAcousticGeneratorFlux (F : A →ₗ[ℝ] B) (Ω : ℝ × ℝ) (S : Fin 4 → A) (i : Letter) :
    F (finiteAcousticGeneratorFlux Ω S i) = finiteAcousticGeneratorFlux Ω (fun j => F (S j)) i := by
  rcases i with i | i
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp [finiteAcousticGeneratorFlux]
  · simp

/-- Linear pushforward commutes with the physical derivative adapter. -/
theorem map_finiteAcousticClockDirections (F : A →ₗ[ℝ] B) (Ω : ℝ × ℝ) (d : Letter → A) (j : Fin 4) :
    F (finiteAcousticClockDirections Ω d j) = finiteAcousticClockDirections Ω (fun i => F (d i)) j := by
  refine Fin.cases ?_ (fun i => ?_) j <;> simp

end Adapter

section Flux

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The four physical flux terms equal the five-generator sum used for word
commutation and energy. -/
theorem sum_finiteAcousticClockDirections_apply
    (Ω : ℝ × ℝ) (S : Fin 4 → E →L[ℝ] F) (d : Letter → E) :
    (∑ j, S j (finiteAcousticClockDirections Ω d j)) =
      ∑ i, finiteAcousticGeneratorFlux Ω S i (d i) := by
  rw [Fin.sum_univ_succ, Fintype.sum_sum_type, Fin.sum_univ_two]
  simp only [finiteAcousticClockDirections_zero, finiteAcousticClockDirections_succ,
    finiteAcousticGeneratorFlux_inl_zero, finiteAcousticGeneratorFlux_inl_one, finiteAcousticGeneratorFlux_inr,
    map_add, map_smul, FunLike.coe_smul, Pi.smul_apply]

/-- Expanding to the five fluxes also gives the same divergence term. -/
theorem sum_finiteAcousticClockDirections_divergence
    (Ω : ℝ × ℝ) (S : Fin 4 → E) (d : Letter → E →L[ℝ] F) :
    (∑ j, finiteAcousticClockDirections Ω (fun i => d i (S j)) j) =
      ∑ i, d i (finiteAcousticGeneratorFlux Ω S i) := by
  rw [Fin.sum_univ_succ, Fintype.sum_sum_type, Fin.sum_univ_two]
  simp only [finiteAcousticClockDirections_zero, finiteAcousticClockDirections_succ,
    finiteAcousticGeneratorFlux_inl_zero, finiteAcousticGeneratorFlux_inl_one, finiteAcousticGeneratorFlux_inr,
    map_smul]

/-- The same expansion holds for the pointwise matrix flux in the limiting system. -/
theorem sum_finiteAcousticClockDirections_mulVec
    {ι κ : Type*} [Fintype κ] (Ω : ℝ × ℝ)
    (S : Fin 4 → Matrix ι κ ℝ) (d : Letter → κ → ℝ) :
    (∑ j, S j *ᵥ finiteAcousticClockDirections Ω d j) =
      ∑ i, finiteAcousticGeneratorFlux Ω S i *ᵥ d i := by
  rw [Fin.sum_univ_succ, Fintype.sum_sum_type, Fin.sum_univ_two]
  simp only [finiteAcousticClockDirections_zero, finiteAcousticClockDirections_succ,
    finiteAcousticGeneratorFlux_inl_zero, finiteAcousticGeneratorFlux_inl_one, finiteAcousticGeneratorFlux_inr,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.smul_mulVec]

end Flux

/-- A common bound for each of the physical directions in terms of the
generator bounds. The constant covers the clock and each rotation. -/
def finiteAcousticClockNormBound (Ω : ℝ × ℝ) : ℝ :=
  1 + |Ω.1| + |Ω.2|

theorem finiteAcousticClockNormBound_pos (Ω : ℝ × ℝ) :
    0 < finiteAcousticClockNormBound Ω := by
  unfold finiteAcousticClockNormBound
  positivity

theorem norm_finiteAcousticClockDirections_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : ℝ × ℝ) (d : Letter → E) (j : Fin 4) {R : ℝ} (hR : ∀ i, ‖d i‖ ≤ R) :
    ‖finiteAcousticClockDirections Ω d j‖ ≤ finiteAcousticClockNormBound Ω * R := by
  have hR₀ : 0 ≤ R := (norm_nonneg _).trans (hR (.inl 0))
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [finiteAcousticClockDirections_zero]
    calc
      _ ≤ ‖Ω.1 • d (.inl 0)‖ + ‖Ω.2 • d (.inl 1)‖ := norm_add_le _ _
      _ ≤ |Ω.1| * R + |Ω.2| * R := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact add_le_add (mul_le_mul_of_nonneg_left (hR _) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (hR _) (abs_nonneg _))
      _ ≤ finiteAcousticClockNormBound Ω * R := by
        rw [finiteAcousticClockNormBound, add_mul, add_mul, one_mul]
        linarith
  · rw [finiteAcousticClockDirections_succ]
    refine (hR _).trans ?_
    have hK : 1 ≤ finiteAcousticClockNormBound Ω := by
      unfold finiteAcousticClockNormBound
      linarith [abs_nonneg Ω.1, abs_nonneg Ω.2]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hK hR₀

/-- The physical derivative on a fixed Galerkin trial space. -/
abbrev finiteAcousticTrialFluxDeriv (Ω : ℝ × ℝ) (N : ℕ) (J : ℝ) :
    Fin 4 → shiftedAcousticTrial N →L[ℝ] shiftedAcousticTrial N :=
  finiteAcousticClockDirections Ω (D N J)

theorem finiteAcousticTrialFluxDeriv_apply (Ω : ℝ × ℝ) (N : ℕ) (J : ℝ)
    (j : Fin 4) (u : shiftedAcousticTrial N) :
    finiteAcousticTrialFluxDeriv Ω N J j u =
      finiteAcousticClockDirections Ω (fun i => D N J i u) j := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [finiteAcousticTrialFluxDeriv]
  · rfl

/-- Skewness in the trial inner product persists for the physical clock. -/
theorem inner_finiteAcousticTrialFluxDeriv_eq_neg (Ω : ℝ × ℝ) (N : ℕ) (J : ℝ)
    (j : Fin 4) (u v : shiftedAcousticTrial N) :
    inner ℝ (finiteAcousticTrialFluxDeriv Ω N J j u) v =
      -inner ℝ u (finiteAcousticTrialFluxDeriv Ω N J j v) := by
  simp only [finiteAcousticTrialFluxDeriv_apply]
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [finiteAcousticClockDirections_zero, inner_add_left, real_inner_smul_left,
      inner_add_right, real_inner_smul_right, inner_shiftedAcousticTrialTangentialDeriv_eq_neg]
    ring
  · simp only [finiteAcousticClockDirections_succ, inner_shiftedAcousticTrialTangentialDeriv_eq_neg]

/-- One spare generator word controls every physical derivative, uniformly in
the trial degree. -/
theorem norm_finiteAcousticTrialFluxDeriv_le_word_norm (Ω : ℝ × ℝ) {N m : ℕ} {J : ℝ}
    (hm : 1 ≤ m) (j : Fin 4) (u : shiftedAcousticTrial N) :
    ‖finiteAcousticTrialFluxDeriv Ω N J j u‖ ≤
      finiteAcousticClockNormBound Ω * shiftedProjectedWordNorm J m u := by
  rw [finiteAcousticTrialFluxDeriv_apply]
  refine norm_finiteAcousticClockDirections_le Ω _ j (fun i => ?_)
  simpa [graphTangentialWord] using
    (norm_shifted_projected_word_le_word_norm (J := J) (w := [i]) hm u)

/-- Uniform convergence of the five generator words gives uniform convergence
of each physical derivative. -/
theorem tendstoUniformlyOn_finiteAcousticClockDirections
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι X : Type*} {l : Filter ι} {K : Set X}
    {f : ι → X → Letter → E} {g : X → Letter → E}
    (h : ∀ i, TendstoUniformlyOn (fun n x => f n x i) (fun x => g x i) l K)
    (Ω : ℝ × ℝ) (j : Fin 4) :
    TendstoUniformlyOn (fun n x => finiteAcousticClockDirections Ω (f n x) j)
      (fun x => finiteAcousticClockDirections Ω (g x) j) l K := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  let δ := ε / (2 * finiteAcousticClockNormBound Ω)
  have hδ : 0 < δ := div_pos hε (by positivity [finiteAcousticClockNormBound_pos Ω])
  have H := (eventually_all.mpr fun i => Metric.tendstoUniformlyOn_iff.mp (h i) δ hδ)
  filter_upwards [H] with n hn x hx
  have hdiff : finiteAcousticClockDirections Ω (fun i => g x i - f n x i) j =
      finiteAcousticClockDirections Ω (g x) j - finiteAcousticClockDirections Ω (f n x) j := by
    refine Fin.cases ?_ (fun _ => ?_) j
    · simp only [finiteAcousticClockDirections_zero, smul_sub]
      abel
    · rfl
  rw [dist_eq_norm, ← hdiff]
  refine (norm_finiteAcousticClockDirections_le Ω _ j (R := δ) (fun i => ?_)).trans_lt ?_
  · exact (by simpa [dist_eq_norm] using hn i x hx : ‖g x i - f n x i‖ < δ).le
  · dsimp [δ]
    have hK := (finiteAcousticClockNormBound_pos Ω).ne'
    calc
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε

/-- The physical derivative viewed in the common Hilbert space is the
clock combination of the lifted independent generators. -/
theorem finiteAcousticTrialFluxDeriv_coe_apply (Ω : ℝ × ℝ) (N : ℕ) (J : ℝ)
    (j : Fin 4) (u : shiftedAcousticTrial N) :
    (finiteAcousticTrialFluxDeriv Ω N J j u : L2Array (Fin 6) outerTransverseMeasure) =
      finiteAcousticClockDirections Ω
        (fun i => (D N J i u : L2Array (Fin 6) outerTransverseMeasure)) j := by
  rw [finiteAcousticTrialFluxDeriv_apply]
  exact map_finiteAcousticClockDirections (shiftedAcousticTrial N).subtype Ω _ j

/-- Compatibility with the physical flux operator already defined from
the completed shifted system. -/
theorem acousticOuterTrialFluxDeriv_eq_finiteAcousticTrialFluxDeriv
    (Ω : ℝ × ℝ) (N : ℕ) (J : ℝ) (j : Fin 4) :
    acousticOuterTrialFluxDeriv N J Ω j =
      (shiftedAcousticTrial N).subtypeL.comp (finiteAcousticTrialFluxDeriv Ω N J j) := by
  refine Fin.cases ?_ (fun i => ?_) j <;> rfl

/-- The same bound controls the flux matrices after expansion into the five
independent directions. -/
theorem norm_finiteAcousticGeneratorFlux_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : ℝ × ℝ) (S : Fin 4 → E) (i : Letter) {R : ℝ} (hR : ∀ j, ‖S j‖ ≤ R) :
    ‖finiteAcousticGeneratorFlux Ω S i‖ ≤ finiteAcousticClockNormBound Ω * R := by
  have hR₀ : 0 ≤ R := (norm_nonneg _).trans (hR 0)
  rcases i with i | i
  · refine Fin.cases ?_ (fun k => ?_) i
    · rw [finiteAcousticGeneratorFlux_inl_zero, norm_smul, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left (hR 0) (abs_nonneg _)).trans ?_
      apply mul_le_mul_of_nonneg_right _ hR₀
      unfold finiteAcousticClockNormBound
      linarith [abs_nonneg Ω.2]
    · change ‖Ω.2 • S 0‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left (hR 0) (abs_nonneg _)).trans ?_
      apply mul_le_mul_of_nonneg_right _ hR₀
      unfold finiteAcousticClockNormBound
      linarith [abs_nonneg Ω.1]
  · rw [finiteAcousticGeneratorFlux_inr]
    refine (hR _).trans ?_
    have hK : 1 ≤ finiteAcousticClockNormBound Ω := by
      unfold finiteAcousticClockNormBound
      linarith [abs_nonneg Ω.1, abs_nonneg Ω.2]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hK hR₀

/-- Continuity of the independent generator values gives continuity of the
clock and rotation derivatives. -/
theorem continuousOn_finiteAcousticClockDirections {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] {K : Set X} {d : X → Letter → E}
    (hd : ∀ i, ContinuousOn (fun x => d x i) K) (Ω : ℝ × ℝ) (j : Fin 4) :
    ContinuousOn (fun x => finiteAcousticClockDirections Ω (d x) j) K := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [finiteAcousticClockDirections_zero]
    exact (continuousOn_const.smul (hd (.inl 0))).add (continuousOn_const.smul (hd (.inl 1)))
  · exact hd (.inr i)

end

end NLW
