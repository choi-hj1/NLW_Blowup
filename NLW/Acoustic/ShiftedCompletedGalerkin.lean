module

public import NLW.Acoustic.ShiftedPhysicalCompletion
public import NLW.Acoustic.ShiftedProjectedMassInversion
import all NLW.Acoustic.ShiftedTorusContinuation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Galerkin evolution of the completed shifted system -/

public section

namespace NLW

open Set Filter MeasureTheory
open scoped InnerProductSpace Topology BigOperators Matrix

local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "D" => shiftedAcousticTrialTangentialDeriv

/-- A projected strong word is the projection of the corresponding ambient word.
Its norm is bounded by the ambient norm with constant one. -/
theorem norm_shifted_projected_word_le_of_has_word
    {J : ℝ} {x y : H} {w : List Letter}
    (hxy : HasShiftedAcousticTangentialWord J w x y) (N : ℕ) :
    ‖graphTangentialWord (D N J) w ((shiftedAcousticTrial N).orthogonalProjectionOnto x)‖
      ≤ ‖y‖ := by
  have he := (hasShiftedAcousticTangentialWord_trial N J w
    ((shiftedAcousticTrial N).orthogonalProjectionOnto x)).unique (hxy.starProjection N)
  change ‖(graphTangentialWord (D N J) w
    ((shiftedAcousticTrial N).orthogonalProjectionOnto x) : H)‖ ≤ ‖y‖
  rw [he]
  exact (shiftedAcousticTrial N).norm_starProjection_apply_le y

/-- Every closed-interval Galerkin trajectory for a continuous coercive mass
has a continuous normal velocity. -/
theorem continuousOn_shifted_galerkin_velocity
    (P : FiniteGraphOverlapCoefficients (OuterTorus × UnitSphere))
    {a b c J : ℝ} {N : ℕ}
    (Q : ℝ → H →L[ℝ] H) (f : ℝ → H)
    (u v : ℝ → shiftedAcousticTrial N)
    (hc : 0 < c)
    (hA : ContinuousOn (P.mass (ν := outerTransverseMeasure)) (Icc a b))
    (hS : ∀ j, ContinuousOn (P.flux (ν := outerTransverseMeasure) j) (Icc a b))
    (hQ : ContinuousOn Q (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hcoer : ∀ t ∈ Icc a b, ∀ z : H, c * ‖z‖ ^ 2 ≤ inner ℝ z (P.mass t z))
    (hu : ContinuousOn u (Icc a b))
    (he : ∀ t ∈ Icc a b, (shiftedAcousticTrial N).orthogonalProjectionOnto
      (P.mass t (v t) + ∑ j, P.flux j t (D N J (shiftedAcousticFluxDirection j) (u t))) =
        (shiftedAcousticTrial N).orthogonalProjectionOnto (Q t (u t) + f t)) :
    ContinuousOn v (Icc a b) := by
  let V := shiftedAcousticTrial N
  let M (t : ℝ) := graphGalerkinCompression V (P.mass t)
  let F (t : ℝ) : H := Q t (u t) + f t -
    ∑ j, P.flux j t (D N J (shiftedAcousticFluxDirection j) (u t))
  have hM : ContinuousOn M (Icc a b) :=
    (graphGalerkinCompressionCLM V).continuous.comp_continuousOn hA |>.congr
      (fun t _ => (graphGalerkinCompressionCLM_apply V _).symm)
  have hF : ContinuousOn F (Icc a b) := by
    apply ((hQ.clm_apply (V.subtypeL.continuous.comp_continuousOn hu)).add hf).sub
    exact continuousOn_finsetSum _ fun j _ =>
      (hS j).clm_apply ((V.subtypeL.comp (D N J (shiftedAcousticFluxDirection j))).continuous.comp_continuousOn hu)
  have hunit (t : ℝ) (ht : t ∈ Icc a b) : IsUnit (M t) := by
    obtain ⟨e, he, _⟩ := graphGalerkinCompression_exists_inverse V (P.mass t) hc
      (fun z => hcoer t ht z)
    rw [show M t = (e : V →L[ℝ] V) from he.symm]
    exact ContinuousLinearMap.isUnit_iff_bijective.mpr e.bijective
  have hInv : ContinuousOn (fun t => Ring.inverse (M t)) (Icc a b) := by
    intro t ht
    obtain ⟨e, he⟩ := hunit t ht
    have h : ContinuousAt (Ring.inverse : (V →L[ℝ] V) → (V →L[ℝ] V)) (M t) := by
      rw [← he]
      exact NormedRing.inverse_continuousAt (R := V →L[ℝ] V) e
    exact h.comp_continuousWithinAt (hM t ht)
  refine (hInv.clm_apply (V.orthogonalProjectionOnto.continuous.comp_continuousOn hF)).congr
    (fun t ht => ?_)
  have he' : M t (v t) = V.orthogonalProjectionOnto (F t) := by
    change V.orthogonalProjectionOnto (P.mass t (v t)) = _
    dsimp only [F]
    rw [map_sub, eq_sub_iff_add_eq, ← map_add]
    exact he t ht
  change v t = Ring.inverse (M t) (V.orthogonalProjectionOnto (F t))
  rw [← he']
  change v t = (Ring.inverse (M t) * M t) (v t)
  rw [Ring.inverse_mul_cancel _ (hunit t ht)]
  rfl



/-- If the residual is invisible on each trial space and converges strongly,
then its limit vanishes. The test projections converge on the entire section
space. -/
theorem shifted_limit_eq_zero_of_projected_residual
    (r : ℕ → H) (x : H) (hr : Tendsto r atTop (𝓝 x))
    (hπ : ∀ n, (shiftedAcousticTrial n).orthogonalProjectionOnto (r n) = 0) :
    x = 0 := by
  let π (n : ℕ) := (shiftedAcousticTrial n).starProjection
  have hzero (n : ℕ) : π n (r n) = 0 := by
    change ((shiftedAcousticTrial n).orthogonalProjectionOnto (r n) : H) = 0
    rw [hπ n]
    rfl
  have hb (n : ℕ) : ‖π n x‖ ≤ ‖x - r n‖ := calc
    ‖π n x‖ = ‖π n (x - r n)‖ := by rw [map_sub, hzero, sub_zero]
    _ ≤ ‖x - r n‖ := (shiftedAcousticTrial n).norm_starProjection_apply_le _
  have hx : Tendsto (fun n => ‖x - r n‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, norm_zero] using ((tendsto_const_nhds (x := x)).sub hr).norm
  exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto
    (tendsto_shiftedAcousticTrial_starProjection x).norm hx (Eventually.of_forall hb))


private theorem graph_coefficientWord_append_apply
    {B ι : Type*} [AddCommGroup B] [Module ℝ B] (δ : ι → B →ₗ[ℝ] B)
    (w q : List ι) (b : B) :
    graphCoefficientWord δ (w ++ q) b = graphCoefficientWord δ w (graphCoefficientWord δ q b) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change δ i (graphCoefficientWord δ (w ++ q) b) =
      δ i (graphCoefficientWord δ w (graphCoefficientWord δ q b))
    rw [ih]

/-- The bracket contributions in a commuted flux are controlled by the
ordinary coefficient words and the finite-dimensional structure constants. -/
theorem norm_shifted_flux_coefficient_word_le
    {B E ι : Type*} [AddCommGroup B] [Module ℝ B] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : B →ₗ[ℝ] E) (δ : ι → B →ₗ[ℝ] B) (β : ι → ι → ι → ℝ) {Kβ : ℝ}
    (hD : 0 ≤ Kβ) (hβ : ∀ i k, ∑ j, |β i j k| ≤ Kβ) (w : List ι) :
    ∀ (S : ι → B) (C : ℝ), 0 ≤ C →
      (∀ p : List ι, p.length ≤ w.length → ∀ j, ‖M (graphCoefficientWord δ p (S j))‖ ≤ C) →
      ∀ k, ‖M (graphCoefficientWord (graphFluxDerivation δ β) w S k)‖ ≤
        (1 + Kβ) ^ w.length * C := by
  induction w using List.reverseRecOn with
  | nil =>
    intro S C hC h k
    simpa only [List.length_nil, pow_zero, one_mul, graphCoefficientWord, LinearMap.id_apply] using h [] le_rfl k
  | append_singleton w i ih =>
    intro S C hC h k
    rw [graph_coefficientWord_append_apply]
    change ‖M (graphCoefficientWord (graphFluxDerivation δ β) w
      (graphFluxDerivation δ β i S) k)‖ ≤ _
    have hprod (p : List ι) (hp : p.length ≤ w.length) (j : ι) :
        ‖M (graphCoefficientWord δ p (graphFluxDerivation δ β i S j))‖ ≤ (1 + Kβ) * C := by
      have he : graphFluxDerivation δ β i S j = δ i (S j) + ∑ l, β i l j • S l := by
        simp only [graphFluxDerivation, LinearMap.pi_apply, LinearMap.add_apply,
          LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.sum_apply, LinearMap.smul_apply]
      rw [he, map_add, map_add, map_sum, map_sum]
      simp only [map_smul]
      have hd : ‖M (graphCoefficientWord δ p (δ i (S j)))‖ ≤ C := by
        simpa only [graph_coefficientWord_append_apply, graphCoefficientWord, LinearMap.comp_apply,
          LinearMap.id_apply] using h (p ++ [i]) (by simp only [List.length_append, List.length_singleton]; omega) j
      have hsum : ‖∑ l, β i l j • M (graphCoefficientWord δ p (S l))‖ ≤ Kβ * C := calc
        _ ≤ ∑ l, ‖β i l j • M (graphCoefficientWord δ p (S l))‖ := norm_sum_le _ _
        _ ≤ ∑ l, |β i l j| * C := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (h p (by simp only [List.length_append, List.length_singleton]; omega) l)
            (abs_nonneg _)
        _ ≤ _ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (hβ i j) hC
      exact ((norm_add_le _ _).trans (add_le_add hd hsum)).trans_eq (by ring)
    have hb := ih _ _ (by positivity) hprod k
    simpa only [List.length_append, List.length_singleton, pow_succ, mul_assoc] using hb

section UniformEnergy

variable {B : Type*} [AddCommGroup B] [Module ℝ B]

/-- The same energy constants control every section of a closed interval. In
particular, the bound only uses the initial word norms and a uniform bound
on the forcing words. -/
theorem exists_uniform_shifted_projected_word_bound
    (M : B →ₗ[ℝ] H →L[ℝ] H) (δ : Letter → B →ₗ[ℝ] B)
    (β : Letter → Letter → Letter → ℝ)
    (A Q : ℝ → B) (S : ℝ → Letter → B) (A' : ℝ → H →L[ℝ] H)
    (f : ℝ → H) (m : ℕ) {a b c B₀ T F J : ℝ}
    (hab : a ≤ b) (hc : 0 < c) (hB : 0 ≤ B₀) (hT : 0 ≤ T)
    (hA : ∀ t ∈ Icc a b, HasDerivAt (fun s => M (A s)) (A' t) t)
    (hAt : ∀ t ∈ Icc a b, ‖A' t‖ ≤ T)
    (hf : ContinuousOn f (Icc a b))
    (hsym : ∀ t ∈ Icc a b, (M (A t) : H →ₗ[ℝ] H).IsSymmetric ∧
      ∀ j, (M (S t j) : H →ₗ[ℝ] H).IsSymmetric)
    (hcoer : ∀ t ∈ Icc a b, ∀ z : H, c * ‖z‖ ^ 2 ≤ inner ℝ z (M (A t) z))
    (hcoeff : ∀ t ∈ Icc a b, ∀ w : List Letter, w.length ≤ m →
      ‖M (graphCoefficientWord δ w (A t))‖ ≤ B₀ ∧
      ‖M (graphCoefficientWord δ w (Q t))‖ ≤ B₀ ∧
        ∀ j, ‖M (graphCoefficientWord (graphFluxDerivation δ β) w (S t) j)‖ ≤ B₀)
    (hdiv : ∀ t ∈ Icc a b, ∀ j, ‖M (δ j (S t j))‖ ≤ B₀) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ (N : ℕ) (u v : ℝ → shiftedAcousticTrial N),
      (∀ i d (x : shiftedAcousticTrial N), D N J i
        (graphGalerkinCompression (shiftedAcousticTrial N) (M d) x) =
        graphGalerkinCompression (shiftedAcousticTrial N) (M (δ i d)) x +
          graphGalerkinCompression (shiftedAcousticTrial N) (M d) (D N J i x)) →
      (∀ i j (x : shiftedAcousticTrial N),
        D N J i (D N J j x) = D N J j (D N J i x) + ∑ l, β i j l • D N J l x) →
      (∀ t ∈ Icc a b, HasDerivAt u (v t) t) →
      (∀ t ∈ Icc a b,
        graphGalerkinCompression (shiftedAcousticTrial N) (M (A t)) (v t) +
          (∑ j, graphGalerkinCompression (shiftedAcousticTrial N) (M (S t j)) (D N J j (u t))) =
        graphGalerkinCompression (shiftedAcousticTrial N) (M (Q t)) (u t) +
          (shiftedAcousticTrial N).orthogonalProjectionOnto (f t)) →
      (∀ w : List Letter, w.length ≤ m → ‖graphTangentialWord (D N J) w (u a)‖ ≤ F) →
      (∀ t ∈ Icc a b, ∀ w : List Letter, w.length ≤ m →
        ‖graphTangentialWord (D N J) w ((shiftedAcousticTrial N).orthogonalProjectionOnto (f t))‖ ≤ F) →
      ∀ t ∈ Icc a b, shiftedProjectedWordNorm J m (u t) ≤ U := by
  let W := graphWordsThrough Letter m
  let I : ℝ := Fintype.card Letter
  let L := (2 : ℝ) ^ m * B₀
  let C := graphNormalWordConstant c L (I * B₀) I m
  let G := 2 * (W.card : ℝ) * (1 + L * (1 + C + I)) ^ 2
  let K := (T + I * B₀ + 1 + G) / c
  let E := (W.card : ℝ) * F ^ 2
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hK : 0 ≤ K := by dsimp only [K, I]; positivity
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  refine ⟨Real.sqrt (Real.exp (K * (b - a)) * (B₀ * E + (b - a) * (G * E)) / c),
    Real.sqrt_nonneg _, ?_⟩
  intro N u v hprod hbracket hu he hi hforcing t ht
  let V := shiftedAcousticTrial N
  let fp (s : ℝ) := V.orthogonalProjectionOnto (f s)
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hfp : ContinuousOn fp (Icc a t) :=
    V.orthogonalProjectionOnto.continuous.comp_continuousOn (hf.mono hsub)
  have he₀ : (∑ w ∈ W, inner ℝ (graphTangentialWord (D N J) w (u a) : H)
      (M (A a) (graphTangentialWord (D N J) w (u a)))) ≤ B₀ * E := by
    rw [show E = ∑ _ ∈ W, F ^ 2 by simp [E], Finset.mul_sum]
    refine Finset.sum_le_sum fun w hw => ?_
    let x := graphTangentialWord (D N J) w (u a)
    have hAa : ‖M (A a)‖ ≤ B₀ := by
      simpa only [graphCoefficientWord, LinearMap.id_apply] using
        (hcoeff a ⟨le_rfl, hab⟩ [] (Nat.zero_le m)).1
    calc
      inner ℝ (x : H) (M (A a) x) ≤ ‖x‖ * ‖M (A a) x‖ := real_inner_le_norm _ _
      _ ≤ ‖x‖ * (B₀ * ‖x‖) := mul_le_mul_of_nonneg_left
        ((M (A a)).le_of_opNorm_le hAa _) (norm_nonneg x)
      _ = B₀ * ‖x‖ ^ 2 := by ring
      _ ≤ B₀ * F ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg x) (hi w (mem_graphWordsThrough.mp hw)) 2) hB
  have hsrc (s : ℝ) (hs : s ∈ Icc a t) :
      G * (∑ w ∈ W, ‖graphTangentialWord (D N J) w (fp s)‖ ^ 2) ≤ G * E := by
    apply mul_le_mul_of_nonneg_left _ hG
    rw [show E = ∑ _ ∈ W, F ^ 2 by simp [E]]
    exact Finset.sum_le_sum fun w hw =>
      pow_le_pow_left₀ (norm_nonneg _) (hforcing s (hsub hs) w (mem_graphWordsThrough.mp hw)) 2
  have hsc : ContinuousOn (fun s => G * ∑ w ∈ W, ‖graphTangentialWord (D N J) w (fp s)‖ ^ 2)
      (Icc a t) :=
    continuousOn_const.mul (continuousOn_finsetSum _ fun w _ =>
      ((graphTangentialWord (D N J) w).continuous.comp_continuousOn hfp).norm.pow 2)
  have hInt := intervalIntegral.integral_mono_on (μ := volume) ht.1
    (hsc.intervalIntegrable_of_Icc ht.1) intervalIntegrable_const hsrc
  rw [intervalIntegral.integral_const, smul_eq_mul] at hInt
  have henergy := graph_projected_word_energy_le V (D N J) δ M β hprod hbracket
    (inner_shiftedAcousticTrialTangentialDeriv_eq_neg N J) A Q S A' u v fp m ht.1 hc hB hT
    (fun s hs => hA s (hsub hs)) (fun s hs => hAt s (hsub hs))
    (fun s hs => hu s (hsub hs)) hfp (fun s hs => hsym s (hsub hs))
    (fun s hs z => hcoer s (hsub hs) z) (fun s hs => he s (hsub hs))
    (fun s hs => hcoeff s (hsub hs)) (fun s hs => hdiv s (hsub hs))
  change c * (∑ w ∈ W, ‖graphTangentialWord (D N J) w (u t)‖ ^ 2) ≤
    Real.exp (K * (t - a)) *
      ((∑ w ∈ W, inner ℝ (graphTangentialWord (D N J) w (u a) : H)
        (M (A a) (graphTangentialWord (D N J) w (u a)))) +
        ∫ s in a..t, G * ∑ w ∈ W, ‖graphTangentialWord (D N J) w (fp s)‖ ^ 2) at henergy
  apply Real.sqrt_le_sqrt
  apply (le_div_iff₀ hc).mpr
  rw [mul_comm _ c]
  apply henergy.trans
  have hlen : t - a ≤ b - a := sub_le_sub_right ht.2 a
  have htotal : 0 ≤ B₀ * E + (b - a) * (G * E) :=
    add_nonneg (mul_nonneg hB hE) (mul_nonneg (sub_nonneg.mpr hab) (mul_nonneg hG hE))
  exact (mul_le_mul_of_nonneg_left
    (add_le_add he₀ (hInt.trans (mul_le_mul_of_nonneg_right hlen (mul_nonneg hG hE))))
    (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlen hK)) htotal)

end UniformEnergy



/-- When an overlap coefficient record realizes the completed physical
principal tuple, its matrix mass and fluxes are the completed ones at that
section. The spatial block is symmetric. -/
theorem acoustic_outer_overlap_eq_of_completed_principal
    (P : FiniteGraphOverlapCoefficients (OuterTorus × UnitSphere)) (t : ℝ)
    (x : OuterTorus × UnitSphere) (α L κ : ℝ) (p : AcousticOuterFirstJet)
    (Y : Fin 4 → ℝ) (X : Matrix (Fin 2) (Fin 3) ℝ)
    (hP : (P.A t x, P.T t x, P.M t x) =
      acousticOuterCompletedPrincipal P.mode P.ε (P.d t x) α L κ p Y X x.2) :
    (P.M t x).IsSymm ∧
      finiteGraphOverlapMass P.mode P.ε (P.d t x) (P.A t x) (P.T t x) (P.M t x) =
        acousticOuterCompletedMass P.mode P.ε (P.d t x) α L κ p Y X x.2 ∧
      ∀ j, finiteGraphOverlapFlux P.mode P.ε (P.d t x) (P.A t x) (P.T t x) (P.M t x) j =
        acousticOuterCompletedFlux P.mode P.ε (P.d t x) α L κ p Y X x.2 j := by
  let C := acousticOuterCompletedPrincipal P.mode P.ε (P.d t x) α L κ p Y X x.2
  have hA : P.A t x = C.1 := congrArg Prod.fst hP
  have hT : P.T t x = C.2.1 := congrArg (fun q => q.2.1) hP
  have hM : P.M t x = C.2.2 := congrArg (fun q => q.2.2) hP
  refine ⟨?_, ?_, fun j => ?_⟩
  · rw [hM]
    have hs := acoustic_outer_signed_principal_isSymm P.mode P.ε (P.d t x) α L κ p Y
      (P.ε⁻¹ • X)
    apply Matrix.IsSymm.ext
    intro i j
    simp only [C, acousticOuterCompletedPrincipal, acousticOuterPhysicalSignedPrincipal,
      finiteGraphComplete, Matrix.add_apply, Matrix.vecMulVec_apply, hs.apply i j,
      mul_comm (finiteGraphKernel (shiftedRotationKernel (x.2 : Space)) i)]
  · rw [hA, hT, hM]
    rfl
  · rw [hA, hT, hM]
    rfl

section Continuation

variable {B : Type*} [AddCommGroup B] [Module ℝ B]

private theorem has_shifted_word_of_jet {J : ℝ} {m : ℕ} (x : List Letter → H)
    (hx : ∀ w : List Letter, w.length < m → ∀ i,
      HasShiftedAcousticTangentialDeriv J i (x w) (x (i :: w))) :
    ∀ w : List Letter, w.length ≤ m → HasShiftedAcousticTangentialWord J w (x []) (x w) := by
  intro w
  induction w with
  | nil => intro _; rfl
  | cons i w ih =>
    intro hw
    have hlt : w.length < m := by simpa only [List.length_cons, Nat.succ_le_iff] using hw
    exact ⟨x w, ih hlt.le, hx w hlt i⟩

private theorem shifted_projected_mass_word_constant_nonneg {c L : ℝ}
    (hc : 0 < c) (hL : 0 ≤ L) (k : ℕ) :
    0 ≤ shiftedProjectedMassWordConstant c L k := by
  induction k with
  | zero => exact inv_nonneg.mpr hc.le
  | succ k ih =>
    change 0 ≤ shiftedProjectedMassWordConstant c L k +
      (1 + L * shiftedProjectedMassWordConstant c L k) / c
    positivity

/-- Closed-interval continuation for a coercive shifted overlap system.
The coefficient representation supplies genuine derivatives of transported
multipliers. All cutoff solutions are constructed from the projected trace.
The radius, the coefficient and forcing bounds, and the starting word norms
are fixed before the cutoff is chosen. -/
theorem exists_shifted_completed_galerkin
    (P : FiniteGraphOverlapCoefficients (OuterTorus × UnitSphere))
    (M : B →ₗ[ℝ] H →L[ℝ] H) (δ : Letter → B →ₗ[ℝ] B)
    (β : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (A Q : ℝ → B) (S₀ : ℝ → B) (Srot : ℝ → Fin 3 → B)
    (A' : ℝ → H →L[ℝ] H) (f : ℝ → List Letter → H) (u₀ : H) (g : List Letter → H)
    (α L : ℝ) (κ : ℝ → OuterTorus × UnitSphere → ℝ)
    (p : ℝ → OuterTorus × UnitSphere → AcousticOuterFirstJet)
    (Y : ℝ → OuterTorus × UnitSphere → Fin 4 → ℝ)
    (X : ℝ → OuterTorus × UnitSphere → Matrix (Fin 2) (Fin 3) ℝ)
    {a b c J T C F : ℝ} {m : ℕ}
    (hm : 2 ≤ m) (hab : a ≤ b) (hc : 0 < c) (hJ : J ≠ 0)
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hF : 0 ≤ F)
    (hMass : ∀ t, M (A t) = P.mass t)
    (hFlux₀ : ∀ t ∈ Icc a b, M (S₀ t) = P.flux 0 t)
    (hFluxRot : ∀ t ∈ Icc a b, ∀ j, M (Srot t j) = P.flux j.succ t)
    (hPrincipal : ∀ t ∈ Icc a b, ∀ x, (P.A t x, P.T t x, P.M t x) =
      acousticOuterCompletedPrincipal P.mode P.ε (P.d t x) α L (κ t x) (p t x) (Y t x) (X t x) x.2)
    (hCoer : ∀ t ∈ Icc a b, ∀ x (z : Fin 6 → ℝ),
      c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ
        (acousticOuterCompletedMass P.mode P.ε (P.d t x) α L (κ t x) (p t x) (Y t x) (X t x) x.2 *ᵥ z))
    (hAt : ∀ t ∈ Icc a b, HasDerivAt (P.mass (ν := outerTransverseMeasure)) (A' t) t)
    (hTimeBound : ∀ t ∈ Icc a b, ‖A' t‖ ≤ T)
    (hSc : ∀ j, ContinuousOn (P.flux (ν := outerTransverseMeasure) j) (Icc a b))
    (hQc : ContinuousOn (fun t => M (Q t)) (Icc a b))
    (hfc : ContinuousOn (fun t => f t []) (Icc a b))
    (hCoeffDeriv : ∀ i d, HasShiftedCoefficientDeriv J i (M d) (M (δ i d)))
    (hBracket : ∀ N i j (x : shiftedAcousticTrial N),
      D N J i (D N J j x) = D N J j (D N J i x) +
        ∑ l, shiftedAcousticTangentialBracket β i j l • D N J l x)
    (hCoeff : let S (t : ℝ) : Letter → B := Sum.elim (Fin.cases (S₀ t) fun _ => 0) (Srot t)
      ∀ t ∈ Icc a b, ∀ w : List Letter, w.length ≤ m →
        ‖M (graphCoefficientWord δ w (A t))‖ ≤ C ∧
        ‖M (graphCoefficientWord δ w (Q t))‖ ≤ C ∧
        ∀ j, ‖M (graphCoefficientWord δ w (S t (shiftedAcousticFluxDirection j)))‖ ≤ C)
    (hForcing : ∀ t ∈ Icc a b, ∀ w : List Letter, w.length ≤ m → ‖f t w‖ ≤ F)
    (hForcingDeriv : ∀ t ∈ Icc a b, ∀ w : List Letter, w.length < m → ∀ i,
      HasShiftedAcousticTangentialDeriv J i (f t w) (f t (i :: w)))
    (hTrace : ∀ w : List Letter, w.length ≤ m → HasShiftedAcousticTangentialWord J w u₀ (g w))
    (hTraceBound : ∀ w : List Letter, w.length ≤ m → ‖g w‖ ≤ F) :
    ∃ (u v : (N : ℕ) → ℝ → shiftedAcousticTrial N) (R : ℝ)
      (U V : ℝ → H) (W : (w : List Letter) → w.length < m → ℝ → H),
      0 ≤ R ∧
      (∀ N, u N a = (shiftedAcousticTrial N).orthogonalProjectionOnto u₀) ∧
      (∀ N t, t ∈ Icc a b → HasDerivAt (u N) (v N t) t) ∧
      (∀ N t, t ∈ Icc a b → (shiftedAcousticTrial N).orthogonalProjectionOnto
        (P.mass t (v N t) + ∑ j, P.flux j t
          (D N J (shiftedAcousticFluxDirection j) (u N t))) =
        (shiftedAcousticTrial N).orthogonalProjectionOnto (M (Q t) (u N t) + f t [])) ∧
      (∀ N t, t ∈ Icc a b → shiftedProjectedWordNorm J m (u N t) ≤ R) ∧
      (∀ N t, t ∈ Icc a b → ∀ w : List Letter, w.length + 1 ≤ m →
        ‖graphTangentialWord (D N J) w (v N t)‖ ≤ R) ∧
      (∀ N w, w.length + 1 ≤ m →
        LipschitzOnWith R.toNNReal
          (fun t => graphTangentialWord (D N J) w (u N t)) (Icc a b)) ∧
      U a = u₀ ∧
      TendstoUniformlyOn (fun N t => (u N t : H)) U atTop (Icc a b) ∧
      TendstoUniformlyOn (fun N t => (v N t : H)) V atTop (Icc a b) ∧
      (∀ w hw, TendstoUniformlyOn (fun N t =>
        (graphTangentialWord (D N J) w (u N t) : H)) (W w hw) atTop (Icc a b)) ∧
      (∀ hw, EqOn (W [] hw) U (Icc a b)) ∧
      (∀ w hw, ContinuousOn (W w hw) (Icc a b)) ∧
      (∀ w hw t, t ∈ Icc a b → ‖W w hw t‖ ≤ R) ∧
      (∀ (i : Letter) w (hw : (i :: w).length < m) t, t ∈ Icc a b →
        HasShiftedAcousticTangentialDeriv J i
          (W w (by simp only [List.length_cons] at hw; omega) t) (W (i :: w) hw t)) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt U (V t) (Icc a b) t ∧
        P.mass t (V t) + (∑ j, P.flux j t
          (W [shiftedAcousticFluxDirection j] (by simp; omega) t)) =
          M (Q t) (U t) + f t []) := by
  let S (t : ℝ) : Letter → B := Sum.elim (Fin.cases (S₀ t) fun _ => 0) (Srot t)
  let AJ (t : ℝ) (w : List Letter) := M (graphCoefficientWord δ w (A t))
  let QJ (t : ℝ) (w : List Letter) := M (graphCoefficientWord δ w (Q t))
  let SJ (t : ℝ) (j : Fin 4) (w : List Letter) :=
    M (graphCoefficientWord δ w (S t (shiftedAcousticFluxDirection j)))
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hreal (t : ℝ) (ht : t ∈ Icc a b) (x : OuterTorus × UnitSphere) :=
    acoustic_outer_overlap_eq_of_completed_principal P t x α L (κ t x) (p t x) (Y t x) (X t x)
      (hPrincipal t ht x)
  have hSym (t : ℝ) (ht : t ∈ Icc a b) (x : OuterTorus × UnitSphere) :=
    (hreal t ht x).1
  have hcoer (t : ℝ) (ht : t ∈ Icc a b) (x : H) :
      c * ‖x‖ ^ 2 ≤ inner ℝ x (P.mass t x) :=
    shifted_outer_interval_mass_coercive P t (fun y z => by
      rw [(hreal t ht y).2.1]
      exact hCoer t ht y z) x
  have hac : ContinuousOn (P.mass (ν := outerTransverseMeasure)) (Icc a b) :=
    fun t ht => (hAt t ht).continuousAt.continuousWithinAt
  have hs (t : ℝ) (ht : t ∈ Icc a b) (j : Fin 4) :
      M (S t (shiftedAcousticFluxDirection j)) = P.flux j t := by
    refine Fin.cases (hFlux₀ t ht) (fun i => hFluxRot t ht i) j
  have hgal (N : ℕ) := exists_shifted_acoustic_galerkin_solution P N ha hc
    (fun j => (shiftedAcousticTrial N).subtypeL.comp (D N J (shiftedAcousticFluxDirection j)))
    (fun t => M (Q t)) (fun t => f t []) u₀ hac hSc hQc hfc hcoer
  choose u v hui hgal using hgal
  have hdu N t ht := (hgal N t ht).1
  have hEq (N : ℕ) (t : ℝ) (ht : t ∈ Icc a b) :
      (shiftedAcousticTrial N).orthogonalProjectionOnto
        (P.mass t (v N t) + ∑ j, P.flux j t
          (D N J (shiftedAcousticFluxDirection j) (u N t))) =
        (shiftedAcousticTrial N).orthogonalProjectionOnto (M (Q t) (u N t) + f t []) :=
    (hgal N t ht).2
  have huc N : ContinuousOn (u N) (Icc a b) :=
    fun t ht => (hdu N t ht).continuousAt.continuousWithinAt
  have hvc N := continuousOn_shifted_galerkin_velocity P (fun t => M (Q t)) (fun t => f t [])
    (u N) (v N) hc hac hSc hQc hfc hcoer (huc N) (hEq N)
  have hsym (t : ℝ) (ht : t ∈ Icc a b) :
      (M (A t) : H →ₗ[ℝ] H).IsSymmetric ∧ ∀ j, (M (S t j) : H →ₗ[ℝ] H).IsSymmetric := by
    have hp := P.symmetric (ν := outerTransverseMeasure) t (hSym t ht)
    refine ⟨by rw [hMass t]; exact hp.1, ?_⟩
    intro j
    rcases j with j | j
    · refine Fin.cases ?_ (fun i => ?_) j
      · change (M (S₀ t) : H →ₗ[ℝ] H).IsSymmetric
        rw [hFlux₀ t ht]
        exact hp.2 0
      · change (M 0 : H →ₗ[ℝ] H).IsSymmetric
        simp
    · change (M (Srot t j) : H →ₗ[ℝ] H).IsSymmetric
      rw [hFluxRot t ht]
      exact hp.2 j.succ
  have hdiv (t : ℝ) (ht : t ∈ Icc a b) (j : Letter) : ‖M (δ j (S t j))‖ ≤ C := by
    have h1 (i : Letter) := (hCoeff t ht [i] (by simp; omega)).2.2
    rcases j with j | j
    · refine Fin.cases ?_ (fun i => ?_) j
      · exact h1 (.inl 0) 0
      · change ‖M (δ (.inl i.succ) 0)‖ ≤ C
        simpa only [map_zero, norm_zero] using hC
    · exact h1 (.inr j) j.succ
  let β' := shiftedAcousticTangentialBracket β
  let Kβ := ∑ i : Letter, ∑ j : Letter, ∑ l : Letter, |β' i l j|
  let CE := (1 + Kβ) ^ m * C
  have hKβ : 0 ≤ Kβ := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hCK : C ≤ CE := le_mul_of_one_le_left hC (one_le_pow₀ (by linarith only [hKβ]))
  have hβsum (i j : Letter) : (∑ l, |β' i l j|) ≤ Kβ := by
    apply (Finset.single_le_sum (f := fun j => ∑ l, |β' i l j|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
    exact Finset.single_le_sum (f := fun r => ∑ j : Letter, ∑ l : Letter, |β' r l j|)
      (fun r _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => abs_nonneg (β' r l j))
      (Finset.mem_univ i)
  have hraw (t : ℝ) (ht : t ∈ Icc a b) (w : List Letter) (hw : w.length ≤ m) (j : Letter) :
      ‖M (graphCoefficientWord δ w (S t j))‖ ≤ C := by
    rcases j with j | j
    · refine Fin.cases ((hCoeff t ht w hw).2.2 0) (fun i => ?_) j
      change ‖M (graphCoefficientWord δ w 0)‖ ≤ C
      simpa only [map_zero, norm_zero] using hC
    · exact (hCoeff t ht w hw).2.2 j.succ
  obtain ⟨E, hE, hEnergy⟩ :=
    exists_uniform_shifted_projected_word_bound M δ β'
      A Q S A' (fun t => f t []) m (J := J) hab hc (hC.trans hCK) hT
      (fun t ht => by simpa only [hMass] using hAt t ht) hTimeBound hfc hsym
      (fun t ht z => by rw [hMass t]; exact hcoer t ht z)
      (fun t ht w hw => ⟨((hCoeff t ht w hw).1).trans hCK, ((hCoeff t ht w hw).2.1).trans hCK,
        fun j => (norm_shifted_flux_coefficient_word_le M δ β' hKβ hβsum w (S t) C hC
          (fun q hq => hraw t ht q (hq.trans hw)) j).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith only [hKβ]) hw) hC)⟩)
      (fun t ht j => (hdiv t ht j).trans hCK)
  have hU (N : ℕ) (t : ℝ) (ht : t ∈ Icc a b) : shiftedProjectedWordNorm J m (u N t) ≤ E := by
    let Z := shiftedAcousticTrial N
    apply hEnergy N (u N) (v N)
      (fun i d x => shifted_trial_deriv_compression (hCoeffDeriv i d) N x)
      (hBracket N) (hdu N) _ _ _ t ht
    · intro r hr
      have hsum : (∑ i, Z.orthogonalProjectionOnto (M (S r i) (D N J i (u N r)))) =
          ∑ j, Z.orthogonalProjectionOnto (P.flux j r
            (D N J (shiftedAcousticFluxDirection j) (u N r))) := by
        rw [Fintype.sum_sum_type, Fin.sum_univ_two]
        conv_rhs => rw [Fin.sum_univ_succ]
        rw [show (1 : Fin 2) = Fin.succ 0 from rfl]
        simp only [S, shiftedAcousticFluxDirection, Sum.elim_inl, Sum.elim_inr, Fin.cases_zero,
          Fin.cases_succ, hFlux₀ r hr, hFluxRot r hr, map_zero, zero_apply, add_zero]
      rw [hMass r]
      change Z.orthogonalProjectionOnto (P.mass r (v N r)) + _ =
        Z.orthogonalProjectionOnto (M (Q r) (u N r)) + _
      change Z.orthogonalProjectionOnto (P.mass r (v N r)) +
        (∑ i, Z.orthogonalProjectionOnto (M (S r i) (D N J i (u N r)))) =
        Z.orthogonalProjectionOnto (M (Q r) (u N r)) + Z.orthogonalProjectionOnto (f r [])
      rw [hsum, ← map_sum, ← map_add, ← map_add]
      exact hEq N r hr
    · intro w hw
      rw [hui N]
      exact (norm_shifted_projected_word_le_of_has_word (hTrace w hw) N).trans (hTraceBound w hw)
    · intro r hr w hw
      exact (norm_shifted_projected_word_le_of_has_word
        (has_shifted_word_of_jet (f r) (hForcingDeriv r hr) w hw) N).trans (hForcing r hr w hw)
  have hAJ (t : ℝ) (_ht : t ∈ Icc a b) : AJ t [] = P.mass t := hMass t
  have hSJ (t : ℝ) (ht : t ∈ Icc a b) (j : Fin 4) : SJ t j [] = P.flux j t := hs t ht j
  have hcoef (t : ℝ) (ht : t ∈ Icc a b) (w : List Letter) (hw : w.length ≤ m) :
      ‖AJ t w‖ ≤ C ∧ ‖QJ t w‖ ≤ C ∧ ∀ j, ‖SJ t j w‖ ≤ C :=
    ⟨(hCoeff t ht w hw).1, (hCoeff t ht w hw).2.1, (hCoeff t ht w hw).2.2⟩
  have hder (t : ℝ) (_ht : t ∈ Icc a b) (w : List Letter) (_hw : w.length < m) (i : Letter) :
      HasShiftedCoefficientDeriv J i (AJ t w) (AJ t (i :: w)) ∧
      HasShiftedCoefficientDeriv J i (QJ t w) (QJ t (i :: w)) ∧
      ∀ j, HasShiftedCoefficientDeriv J i (SJ t j w) (SJ t j (i :: w)) :=
    ⟨hCoeffDeriv _ _, hCoeffDeriv _ _, fun _ => hCoeffDeriv _ _⟩
  let k := m - 1
  have hkm : k + 1 = m := by dsimp only [k]; omega
  let CF := Real.sqrt (graphWordsThrough Letter k).card * F
  let CM := shiftedProjectedMassWordConstant c ((2 : ℝ) ^ k * C) k
  let R := max (max F E) (CM * (5 * ((1 + (2 : ℝ) ^ k) * C * E) + CF))
  have hR : 0 ≤ R := hF.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hCM : 0 ≤ CM := shifted_projected_mass_word_constant_nonneg hc (by positivity) k
  have hER : E ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hFR : F ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hV (N : ℕ) (t : ℝ) (ht : t ∈ Icc a b) (w : List Letter) (hw : w.length + 1 ≤ m) :
      ‖graphTangentialWord (D N J) w (v N t)‖ ≤ R := by
    let Z := shiftedAcousticTrial N
    have hFk : shiftedProjectedWordNorm J k (Z.orthogonalProjectionOnto (f t [])) ≤ CF := by
      rw [show CF = Real.sqrt ((graphWordsThrough Letter k).card * F ^ 2) by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hF]]
      apply Real.sqrt_le_sqrt
      rw [show (↑(graphWordsThrough Letter k).card : ℝ) * F ^ 2 =
        ∑ _w ∈ graphWordsThrough Letter k, F ^ 2 by simp]
      apply Finset.sum_le_sum
      intro p hp
      have hpm : p.length ≤ m := (mem_graphWordsThrough.mp hp).trans (by omega)
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_shifted_projected_word_le_of_has_word
          (has_shifted_word_of_jet (f t) (hForcingDeriv t ht) p hpm) N).trans
          (hForcing t ht p hpm)) 2
    have hb := norm_shifted_projected_normal_word_le P t hc hC (AJ t) (QJ t) (SJ t)
      (m := k) (hAJ t ht) (hSJ t ht)
      (fun p hp => hder t ht p (by omega)) (fun p hp => hcoef t ht p (by omega))
      (u N t) (v N t) (f t []) (hcoer t ht) (hEq N t ht) w (by omega)
    rw [hkm] at hb
    refine hb.trans ((mul_le_mul_of_nonneg_left (add_le_add ?_ hFk) hCM).trans (le_max_right _ _))
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hU N t ht) (by positivity)) (by norm_num)
  have hLip (N : ℕ) (w : List Letter) (hw : w.length + 1 ≤ m) :
      LipschitzOnWith R.toNNReal (fun t => graphTangentialWord (D N J) w (u N t)) (Icc a b) := by
    apply (convex_Icc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun t ht => (hasDerivAt_graphTangentialWord (D N J) w (hdu N t ht)).hasDerivWithinAt)
    intro t ht
    apply NNReal.coe_le_coe.mp
    rw [Real.coe_toNNReal _ hR]
    exact hV N t ht w hw
  have hstart : Tendsto (fun n => (u n a : H)) atTop (𝓝 u₀) := by
    simpa only [hui, Submodule.starProjection_apply] using tendsto_shiftedAcousticTrial_starProjection u₀
  obtain ⟨U, V, W, hUa, hUlim, hVlim, hWlim, hW₀, hWb, _, hPair, _, hInt⟩ :=
    exists_shifted_galerkin_continuation_on_Icc P hm ha hc hJ hT hC hR
      AJ QJ SJ A' f u₀ u v hAJ hSJ hAt hTimeBound hSym hcoer hSc hQc hcoef hder
      (fun t ht w hw => (hForcing t ht w hw).trans hFR) hForcingDeriv
      (fun N t ht w hw => (norm_shifted_projected_word_le_word_norm hw (u N t)).trans
        ((hU N t ht).trans hER))
      hV hvc hdu hstart hEq
  have hVc : ContinuousOn V (Icc a b) :=
    hVlim.continuousOn (Eventually.frequently (Eventually.of_forall fun N =>
      (shiftedAcousticTrial N).subtypeL.continuous.comp_continuousOn (hvc N)))
  refine ⟨u, v, R, U, V, W, hR, hui, hdu, hEq, fun N t ht => (hU N t ht).trans hER,
    hV, hLip, hUa, hUlim, hVlim, hWlim, hW₀, ?_, hWb, ?_, ?_⟩
  · intro w hw
    exact (hWlim w hw).continuousOn (Eventually.frequently (Eventually.of_forall fun N =>
      ((shiftedAcousticTrial N).subtypeL.comp (graphTangentialWord (D N J) w)).continuous.comp_continuousOn (huc N)))
  · intro i w hw t ht
    exact hasShiftedAcousticTangentialDeriv_of_trial_pairing (hPair i w hw t ht)
  · intro t ht
    refine ⟨hasDerivWithinAt_of_shifted_normal_integral hVc hInt ht, ?_⟩
    let r (N : ℕ) : H := P.mass t (v N t) +
      (∑ j, P.flux j t (D N J (shiftedAcousticFluxDirection j) (u N t))) -
        (M (Q t) (u N t) + f t [])
    have hSconv (j : Fin 4) :
        Tendsto (fun N => P.flux j t (D N J (shiftedAcousticFluxDirection j) (u N t)))
          atTop (𝓝 (P.flux j t (W [shiftedAcousticFluxDirection j] (by simp; omega) t))) := by
      have hj := (hWlim [shiftedAcousticFluxDirection j] (by simp; omega)).tendsto_at ht
      simpa only [Function.comp_def, graphTangentialWord, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply] using (P.flux j t).continuous.continuousAt.tendsto.comp hj
    apply sub_eq_zero.mp (shifted_limit_eq_zero_of_projected_residual r _ ?_ ?_)
    · exact (((P.mass t).continuous.continuousAt.tendsto.comp (hVlim.tendsto_at ht)).add
        (tendsto_finsetSum Finset.univ fun j _ => hSconv j)).sub
        (((M (Q t)).continuous.continuousAt.tendsto.comp (hUlim.tendsto_at ht)).add
          tendsto_const_nhds)
    · intro N
      dsimp only [r]
      rw [map_sub, hEq N t ht, sub_self]

end Continuation

end NLW
