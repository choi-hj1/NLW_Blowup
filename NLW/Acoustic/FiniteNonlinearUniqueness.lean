module

public import NLW.Acoustic.FiniteNonlinearCauchy
import all NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.FiniteNonlinearEvolution
import all NLW.Acoustic.ShiftedWordLimitAssembly
import all NLW.Acoustic.FiniteNonlinearCauchy
import NLW.Acoustic.FiniteTrialMultiplierDeriv
import Mathlib.Tactic.Positivity

/-! # Difference energy for finite nonlinear acoustic sections -/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped ContDiff Matrix NNReal

local notation "X" => OuterTorus × UnitSphere
local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ
local notation "lift" => shiftedAcousticArrayToL2
local notation "mult" => continuousMatrixMultiplier (ν := outerTransverseMeasure)
local notation "act" => acousticContinuousMatrixAction
local notation "flow" => finiteAcousticTangentialFlow

local instance : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- The acoustic difference energy also allows an extra forcing whose
pairing with the difference is nonpositive. -/
theorem shifted_acoustic_difference_eq_zero_of_dissipative_forcing
    {a b c K B L J : ℝ} {w v r g : ℝ → H} {d : Letter → ℝ → H}
    {A A' : ℝ → H →L[ℝ] H} {S S' : Letter → ℝ → H →L[ℝ] H}
    (hs : a ≤ b) (hc : 0 < c) (hK : 0 ≤ K) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hw : ContinuousOn w (Icc a b)) (hA : ContinuousOn A (Icc a b))
    (hwd : ∀ t ∈ Ioo a b, HasDerivAt w (v t) t)
    (hAd : ∀ t ∈ Ioo a b, HasDerivAt A (A' t) t)
    (hcoer : ∀ t ∈ Icc a b, ∀ z, c * ‖z‖ ^ 2 ≤ inner ℝ z (A t z))
    (hAs : ∀ t ∈ Ioo a b, (A t : H →ₗ[ℝ] H).IsSymmetric)
    (hSs : ∀ t ∈ Ioo a b, ∀ j, (S j t : H →ₗ[ℝ] H).IsSymmetric)
    (hSd : ∀ t ∈ Ioo a b, ∀ j, HasShiftedCoefficientDeriv J j (S j t) (S' j t))
    (hwdx : ∀ t ∈ Ioo a b, ∀ j, HasShiftedAcousticTangentialDeriv J j (w t) (d j t))
    (heq : ∀ t ∈ Ioo a b, A t (v t) + ∑ j, S j t (d j t) = r t + g t)
    (hAb : ∀ t ∈ Ioo a b, ‖A' t‖ ≤ K)
    (hSb : ∀ t ∈ Ioo a b, ∀ j, ‖S' j t‖ ≤ B)
    (hr : ∀ t ∈ Ioo a b, ‖r t‖ ≤ L * ‖w t‖)
    (hg : ∀ t ∈ Ioo a b, inner ℝ (w t) (g t) ≤ 0)
    (hzero : w a = 0) : EqOn w 0 (Icc a b) := by
  let e (t : ℝ) := inner ℝ (w t) (A t (w t))
  let M := (K + 5 * B + 2 * L) / c
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have he : ContinuousOn e (Icc a b) := hw.inner (hA.clm_apply hw)
  have hrate (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt e (deriv e t) t ∧ deriv e t ≤ M * e t := by
    let k := inner ℝ (w t) (A' t (w t)) + ∑ j, inner ℝ (w t) (S' j t (w t)) +
      2 * inner ℝ (w t) (r t + g t)
    have hk : HasDerivAt e k t := by
      have hcancel (j : Letter) : 2 * inner ℝ (w t) (S j t (d j t)) =
          -inner ℝ (w t) (S' j t (w t)) := by
        have hh := (hwdx t ht j).inner_eq_neg (shifted_coeff_mul_deriv (hSd t ht j) (hwdx t ht j))
        have hsymm : inner ℝ (d j t) (S j t (w t)) = inner ℝ (w t) (S j t (d j t)) :=
          ((hSs t ht j).apply_clm _ _).symm.trans (real_inner_comm _ _)
        rw [hsymm, inner_add_right] at hh
        linarith
      have hpair := congrArg (fun z : H => inner ℝ (w t) z) (heq t ht)
      simp only [inner_add_right, inner_sum] at hpair
      have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Letter))) rfl (fun j _ => hcancel j)
      rw [← Finset.mul_sum, Finset.sum_neg_distrib] at hsum
      have henergy := hasDerivWithinAt_symmetric_energy (hwd t ht).hasDerivWithinAt
        (s := Set.univ) (hAd t ht).hasDerivWithinAt (hAs t ht)
      apply hasDerivWithinAt_univ.mp
      convert henergy using 1
      rw [real_inner_comm (A t (w t)) (v t), (hAs t ht).apply_clm (w t) (v t)]
      simp only [k, inner_add_right]
      linarith
    rw [hk.deriv]
    refine ⟨hk, ?_⟩
    have hcoef (F : H →L[ℝ] H) (N : ℝ) (hN : ‖F‖ ≤ N) :
        inner ℝ (w t) (F (w t)) ≤ N * ‖w t‖ ^ 2 :=
      (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left (F.le_of_opNorm_le hN _) (norm_nonneg _)).trans_eq (by ring)))
    have hdiv : ∑ j, inner ℝ (w t) (S' j t (w t)) ≤ 5 * B * ‖w t‖ ^ 2 := by
      calc
        _ ≤ ∑ _ : Letter, B * ‖w t‖ ^ 2 :=
          Finset.sum_le_sum fun j _ => hcoef _ _ (hSb t ht j)
        _ = _ := by simp [mul_assoc]
    have hpair : inner ℝ (w t) (r t + g t) ≤ L * ‖w t‖ ^ 2 := by
      rw [inner_add_right]
      have h := (le_abs_self (inner ℝ (w t) (r t))).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hr t ht) (norm_nonneg _)))
      nlinarith only [h, hg t ht]
    have hmul := mul_le_mul_of_nonneg_left (hcoer t (Ioo_subset_Icc_self ht) (w t)) hM
    change M * (c * ‖w t‖ ^ 2) ≤ M * e t at hmul
    rw [← mul_assoc, show M * c = K + 5 * B + 2 * L from div_mul_cancel₀ _ hc.ne'] at hmul
    dsimp only [k]
    nlinarith only [hcoef _ _ (hAb t ht), hdiv, hpair, hmul]
  let f (t : ℝ) := Real.exp (-M * (t - a)) * e t
  have hf : ContinuousOn f (Icc a b) := (by fun_prop : Continuous (fun t => Real.exp (-M * (t - a)))).continuousOn.mul he
  have hfd (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt f (Real.exp (-M * (t - a)) * (deriv e t - M * e t)) t := by
    have h := (((hasDerivAt_id t).sub_const a).const_mul (-M)).exp.fun_mul (hrate t ht).1
    simp only [id_eq, mul_one] at h
    apply h.congr_deriv
    ring
  have hanti : AntitoneOn f (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hf
    · rw [interior_Icc]
      exact fun t ht => (hfd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hfd t ht).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (sub_nonpos.mpr (hrate t ht).2)
  intro t ht
  have hf₀ : f a = 0 := by simp [f, e, hzero]
  have ht₀ := hanti (left_mem_Icc.mpr hs) ht ht.1
  rw [hf₀] at ht₀
  have het : e t ≤ 0 := nonpos_of_mul_nonpos_right ht₀ (Real.exp_pos _)
  have hwt := nonpos_of_mul_nonpos_right ((hcoer t ht (w t)).trans het) hc
  exact norm_eq_zero.mp (by nlinarith only [hwt])

/-- On a closed interval, a residual bounded by the section norm of the
difference is absorbed into the acoustic Gronwall coefficient. -/
theorem shifted_acoustic_difference_eq_zero_on_Icc
    {a b c K B L J : ℝ} {w v r : ℝ → H} {d : Letter → ℝ → H}
    {A A' : ℝ → H →L[ℝ] H} {S S' : Letter → ℝ → H →L[ℝ] H}
    (hs : a ≤ b) (hc : 0 < c) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hw : ContinuousOn w (Icc a b)) (hA : ContinuousOn A (Icc a b))
    (hwd : ∀ t ∈ Ioo a b, HasDerivAt w (v t) t)
    (hAd : ∀ t ∈ Ioo a b, HasDerivAt A (A' t) t)
    (hcoer : ∀ t ∈ Icc a b, ∀ z, c * ‖z‖ ^ 2 ≤ inner ℝ z (A t z))
    (hAs : ∀ t ∈ Ioo a b, (A t : H →ₗ[ℝ] H).IsSymmetric)
    (hSs : ∀ t ∈ Ioo a b, ∀ j, (S j t : H →ₗ[ℝ] H).IsSymmetric)
    (hSd : ∀ t ∈ Ioo a b, ∀ j,
      HasShiftedCoefficientDeriv J j (S j t) (S' j t))
    (hwdx : ∀ t ∈ Ioo a b, ∀ j,
      HasShiftedAcousticTangentialDeriv J j (w t) (d j t))
    (heq : ∀ t ∈ Ioo a b, A t (v t) + ∑ j, S j t (d j t) = r t)
    (hAb : ∀ t ∈ Ioo a b, ‖A' t‖ ≤ K)
    (hSb : ∀ t ∈ Ioo a b, ∀ j, ‖S' j t‖ ≤ B)
    (hr : ∀ t ∈ Ioo a b, ‖r t‖ ≤ L * ‖w t‖)
    (hzero : w a = 0) : EqOn w 0 (Icc a b) :=
  shifted_acoustic_difference_eq_zero_of_dissipative_forcing (g := 0) hs hc hK hB
    (le_max_right L 0) hw hA hwd hAd hcoer hAs hSs hSd hwdx
    (fun t ht => by simpa only [Pi.zero_apply, add_zero] using heq t ht) hAb hSb
    (fun t ht => (hr t ht).trans (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _)))
    (fun t _ => by simp) hzero

private theorem strong_flow_derivative {J : ℝ} {j : Letter} {u d : C(X, Vec)}
    (hu : HasDerivAt (fun s => u.comp (flow J j s)) d 0) :
    HasShiftedAcousticTangentialDeriv J j (lift u) (lift d) := by
  simpa only [HasShiftedAcousticTangentialDeriv, Function.comp_def,
    shiftedAcousticArrayToL2_comp_tangentialFlow] using
    shiftedAcousticArrayToL2.hasFDerivAt.comp_hasDerivAt 0 hu


private theorem continuous_section_eval {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} {u : ℝ → C(X, E)} (hu : ContinuousOn u (Icc a b)) :
    Continuous (fun y : Icc a b × X => u y.1 y.2) :=
  continuous_eval.comp ((hu.domRestrict.comp continuous_fst).prodMk continuous_snd)

private theorem norm_lift_le_of_pointwise {u r : C(X, Vec)} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ x, ‖r x‖ ≤ L * ‖u x‖) :
    ‖lift r‖ ≤ (6 * (6 * L)) * ‖lift u‖ := by
  let toLp : C(X, ℝ) →L[ℝ] Lp ℝ 2 outerTransverseMeasure :=
    ContinuousMap.toLp 2 outerTransverseMeasure ℝ
  let f (i : Fin 6) : C(X, ℝ) :=
    ⟨fun x => ‖u x i‖, ((continuous_apply i).comp u.continuous).norm⟩
  let z (i : Fin 6) := toLp (f i)
  let q := L • ∑ i, z i
  have hzi : ∀ᵐ x ∂outerTransverseMeasure, ∀ i, z i x = ‖u x i‖ :=
    eventually_all.mpr fun i =>
      ContinuousMap.coeFn_toLp (μ := outerTransverseMeasure) (p := 2) (𝕜 := ℝ) (f i)
  have hq : ∀ᵐ x ∂outerTransverseMeasure, q x = L * ∑ i, ‖u x i‖ := by
    filter_upwards [hzi, Lp.coeFn_smul L (∑ i, z i), Lp.coeFn_fun_finsetSum Finset.univ z]
      with x hzi hsm hsum
    rw [show q x = _ from hsm]
    change L * (∑ i, z i) x = _
    rw [hsum]
    simp only [hzi]
  have hrow (i : Fin 6) : ‖lift r i‖ ≤ ‖q‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [shiftedAcousticArrayToL2_ae r, hq] with x hr hq
    rw [hr i, hq, Real.norm_of_nonneg (mul_nonneg hL
      (Finset.sum_nonneg fun j _ => norm_nonneg (u x j)))]
    exact (norm_le_pi_norm (r x) i).trans ((h x).trans (mul_le_mul_of_nonneg_left
      ((pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun j _ => norm_nonneg (u x j))).mpr
        (fun j => Finset.single_le_sum (fun k _ => norm_nonneg (u x k)) (Finset.mem_univ j))) hL))
  have hz (i : Fin 6) : ‖z i‖ ≤ ‖lift u i‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [shiftedAcousticArrayToL2_ae u, hzi] with x hu hx
    rw [hu i, hx i, Real.norm_of_nonneg (norm_nonneg _)]
  have hqb : ‖q‖ ≤ (6 * L) * ‖lift u‖ := by
    rw [show q = L • ∑ i, z i from rfl, norm_smul, Real.norm_of_nonneg hL]
    calc
      _ ≤ L * ∑ i, ‖z i‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) hL
      _ ≤ L * ∑ _i : Fin 6, ‖lift u‖ := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ => (hz i).trans (PiLp.norm_apply_le _ _)) hL
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat]; ring
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2]
  calc
    _ ≤ ∑ _i : Fin 6, ‖q‖ ^ 2 := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hrow i) 2
    _ = 6 * ‖q‖ ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    _ ≤ (6 * ‖q‖) ^ 2 := by nlinarith only [sq_nonneg ‖q‖]
    _ ≤ _ := by simpa only [mul_assoc] using (pow_le_pow_left₀
      (show 0 ≤ 6 * ‖q‖ from by positivity) (mul_le_mul_of_nonneg_left hqb (by positivity)) 2)

private theorem continuousOn_norm_bounded {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} {f : ℝ → E} (hf : ContinuousOn f (Icc a b)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, ‖f t‖ ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hf.norm
  exact ⟨max M 0, le_max_right _ _, fun t ht =>
    (hM (mem_image_of_mem _ ht)).trans (le_max_left _ _)⟩


private theorem finite_point_coefficients_symmetric (mode : FiniteGraphNormalization)
    (ε α ℓ δ γ : ℝ) (p : FiniteAcousticPoint) :
    (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1).IsSymm ∧
      ∀ j, (Matrix.of ((finiteAcousticPointCoefficients mode ε α ℓ δ γ p).2.1 j)).IsSymm := by
  let P := acousticOuterPhysicalSignedPrincipal mode ε p.speed α ℓ p.height
    (finiteAcousticPointJet mode ε γ p) p.shear (Matrix.of p.frame)
  have hP : P.2.2.IsSymm := acoustic_outer_signed_principal_isSymm mode ε p.speed α ℓ p.height
    (finiteAcousticPointJet mode ε γ p) p.shear (ε⁻¹ • Matrix.of p.frame)
  exact finite_graph_completed_symmetrizer_isSymm mode ε p.speed P.1 P.2.1
    hP (shiftedRotationKernel p.sphere)

private theorem continuous_matrix_multiplier_symmetric (P : C(X, Mat))
    (h : ∀ x, (Matrix.of (P x)).IsSymm) : (mult P : H →ₗ[ℝ] H).IsSymmetric := by
  change (continuousMatrixAction (ν := outerTransverseMeasure) P : H →ₗ[ℝ] H).IsSymmetric
  unfold continuousMatrixAction
  exact isSymmetric_l2MatrixMultiplier _ _ h

private theorem postcomp_derivative {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ 1 f)
    {u : ℝ → C(X, E)} {v : C(X, E)} {t : ℝ} (hu : HasDerivAt u v t) :
    HasDerivAt (fun s => (⟨f, hf.continuous⟩ : C(E, F)).comp (u s))
      (continuousMapPointwiseApply
        ((⟨fderiv ℝ f, hf.continuous_fderiv one_ne_zero⟩ : C(E, E →L[ℝ] F)).comp (u t)) v) t :=
  (hasFDerivAt_continuousMap_postcomp hf (u t)).comp_hasDerivAt t hu

private theorem postcomp_derivative_continuousOn {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ 1 f)
    {u v : ℝ → C(X, E)} {I : Set ℝ} (hu : ContinuousOn u I) (hv : ContinuousOn v I) :
    ContinuousOn (fun t => continuousMapPointwiseApply
      ((⟨fderiv ℝ f, hf.continuous_fderiv one_ne_zero⟩ : C(E, E →L[ℝ] F)).comp (u t)) (v t)) I :=
  (continuousMapPointwiseApply.continuous.comp_continuousOn
    ((ContinuousMap.continuous_postcomp _).comp_continuousOn hu)).clm_apply hv

private theorem section_pair_derivative {t : ℝ}
    {B : ℝ → C(X, FiniteAcousticBackground)} {u : ℝ → C(X, Vec)}
    {B' : C(X, FiniteAcousticBackground)} {u' : C(X, Vec)}
    (hB : HasDerivAt B B' t) (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s => (B s).prodMk (u s)) (B'.prodMk u') t :=
  (sectionPair FiniteAcousticBackground Vec).hasFDerivAt.comp_hasDerivAt t (hB.prodMk hu)

private theorem section_pair_continuousOn {I : Set ℝ}
    {B : ℝ → C(X, FiniteAcousticBackground)} {u : ℝ → C(X, Vec)}
    (hB : ContinuousOn B I) (hu : ContinuousOn u I) :
    ContinuousOn (fun s => (B s).prodMk (u s)) I :=
  (sectionPair FiniteAcousticBackground Vec).continuous.comp_continuousOn (hB.prodMk hu)


private abbrev Coefficients := Mat × (Fin 4 → Mat) × Mat × Vec

private abbrev GeneratorCoefficients := Mat × (Letter → Mat) × Mat × Vec

private noncomputable def expandAcousticPointCoefficients (Ω : ℝ × ℝ)
    (C : Coefficients) : GeneratorCoefficients :=
  (C.1, finiteAcousticGeneratorFlux Ω C.2.1, C.2.2)

private theorem contDiff_expandAcousticPointCoefficients (Ω : ℝ × ℝ) :
    ContDiff ℝ 1 (expandAcousticPointCoefficients Ω) := by
  refine contDiff_fst.prodMk ((contDiff_pi.mpr ?_).prodMk contDiff_snd.snd)
  intro j
  rcases j with j | j
  · refine Fin.cases ?_ (fun i => ?_) j
    · simp only [finiteAcousticGeneratorFlux_inl_zero]
      exact (contDiff_const (c := Ω.1)).smul ((contDiff_pi.mp contDiff_snd.fst) 0 :
          ContDiff ℝ 1 (fun C : Coefficients => C.2.1 0))
    · rw [show i.succ = (1 : Fin 2) by fin_cases i; rfl]
      simp only [finiteAcousticGeneratorFlux_inl_one]
      exact (contDiff_const (c := Ω.2)).smul ((contDiff_pi.mp contDiff_snd.fst) 0 :
          ContDiff ℝ 1 (fun C : Coefficients => C.2.1 0))
  · simpa only [finiteAcousticGeneratorFlux_inr] using
      ((contDiff_pi.mp contDiff_snd.fst) j.succ :
        ContDiff ℝ 1 (fun C : Coefficients => C.2.1 j.succ))

private theorem expandAcousticPointCoefficients_readback (Ω : ℝ × ℝ)
    (C : FiniteAcousticSectionCoefficients) (x : X) :
    expandAcousticPointCoefficients Ω (C.1 x, fun j => C.2.1 j x, C.2.2.1 x, C.2.2.2 x) =
      (C.1 x, fun i => finiteAcousticGeneratorFlux Ω C.2.1 i x, C.2.2.1 x, C.2.2.2 x) := by
  have he : (fun i => finiteAcousticGeneratorFlux Ω C.2.1 i x) =
      finiteAcousticGeneratorFlux Ω (fun j => C.2.1 j x) := by
    funext i
    exact map_finiteAcousticGeneratorFlux (ContinuousMap.evalCLM ℝ x).toLinearMap Ω C.2.1 i
  simp only [expandAcousticPointCoefficients, he]

private theorem sum_physicalFlux_eq_generator (Ω : ℝ × ℝ)
    (s : Fin 4 → C(X, Mat)) (d : Letter → Vec) (x : X) :
    (∑ j, Matrix.of (s j x) *ᵥ finiteAcousticClockDirections Ω d j) =
      ∑ i, Matrix.of (finiteAcousticGeneratorFlux Ω s i x) *ᵥ d i := by
  rw [sum_finiteAcousticClockDirections_mulVec]
  apply Finset.sum_congr rfl
  intro i _
  let e : C(X, Mat) →ₗ[ℝ] Matrix (Fin 6) (Fin 6) ℝ :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.comp (ContinuousMap.evalCLM ℝ x).toLinearMap
  exact congrArg (fun A : Matrix (Fin 6) (Fin 6) ℝ => A *ᵥ d i)
    (map_finiteAcousticGeneratorFlux e Ω s i).symm

private def point_residual (F : FiniteAcousticPoint → GeneratorCoefficients)
    (q : FiniteAcousticPoint × (Vec × (Letter → Vec))) : Vec :=
  let C := F q.1
  Matrix.of C.2.2.1 *ᵥ q.1.2 + C.2.2.2 -
    (Matrix.of C.1 *ᵥ q.2.1 + ∑ j, Matrix.of (C.2.1 j) *ᵥ q.2.2 j)

private theorem contDiff_point_residual {F : FiniteAcousticPoint → GeneratorCoefficients}
    (hF : ContDiff ℝ 1 F) : ContDiff ℝ 1 (point_residual F) := by
  apply contDiff_pi.mpr
  intro i
  have hC := hF.comp (contDiff_fst :
    ContDiff ℝ 1 (Prod.fst : FiniteAcousticPoint × (Vec × (Letter → Vec)) → _))
  have ha (k l : Fin 6) := (contDiff_pi.mp ((contDiff_pi.mp hC.fst) k)) l
  have hf (j : Letter) (k l : Fin 6) :=
    (contDiff_pi.mp ((contDiff_pi.mp ((contDiff_pi.mp hC.snd.fst) j)) k)) l
  have hb (k l : Fin 6) := (contDiff_pi.mp ((contDiff_pi.mp hC.snd.snd.fst) k)) l
  have hg (k : Fin 6) := (contDiff_pi.mp hC.snd.snd.snd) k
  simp only [point_residual, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Matrix.mulVec,
    Matrix.of_apply, dotProduct]
  fun_prop

private theorem actual_section_symmetry (mode : FiniteGraphNormalization)
    {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ : ℝ) (Ω : ℝ × ℝ) (p : C(X, FiniteAcousticPoint))
    (hp : ∀ x, p x ∈ finiteAcousticPointDomain mode ε α ℓ γ) :
    let C := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ p
    (mult C.1 : H →ₗ[ℝ] H).IsSymmetric ∧
      ∀ j, (mult (finiteAcousticGeneratorFlux Ω C.2.1 j) : H →ₗ[ℝ] H).IsSymmetric := by
  intro C
  constructor
  · apply continuous_matrix_multiplier_symmetric
    intro x
    rw [show C.1 x = _ from congrArg Prod.fst
      (finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ p hp x)]
    exact (finite_point_coefficients_symmetric mode ε α ℓ δ γ (p x)).1
  · have hj (j : Fin 4) : (mult (C.2.1 j) : H →ₗ[ℝ] H).IsSymmetric := by
      apply continuous_matrix_multiplier_symmetric
      intro x
      rw [show C.2.1 j x = _ from congrArg (fun c : Coefficients => c.2.1 j)
        (finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ p hp x)]
      exact (finite_point_coefficients_symmetric mode ε α ℓ δ γ (p x)).2 j
    intro i
    rcases i with i | i
    · refine Fin.cases ?_ (fun j => ?_) i
      · rw [finiteAcousticGeneratorFlux_inl_zero, map_smul]
        exact (hj 0).smul (c := Ω.1) (by simp)
      · rw [show j.succ = (1 : Fin 2) by fin_cases j; rfl,
          finiteAcousticGeneratorFlux_inl_one, map_smul]
        exact (hj 0).smul (c := Ω.2) (by simp)
    · simpa only [finiteAcousticGeneratorFlux_inr] using hj i.succ

private theorem coefficient_flow_derivative {f : FiniteAcousticPoint → Mat}
    (hf : ContDiff ℝ 1 f) {p p' : C(X, FiniteAcousticPoint)} {J : ℝ} {j : Letter}
    (hp : HasDerivAt (fun s => p.comp (flow J j s)) p' 0) :
    HasShiftedCoefficientDeriv J j
      (mult ((⟨f, hf.continuous⟩ : C(FiniteAcousticPoint, Mat)).comp p))
      (mult (continuousMapPointwiseApply
        ((⟨fderiv ℝ f, hf.continuous_fderiv one_ne_zero⟩ :
          C(FiniteAcousticPoint, FiniteAcousticPoint →L[ℝ] Mat)).comp p) p')) := by
  apply hasShiftedCoefficientDeriv_continuous_matrix_multiplier
  intro x
  have h := postcomp_derivative hf hp
  rw [finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id] at h
  simpa only [Function.comp_def, ContinuousMap.comp_apply, ContinuousMap.evalCLM_apply,
    finiteAcousticTangentialFlow]
    using ((ContinuousMap.evalCLM ℝ x).hasFDerivAt.comp_hasDerivAt 0 h)


private theorem residual_bound {a b : ℝ} {F : FiniteAcousticPoint → GeneratorCoefficients}
    (hF : ContDiff ℝ 1 F) {B : ℝ → C(X, FiniteAcousticBackground)}
    {u v r vt : ℝ → C(X, Vec)} {vx : Letter → ℝ → C(X, Vec)}
    (hB : ContinuousOn B (Icc a b)) (hu : ContinuousOn u (Icc a b))
    (hv : ContinuousOn v (Icc a b)) (hvt : ContinuousOn vt (Icc a b))
    (hvx : ∀ j, ContinuousOn (vx j) (Icc a b))
    (hr : ∀ t ∈ Icc a b, ∀ x,
      r t x = point_residual F ((B t x, u t x), vt t x, fun j => vx j t x))
    (hz : ∀ t ∈ Icc a b, ∀ x,
      point_residual F ((B t x, v t x), vt t x, fun j => vx j t x) = 0) :
    ∃ L : ℝ, ∀ t ∈ Icc a b, ‖lift (r t)‖ ≤ L * ‖lift (u t - v t)‖ := by
  let p (w : ℝ → C(X, Vec)) (y : Icc a b × X) :
      FiniteAcousticPoint × (Vec × (Letter → Vec)) :=
    ((B y.1 y.2, w y.1 y.2), vt y.1 y.2, fun j => vx j y.1 y.2)
  have hp (w : ℝ → C(X, Vec)) (hw : ContinuousOn w (Icc a b)) : Continuous (p w) :=
    ((continuous_section_eval hB).prodMk (continuous_section_eval hw)).prodMk
      ((continuous_section_eval hvt).prodMk (continuous_pi fun j => continuous_section_eval (hvx j)))
  let K := range (p u) ∪ range (p v)
  have hK : IsCompact K := (isCompact_range (hp u hu)).union (isCompact_range (hp v hv))
  have hloc : LocallyLipschitzOn K (point_residual F) := by
    intro q hq
    obtain ⟨L, s, hs, hl⟩ := (contDiff_point_residual hF).contDiffAt
      (x := q) |>.exists_lipschitzOnWith
    exact ⟨L, s, mem_nhdsWithin_of_mem_nhds hs, hl⟩
  obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact hK
  refine ⟨6 * (6 * (L : ℝ)), fun t ht => norm_lift_le_of_pointwise L.coe_nonneg fun x => by
    let y : Icc a b × X := (⟨t, ht⟩, x)
    have hl := hL.dist_le_mul (x := p u y) (y := p v y)
      (Or.inl (mem_range_self y)) (Or.inr (mem_range_self y))
    rw [dist_eq_norm, Prod.dist_eq, Prod.dist_eq, dist_self, dist_self,
      max_eq_right dist_nonneg, max_eq_left dist_nonneg, dist_eq_norm] at hl
    change ‖point_residual F ((B t x, u t x), vt t x, fun j => vx j t x) -
      point_residual F ((B t x, v t x), vt t x, fun j => vx j t x)‖ ≤
      (L : ℝ) * ‖u t x - v t x‖ at hl
    rw [hz t ht x, sub_zero, ← hr t ht x] at hl
    exact hl⟩

private theorem actual_pointwise_equation_difference
    {C : FiniteAcousticSectionCoefficients} (Ω : ℝ × ℝ) {u ut vt : C(X, Vec)}
    {ux vx : Letter → C(X, Vec)}
    (hu : ∀ x, Matrix.of (C.1 x) *ᵥ ut x + ∑ j, Matrix.of (finiteAcousticGeneratorFlux Ω C.2.1 j x) *ᵥ ux j x =
      Matrix.of (C.2.2.1 x) *ᵥ u x + C.2.2.2 x) :
    let r := act C.2.2.1 u + C.2.2.2 -
      (act C.1 vt + ∑ j, act (finiteAcousticGeneratorFlux Ω C.2.1 j) (vx j))
    mult C.1 (lift (ut - vt)) + (∑ j, mult (finiteAcousticGeneratorFlux Ω C.2.1 j) (lift (ux j - vx j))) =
      lift r := by
  intro r
  have he :
      act C.1 ut + ∑ j, act (finiteAcousticGeneratorFlux Ω C.2.1 j) (ux j) = act C.2.2.1 u + C.2.2.2 := by
    ext x i
    exact congrFun (hu x) i
  have hel := congrArg (fun f : C(X, Vec) => lift f) he
  simp only [map_add, map_sum, shiftedAcousticArrayToL2_continuousMatrixAction,
    finiteAcousticSectionMultiplier] at hel
  simp only [r, map_add, map_sub, map_sum, shiftedAcousticArrayToL2_continuousMatrixAction,
    finiteAcousticSectionMultiplier, Finset.sum_sub_distrib]
  rw [← hel]
  abel

private theorem coefficient_operators {a b J : ℝ}
    {F : FiniteAcousticPoint → GeneratorCoefficients} (hF : ContDiff ℝ 1 F)
    {p pt : ℝ → C(X, FiniteAcousticPoint)} {px : Letter → ℝ → C(X, FiniteAcousticPoint)}
    {m : ℝ → C(X, Mat)} {s : Letter → ℝ → C(X, Mat)}
    (hp : ContinuousOn p (Icc a b))
    (hpt : ∀ t ∈ Ioo a b, HasDerivAt p (pt t) t)
    (hpx : ∀ t ∈ Icc a b, ∀ j,
      HasDerivAt (fun r => (p t).comp (flow J j r)) (px j t) 0)
    (hptc : ContinuousOn pt (Icc a b)) (hpxc : ∀ j, ContinuousOn (px j) (Icc a b))
    (hm : ∀ t ∈ Icc a b, ∀ x, (F (p t x)).1 = m t x)
    (hs : ∀ t ∈ Icc a b, ∀ j x, (F (p t x)).2.1 j = s j t x) :
    ∃ (A A' : ℝ → H →L[ℝ] H) (S S' : Letter → ℝ → H →L[ℝ] H) (M N : ℝ),
      (∀ t ∈ Icc a b, A t = mult (m t)) ∧
      (∀ t ∈ Icc a b, ∀ j, S j t = mult (s j t)) ∧
      ContinuousOn A (Icc a b) ∧
      (∀ t ∈ Ioo a b, HasDerivAt A (A' t) t) ∧
      (∀ t ∈ Icc a b, ∀ j, HasShiftedCoefficientDeriv J j
        (S j t) (S' j t)) ∧
      0 ≤ M ∧ 0 ≤ N ∧ (∀ t ∈ Icc a b, ‖A' t‖ ≤ M) ∧
      (∀ t ∈ Icc a b, ∀ j, ‖S' j t‖ ≤ N) := by
  let I := Icc a b
  let f₀ (q : FiniteAcousticPoint) := (F q).1
  let fₓ (j : Letter) (q : FiniteAcousticPoint) := (F q).2.1 j
  have hf₀ : ContDiff ℝ 1 f₀ := hF.fst
  have hfₓ (j : Letter) : ContDiff ℝ 1 (fₓ j) := (contDiff_pi.mp hF.snd.fst) j
  let A (t : ℝ) := mult ((⟨f₀, hf₀.continuous⟩ : C(FiniteAcousticPoint, Mat)).comp (p t))
  let S (j : Letter) (t : ℝ) :=
    mult ((⟨fₓ j, (hfₓ j).continuous⟩ : C(FiniteAcousticPoint, Mat)).comp (p t))
  have hA (t : ℝ) (ht : t ∈ I) : A t = mult (m t) := by
    apply congrArg (continuousMatrixMultiplier (ν := outerTransverseMeasure))
    ext x : 1
    exact hm t ht x
  have hS (t : ℝ) (ht : t ∈ I) (j : Letter) : S j t = mult (s j t) := by
    apply congrArg (continuousMatrixMultiplier (ν := outerTransverseMeasure))
    ext x : 1
    exact hs t ht j x
  let A' (t : ℝ) := mult (continuousMapPointwiseApply
    ((⟨fderiv ℝ f₀, hf₀.continuous_fderiv one_ne_zero⟩ :
      C(FiniteAcousticPoint, FiniteAcousticPoint →L[ℝ] Mat)).comp (p t)) (pt t))
  let S' (j : Letter) (t : ℝ) := mult (continuousMapPointwiseApply
    ((⟨fderiv ℝ (fₓ j), (hfₓ j).continuous_fderiv one_ne_zero⟩ :
      C(FiniteAcousticPoint, FiniteAcousticPoint →L[ℝ] Mat)).comp (p t)) (px j t))
  have hAc : ContinuousOn A I := (continuousMatrixMultiplier (ν := outerTransverseMeasure)).continuous
    |>.comp_continuousOn ((ContinuousMap.continuous_postcomp _).comp_continuousOn hp)
  have hAd (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt A (A' t) t :=
    hasDerivAt_continuous_matrix_multiplier (postcomp_derivative hf₀
      (hpt t ht))
  have hSd (t : ℝ) (ht : t ∈ I) (j : Letter) :
      HasShiftedCoefficientDeriv J j (S j t) (S' j t) := by
    apply coefficient_flow_derivative (hfₓ j)
    exact hpx t ht j
  have hA'c : ContinuousOn A' I := (continuousMatrixMultiplier (ν := outerTransverseMeasure)).continuous
    |>.comp_continuousOn (postcomp_derivative_continuousOn hf₀ hp
      hptc)
  have hS'c (j : Letter) : ContinuousOn (S' j) I :=
    (continuousMatrixMultiplier (ν := outerTransverseMeasure)).continuous
    |>.comp_continuousOn (postcomp_derivative_continuousOn (hfₓ j) hp
      (hpxc j))
  obtain ⟨M, hM, hAb⟩ := continuousOn_norm_bounded hA'c
  have hfam : ∀ j, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ I, ‖S' j t‖ ≤ M :=
    fun j => continuousOn_norm_bounded (hS'c j)
  choose N hN hSb using hfam
  let N₀ := ∑ j, N j
  have hN₀ : 0 ≤ N₀ := Finset.sum_nonneg fun j _ => hN j
  have hSb₀ (t : ℝ) (ht : t ∈ I) (j : Letter) : ‖S' j t‖ ≤ N₀ :=
    (hSb j t ht).trans (Finset.single_le_sum (fun k _ => hN k) (Finset.mem_univ j))
  exact ⟨A, A', S, S', M, N₀, hA, hS, hAc, hAd, hSd, hM, hN₀, hAb, hSb₀⟩

private theorem extend_actual_coefficients (mode : FiniteGraphNormalization)
    {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ : ℝ) {a b : ℝ}
    {p q : ℝ → C(X, FiniteAcousticPoint)}
    (hu : ContinuousOn p (Icc a b)) (hv : ContinuousOn q (Icc a b))
    (hpu : ∀ t ∈ Icc a b, ∀ x, p t x ∈ finiteAcousticPointDomain mode ε α ℓ γ)
    (hpv : ∀ t ∈ Icc a b, ∀ x, q t x ∈ finiteAcousticPointDomain mode ε α ℓ γ) :
    ∃ F : FiniteAcousticPoint → Coefficients, ContDiff ℝ 1 F ∧
      (∀ t ∈ Icc a b, ∀ x,
        let C := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ (p t)
        F (p t x) = (C.1 x, fun j => C.2.1 j x, C.2.2.1 x, C.2.2.2 x)) ∧
      (∀ t ∈ Icc a b, ∀ x,
        let C := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ (q t)
        F (q t x) = (C.1 x, fun j => C.2.1 j x, C.2.2.1 x, C.2.2.2 x)) := by
  let I := Icc a b
  let U := finiteAcousticPointDomain mode ε α ℓ γ
  let p₀ (y : I × X) : FiniteAcousticPoint := p y.1 y.2
  let q₀ (y : I × X) : FiniteAcousticPoint := q y.1 y.2
  let K : Set FiniteAcousticPoint := range p₀ ∪ range q₀
  have hK : IsCompact K := (isCompact_range (continuous_section_eval hu)).union
    (isCompact_range (continuous_section_eval hv))
  have hKU : K ⊆ U := by
    rintro _ (⟨⟨t,x⟩, rfl⟩ | ⟨⟨t,x⟩, rfl⟩)
    · exact hpu t t.property x
    · exact hpv t t.property x
  obtain ⟨V, _, hKV, F, hF, hFV⟩ := exists_smooth_eqOn_open_near_compact
    (isOpen_finiteAcousticPointDomain mode hε α ℓ γ) hK hKU
    (contDiffOn_finiteAcousticPointCoefficients mode hε α ℓ δ γ)
  let C₁ (t : ℝ) := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ (p t)
  let C₂ (t : ℝ) := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ (q t)
  have hFu (t : ℝ) (ht : t ∈ I) (x : X) :
      F (p t x) = ((C₁ t).1 x, fun j => (C₁ t).2.1 j x, (C₁ t).2.2.1 x, (C₁ t).2.2.2 x) :=
    by
      have hk : p t x ∈ K := Or.inl (mem_range_self (f := p₀) (⟨t, ht⟩, x))
      have hvalue := hFV (hKV hk)
      rw [hvalue]
      exact (finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ (p t) (hpu t ht) x).symm
  have hFv (t : ℝ) (ht : t ∈ I) (x : X) :
      F (q t x) = ((C₂ t).1 x, fun j => (C₂ t).2.1 j x, (C₂ t).2.2.1 x, (C₂ t).2.2.2 x) :=
    by
      have hk : q t x ∈ K := Or.inr (mem_range_self (f := q₀) (⟨t, ht⟩, x))
      have hvalue := hFV (hKV hk)
      rw [hvalue]
      exact (finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ (q t) (hpv t ht) x).symm
  exact ⟨F, hF.of_le (by simp), hFu, hFv⟩

/-- Two admissible pointwise finite acoustic solutions with equal initial
sections agree throughout their common compact interval. The background has
continuous first derivatives in time and along the transverse flows. The
solution hypotheses use the zeroth and first words of the Cauchy regularity
class. Only the mass of the first solution enters the energy. -/
theorem finite_acoustic_nonlinear_eqOn_of_same_initial
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ : ℝ) (Ω : ℝ × ℝ)
    {a b J c : ℝ} (hab : a ≤ b) (hc : 0 < c)
    {B : ℝ → C(X, FiniteAcousticBackground)} (hB : ContDiff ℝ 1 B)
    {Bx : Letter → ℝ → C(X, FiniteAcousticBackground)}
    (hBxc : ∀ j, ContinuousOn (Bx j) (Icc a b))
    (hBx : ∀ t ∈ Icc a b, ∀ j, HasDerivAt (fun s => (B t).comp (flow J j s)) (Bx j t) 0)
    {u v ut vt : ℝ → C(X, Vec)} {ux vx : Letter → ℝ → C(X, Vec)}
    (hutc : ContinuousOn ut (Icc a b)) (hvtc : ContinuousOn vt (Icc a b))
    (huxc : ∀ j, ContinuousOn (ux j) (Icc a b))
    (hvxc : ∀ j, ContinuousOn (vx j) (Icc a b))
    (hut : ∀ t ∈ Icc a b, HasDerivWithinAt u (ut t) (Icc a b) t)
    (hvt : ∀ t ∈ Icc a b, HasDerivWithinAt v (vt t) (Icc a b) t)
    (hux : ∀ t ∈ Icc a b, ∀ j, HasDerivAt (fun s => (u t).comp (flow J j s)) (ux j t) 0)
    (hvx : ∀ t ∈ Icc a b, ∀ j, HasDerivAt (fun s => (v t).comp (flow J j s)) (vx j t) 0)
    (hpu : ∀ t ∈ Icc a b, ∀ x, (B t x, u t x) ∈ finiteAcousticPointDomain mode ε α ℓ γ)
    (hpv : ∀ t ∈ Icc a b, ∀ x, (B t x, v t x) ∈ finiteAcousticPointDomain mode ε α ℓ γ)
    (hm : ∀ t ∈ Icc a b, ∀ x z,
      let C := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B t).prodMk (u t))
      c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of (C.1 x) *ᵥ z))
    (heu : ∀ t ∈ Icc a b, ∀ x,
      let C := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B t).prodMk (u t))
      Matrix.of (C.1 x) *ᵥ ut t x +
        (∑ j, Matrix.of (C.2.1 j x) *ᵥ finiteAcousticClockDirections Ω (fun i => ux i t x) j) =
          Matrix.of (C.2.2.1 x) *ᵥ u t x + C.2.2.2 x)
    (hev : ∀ t ∈ Icc a b, ∀ x,
      let C := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B t).prodMk (v t))
      Matrix.of (C.1 x) *ᵥ vt t x +
        (∑ j, Matrix.of (C.2.1 j x) *ᵥ finiteAcousticClockDirections Ω (fun i => vx i t x) j) =
          Matrix.of (C.2.2.1 x) *ᵥ v t x + C.2.2.2 x)
    (hinit : u a = v a) : EqOn u v (Icc a b) := by
  let I := Icc a b
  let P (w : ℝ → C(X, Vec)) (t : ℝ) := (B t).prodMk (w t)
  let C (w : ℝ → C(X, Vec)) (t : ℝ) :=
    finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ (P w t)
  have hu : ContinuousOn u I := fun t ht => (hut t ht).continuousWithinAt
  have hv : ContinuousOn v I := fun t ht => (hvt t ht).continuousWithinAt
  have hPc (w : ℝ → C(X, Vec)) (hw : ContinuousOn w I) : ContinuousOn (P w) I :=
    section_pair_continuousOn hB.continuous.continuousOn hw
  obtain ⟨F₀, hF₀, hFu₀, hFv₀⟩ := extend_actual_coefficients mode hε α ℓ δ γ
    (hPc u hu) (hPc v hv) hpu hpv
  let F := expandAcousticPointCoefficients Ω ∘ F₀
  have hF : ContDiff ℝ 1 F := (contDiff_expandAcousticPointCoefficients Ω).comp hF₀
  have hFu (t : ℝ) (ht : t ∈ I) (x : X) :
      F (P u t x) = ((C u t).1 x, fun j => finiteAcousticGeneratorFlux Ω (C u t).2.1 j x,
        (C u t).2.2.1 x, (C u t).2.2.2 x) := by
    change expandAcousticPointCoefficients Ω (F₀ (P u t x)) = _
    rw [hFu₀ t ht x]
    exact expandAcousticPointCoefficients_readback Ω (C u t) x
  have hFv (t : ℝ) (ht : t ∈ I) (x : X) :
      F (P v t x) = ((C v t).1 x, fun j => finiteAcousticGeneratorFlux Ω (C v t).2.1 j x,
        (C v t).2.2.1 x, (C v t).2.2.2 x) := by
    change expandAcousticPointCoefficients Ω (F₀ (P v t x)) = _
    rw [hFv₀ t ht x]
    exact expandAcousticPointCoefficients_readback Ω (C v t) x
  let pt (t : ℝ) := (deriv B t).prodMk (ut t)
  let px (j : Letter) (t : ℝ) := (Bx j t).prodMk (ux j t)
  have hpt (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt (P u) (pt t) t :=
    section_pair_derivative (hB.differentiable one_ne_zero t).hasDerivAt
      ((hut t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  have hpx (t : ℝ) (ht : t ∈ I) (j : Letter) :
      HasDerivAt (fun s => (P u t).comp (flow J j s)) (px j t) 0 :=
    section_pair_derivative (hBx t ht j) (hux t ht j)
  obtain ⟨A, A', S, S', M, N₀, hA, hS, hAc, hAd, hSd, hM, hN₀, hAb, hSb₀⟩ :=
    coefficient_operators hF (hPc u hu) hpt hpx
      (section_pair_continuousOn (hB.continuous_deriv le_rfl).continuousOn hutc)
      (fun j => section_pair_continuousOn (hBxc j) (huxc j))
      (fun t ht x => congrArg Prod.fst (hFu t ht x))
      (fun t ht j x => congrArg (fun z : GeneratorCoefficients => z.2.1 j) (hFu t ht x))
  let r (t : ℝ) := act (C u t).2.2.1 (u t) + (C u t).2.2.2 -
    (act (C u t).1 (vt t) + ∑ j, act (finiteAcousticGeneratorFlux Ω (C u t).2.1 j) (vx j t))
  have hru (t : ℝ) (ht : t ∈ I) (x : X) :
      r t x = point_residual F ((B t x, u t x), vt t x, fun j => vx j t x) := by
    unfold point_residual
    rw [show (B t x, u t x) = P u t x from rfl, hFu t ht x]
    simp only [r, sub_apply, add_apply, sum_apply,
      acousticContinuousMatrixAction, ContinuousMap.coe_mk]
    rfl
  have hrv (t : ℝ) (ht : t ∈ I) (x : X) :
      point_residual F ((B t x, v t x), vt t x, fun j => vx j t x) = 0 := by
    unfold point_residual
    rw [show (B t x, v t x) = P v t x from rfl, hFv t ht x]
    have h := hev t ht x
    dsimp only at h
    rw [sum_physicalFlux_eq_generator Ω _ (fun i => vx i t x) x] at h
    exact sub_eq_zero.mpr h.symm
  obtain ⟨L, hL⟩ := residual_bound hF hB.continuous.continuousOn hu hv
    hvtc (fun j => hvxc j) hru hrv
  have hcoer (t : ℝ) (ht : t ∈ I) (z : H) : c * ‖z‖ ^ 2 ≤ inner ℝ z (A t z) := by
    rw [hA t ht]
    apply finiteAcousticSectionCoefficientsOfPoint_coercive mode hε α ℓ δ γ (P u t) (hpu t ht)
    intro x y
    rw [← congrArg Prod.fst (finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ
      (P u t) (hpu t ht) x)]
    exact hm t ht x y
  have hsym (t : ℝ) (ht : t ∈ I) :
      (A t : H →ₗ[ℝ] H).IsSymmetric ∧ ∀ j, (S j t : H →ₗ[ℝ] H).IsSymmetric := by
    have h := actual_section_symmetry mode hε α ℓ δ γ Ω (P u t) (hpu t ht)
    exact ⟨(hA t ht).symm ▸ h.1, fun j => (hS t ht j).symm ▸ h.2 j⟩
  let w (t : ℝ) := lift (u t - v t)
  have hw : ContinuousOn w I := shiftedAcousticArrayToL2.continuous.comp_continuousOn (hu.sub hv)
  have hwd (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt w (lift (ut t - vt t)) t :=
    shiftedAcousticArrayToL2.hasFDerivAt.comp_hasDerivAt t
      (((hut t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).sub
        ((hvt t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)))
  have hwdx (t : ℝ) (ht : t ∈ I) (j : Letter) :
      HasShiftedAcousticTangentialDeriv J j (w t) (lift (ux j t - vx j t)) := by
    apply strong_flow_derivative
    exact (hux t ht j).sub (hvx t ht j)
  have he (t : ℝ) (ht : t ∈ I) :
      A t (lift (ut t - vt t)) + (∑ j, S j t (lift (ux j t - vx j t))) =
        lift (r t) := by
    simp only [hA t ht, hS t ht]
    apply actual_pointwise_equation_difference (C := C u t) Ω
    intro x
    have h := heu t ht x
    dsimp only at h
    rw [sum_physicalFlux_eq_generator Ω _ (fun i => ux i t x) x] at h
    exact h
  have hz := shifted_acoustic_difference_eq_zero_on_Icc hab hc hM hN₀ hw hAc hwd hAd hcoer
    (fun t ht => (hsym t (Ioo_subset_Icc_self ht)).1)
    (fun t ht => (hsym t (Ioo_subset_Icc_self ht)).2)
    (fun t ht => hSd t (Ioo_subset_Icc_self ht))
    (fun t ht => hwdx t (Ioo_subset_Icc_self ht))
    (fun t ht => he t (Ioo_subset_Icc_self ht))
    (fun t ht => hAb t (Ioo_subset_Icc_self ht))
    (fun t ht => hSb₀ t (Ioo_subset_Icc_self ht))
    (fun t ht => hL t (Ioo_subset_Icc_self ht))
    (show w a = 0 by simp only [w, hinit, sub_self, map_zero])
  intro t ht
  apply sub_eq_zero.mp
  apply shiftedAcousticArrayToL2_injective
  rw [map_zero]
  exact hz ht

end NLW
