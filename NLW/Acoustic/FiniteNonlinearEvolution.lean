module

public import NLW.Acoustic.FiniteNonlinearCompactness
public import NLW.Acoustic.ShiftedGalerkinMassError
public import NLW.Acoustic.FiniteTrialEmbedding
import all NLW.Acoustic.FiniteNonlinearLifespan
import all NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.ShiftedOuterSobolevLimit
import all NLW.Angular.RoundSlowProjectedLifespan

/-! # The unprojected evolution of the nonlinear acoustic Galerkin limit -/

public section

namespace NLW

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace Matrix NNReal Topology

local notation "X" => OuterTorus × UnitSphere
local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "D" => shiftedAcousticTrialTangentialDeriv

local instance : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The ambient coefficient multiplier on the normalized torus–sphere
section. -/
noncomputable def finiteAcousticSectionMultiplier :
    C(X, Fin 6 → Fin 6 → ℝ) →L[ℝ] (H →L[ℝ] H) :=
  continuousMatrixMultiplier (ν := outerTransverseMeasure)

/-- The ambient normal mass of the completed equation. -/
noncomputable def finiteAcousticEvolutionMass (C : FiniteAcousticSectionCoefficients) :
    H →L[ℝ] H :=
  finiteAcousticSectionMultiplier C.1

/-- The right-hand side of the normal equation after moving the actual
tangential fluxes to the right. -/
noncomputable def finiteAcousticEvolutionSource
    (C : FiniteAcousticSectionCoefficients) (u : H) (d : Fin 4 → H) : H :=
  finiteAcousticSectionMultiplier C.2.2.1 u + shiftedAcousticArrayToL2 C.2.2.2 -
    ∑ j, finiteAcousticSectionMultiplier (C.2.1 j) (d j)

/-- The section equation expressed with the four actual graph fluxes. -/
def FiniteAcousticSectionEvolution (C : FiniteAcousticSectionCoefficients)
    (u v : H) (d : Fin 4 → H) : Prop :=
  finiteAcousticEvolutionMass C v +
      ∑ j, finiteAcousticSectionMultiplier (C.2.1 j) (d j) =
    finiteAcousticSectionMultiplier C.2.2.1 u + shiftedAcousticArrayToL2 C.2.2.2

private theorem tendstoUniformlyOn_variable_clm_apply
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] {I : Set ℝ} (hI : IsCompact I)
    {A : ℕ → ℝ → E →L[ℝ] F} {M : ℝ → E →L[ℝ] F}
    {x : ℕ → ℝ → E} {u : ℝ → E}
    (hMc : ContinuousOn M I) (huc : ContinuousOn u I)
    (hA : TendstoUniformlyOn A M atTop I) (hx : TendstoUniformlyOn x u atTop I) :
    TendstoUniformlyOn (fun n t => A n t (x n t)) (fun t => M t (u t)) atTop I := by
  obtain ⟨B, hB⟩ := hI.exists_bound_of_continuousOn hMc
  obtain ⟨R, hR⟩ := hI.exists_bound_of_continuousOn huc
  let B₀ := max B 0 + 1
  let R₀ := max R 0 + 1
  have hB₀ : 0 < B₀ := by dsimp [B₀]; positivity
  have hR₀ : 0 < R₀ := by dsimp [R₀]; positivity
  rw [Metric.tendstoUniformlyOn_iff] at hA hx ⊢
  intro ε hε
  let d₁ := min 1 (ε / 2 / R₀)
  let d₂ := ε / 2 / B₀
  have hd₁ : 0 < d₁ := lt_min zero_lt_one (div_pos (half_pos hε) hR₀)
  have hd₂ : 0 < d₂ := div_pos (half_pos hε) hB₀
  filter_upwards [hA d₁ hd₁, hx d₂ hd₂] with n hn hm t ht
  have hAM : ‖A n t - M t‖ < d₁ := by
    simpa only [dist_comm (M t), dist_eq_norm] using hn t ht
  have hxn : ‖u t - x n t‖ < d₂ := by simpa only [dist_eq_norm] using hm t ht
  have hAM' : ‖A n t‖ ≤ B₀ := by
    calc
      _ ≤ ‖M t‖ + ‖A n t - M t‖ := by
        nth_rw 1 [show A n t = M t + (A n t - M t) by abel]
        exact norm_add_le _ _
      _ ≤ B₀ := add_le_add ((hB t ht).trans (le_max_left _ _))
        (hAM.le.trans (min_le_left _ _))
  have huR : ‖u t‖ ≤ R₀ := (hR t ht).trans
    ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
  have hfirst : ‖(M t - A n t) (u t)‖ < ε / 2 := by
    have hlt : ‖M t - A n t‖ < ε / 2 / R₀ := by
      rw [norm_sub_rev]
      exact hAM.trans_le (min_le_right _ _)
    calc
      _ ≤ ‖M t - A n t‖ * R₀ :=
        ((M t - A n t).le_opNorm _).trans (mul_le_mul_of_nonneg_left huR
          (M t - A n t).opNorm_nonneg)
      _ < (ε / 2 / R₀) * R₀ := mul_lt_mul_of_pos_right hlt hR₀
      _ = _ := div_mul_cancel₀ _ hR₀.ne'
  have hsecond : ‖A n t (u t - x n t)‖ < ε / 2 := by
    calc
      _ ≤ B₀ * ‖u t - x n t‖ := (A n t).le_of_opNorm_le hAM' _
      _ < B₀ * d₂ := mul_lt_mul_of_pos_left hxn hB₀
      _ = _ := by dsimp [d₂]; rw [mul_comm, div_mul_cancel₀ _ hB₀.ne']
  rw [dist_eq_norm, show M t (u t) - A n t (x n t) =
    (M t - A n t) (u t) + A n t (u t - x n t) by rw [sub_apply, map_sub]; abel]
  exact (norm_add_le _ _).trans_lt ((add_lt_add hfirst hsecond).trans_eq (add_halves ε))

private theorem exists_uniform_bound_of_uniform_operator_limit
    {I : Set ℝ} (hI : IsCompact I) {A : ℕ → ℝ → H →L[ℝ] H} {M : ℝ → H →L[ℝ] H}
    (hM : ContinuousOn M I) (hA : TendstoUniformlyOn A M atTop I) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ t ∈ I, ‖A n t‖ ≤ K := by
  obtain ⟨B, hB⟩ := hI.exists_bound_of_continuousOn hM
  refine ⟨max B 0 + 1, by positivity, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hA 1 zero_lt_one] with n hn t ht
  have hAM : ‖A n t - M t‖ ≤ 1 := by
    simpa only [dist_comm (M t), dist_eq_norm] using (hn t ht).le
  calc
    _ ≤ ‖M t‖ + ‖A n t - M t‖ := by
      nth_rw 1 [show A n t = M t + (A n t - M t) by abel]
      exact norm_add_le _ _
    _ ≤ _ := add_le_add ((hB t ht).trans (le_max_left _ _)) hAM

/-- A continuous, uniformly coercive normal operator has a unique continuous
solution for any continuous section right-hand side, with the uniform
inverse bound. -/
theorem exists_finiteAcoustic_coercive_normal_solution {a b c : ℝ} (hc : 0 < c)
    {M : ℝ → H →L[ℝ] H} {F : ℝ → H}
    (hMc : ContinuousOn M (Icc a b)) (hFc : ContinuousOn F (Icc a b))
    (hM : ∀ t ∈ Icc a b, ∀ z : H, c * ‖z‖ ^ 2 ≤ inner ℝ z (M t z)) :
    ∃ V : ℝ → H, ContinuousOn V (Icc a b) ∧
      ∀ t ∈ Icc a b, M t (V t) = F t ∧ ‖V t‖ ≤ c⁻¹ * ‖F t‖ := by
  classical
  have hex (t : ℝ) (ht : t ∈ Icc a b) := exists_bounded_inverse_of_shifted_mass_coercive
    (M t) hc (hM t ht)
  choose Q hQleft hQright hQnorm using hex
  let V (t : ℝ) := if ht : t ∈ Icc a b then Q t ht (F t) else 0
  have hsolve (t : ℝ) (ht : t ∈ Icc a b) : M t (V t) = F t := by
    rw [show V t = Q t ht (F t) from dite_eq_left ht]
    exact hQright t ht (F t)
  refine ⟨V, ?_, fun t ht => ⟨hsolve t ht, ?_⟩⟩
  · intro t ht
    let G (s : ℝ) := F s - M s (V t)
    have hcG : ContinuousWithinAt G (Icc a b) t :=
      (hFc t ht).sub ((hMc t ht).clm_apply continuousWithinAt_const)
    have hzero : G t = 0 := by rw [show G t = F t - M t (V t) from rfl, hsolve t ht, sub_self]
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [self_mem_nhdsWithin,
      Metric.tendsto_nhds.mp hcG (c * ε) (mul_pos hc hε)] with s hs hG
    have he : ‖G s‖ < c * ε := by simpa only [hzero, dist_zero_right] using hG
    have hle := mul_norm_le_of_mass_coercive (M s) (hM s hs) (V s - V t)
    rw [map_sub, hsolve s hs] at hle
    rw [dist_eq_norm]
    exact (mul_lt_mul_iff_right₀ hc).mp (hle.trans_lt he)
  · rw [show V t = Q t ht (F t) from dite_eq_left ht]
    exact (Q t ht).le_of_opNorm_le (hQnorm t ht) _

private theorem tendstoUniformlyOn_same {E : Type*} [PseudoMetricSpace E]
    (f : ℝ → E) (I : Set ℝ) : TendstoUniformlyOn (fun _ : ℕ => f) f atTop I :=
  Metric.tendstoUniformlyOn_iff.mpr fun _ h =>
    Eventually.of_forall fun _ t _ => by simpa only [dist_self] using h

private theorem finiteAcousticEvolutionSource_continuousOn
    {I : Set ℝ} {C : ℝ → FiniteAcousticSectionCoefficients} {U : ℝ → H}
    {W : Fin 4 → ℝ → H} (hC : ContinuousOn C I) (hU : ContinuousOn U I)
    (hW : ∀ j, ContinuousOn (W j) I) :
    ContinuousOn (fun t => finiteAcousticEvolutionSource (C t) (U t) (fun j => W j t)) I := by
  have hlow := finiteAcousticSectionMultiplier.continuous.comp_continuousOn hC.snd.snd.fst
  have hsource := shiftedAcousticArrayToL2.continuous.comp_continuousOn hC.snd.snd.snd
  have hflux (j : Fin 4) : ContinuousOn (fun t => finiteAcousticSectionMultiplier ((C t).2.1 j)) I :=
    finiteAcousticSectionMultiplier.continuous.comp_continuousOn
      ((continuous_apply j).comp_continuousOn hC.snd.fst)
  exact ((hlow.clm_apply hU).add hsource).sub
    (continuousOn_finsetSum _ fun j _ => (hflux j).clm_apply (hW j))

private theorem tendstoUniformlyOn_finiteAcousticEvolutionSource
    {I : Set ℝ} (hI : IsCompact I) {Cₙ : ℕ → ℝ → FiniteAcousticSectionCoefficients}
    {C : ℝ → FiniteAcousticSectionCoefficients} {u : ℕ → ℝ → H} {U : ℝ → H}
    {w : Fin 4 → ℕ → ℝ → H} {W : Fin 4 → ℝ → H}
    (hCc : ContinuousOn C I) (hUc : ContinuousOn U I) (hWc : ∀ j, ContinuousOn (W j) I)
    (hC : TendstoUniformlyOn Cₙ C atTop I)
    (hU : TendstoUniformlyOn u U atTop I) (hW : ∀ j, TendstoUniformlyOn (w j) (W j) atTop I) :
    TendstoUniformlyOn
      (fun n t => finiteAcousticEvolutionSource (Cₙ n t) (u n t) (fun j => w j n t))
      (fun t => finiteAcousticEvolutionSource (C t) (U t) (fun j => W j t)) atTop I := by
  let P := finiteAcousticSectionMultiplier
  let Q (c : FiniteAcousticSectionCoefficients) := P c.2.2.1
  let f (c : FiniteAcousticSectionCoefficients) := shiftedAcousticArrayToL2 c.2.2.2
  let A (j : Fin 4) (c : FiniteAcousticSectionCoefficients) := P (c.2.1 j)
  have hQ : UniformContinuous Q := P.uniformContinuous.comp
    (uniformContinuous_fst.comp (uniformContinuous_snd.comp uniformContinuous_snd))
  have hf : UniformContinuous f := shiftedAcousticArrayToL2.uniformContinuous.comp
    (uniformContinuous_snd.comp (uniformContinuous_snd.comp uniformContinuous_snd))
  have hA (j : Fin 4) : UniformContinuous (A j) := by
    let eval : (Fin 4 → C(X, Fin 6 → Fin 6 → ℝ)) →L[ℝ] C(X, Fin 6 → Fin 6 → ℝ) :=
      ContinuousLinearMap.proj j
    exact P.uniformContinuous.comp (eval.uniformContinuous.comp
      (uniformContinuous_fst.comp uniformContinuous_snd))
  have hQ' : TendstoUniformlyOn (fun n t => Q (Cₙ n t) (u n t))
      (fun t => Q (C t) (U t)) atTop I :=
    tendstoUniformlyOn_variable_clm_apply hI (hQ.continuous.comp_continuousOn hCc)
      hUc (hQ.comp_tendstoUniformlyOn hC) hU
  have hf' : TendstoUniformlyOn (fun n t => f (Cₙ n t)) (fun t => f (C t)) atTop I :=
    hf.comp_tendstoUniformlyOn hC
  have hS (j : Fin 4) :
      TendstoUniformlyOn (fun n t => A j (Cₙ n t) (w j n t)) (fun t => A j (C t) (W j t)) atTop I :=
    tendstoUniformlyOn_variable_clm_apply hI ((hA j).continuous.comp_continuousOn hCc)
      (hWc j) ((hA j).comp_tendstoUniformlyOn hC) (hW j)
  have hsum (s : Finset (Fin 4)) :
      TendstoUniformlyOn (fun n t => ∑ j ∈ s, A j (Cₙ n t) (w j n t))
        (fun t => ∑ j ∈ s, A j (C t) (W j t)) atTop I := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using tendstoUniformlyOn_same (fun _ => (0 : H)) I
    | insert j s hj ih =>
      simpa only [Finset.sum_insert hj] using tendstoUniformlyOn_pointwise_add (hS j) ih
  simpa only [finiteAcousticEvolutionSource, Q, f, A, P, sub_eq_add_neg] using
    tendstoUniformlyOn_pointwise_add (tendstoUniformlyOn_pointwise_add hQ' hf')
      (tendstoUniformlyOn_pointwise_neg (hsum Finset.univ))

/-- With convergent coefficient sections and tangential words, the actual
projected equation gives a strongly convergent normal velocity on the
whole closed interval. The normal derivative of the limit solves the
unprojected completed equation, including the endpoint equations. -/
theorem exists_finiteAcousticEvolution_normal_of_projected
    {a b c J : ℝ} (_hab : a ≤ b) (hc : 0 < c) (Ω : ℝ × ℝ)
    {degree : ℕ → ℕ} (hdeg : Tendsto degree atTop atTop)
    (Cₙ : ℕ → ℝ → FiniteAcousticSectionCoefficients) (C : ℝ → FiniteAcousticSectionCoefficients)
    (u v : (n : ℕ) → ℝ → shiftedAcousticTrial (degree n))
    (U : ℝ → H) (W : Fin 4 → ℝ → H)
    (hCc : ContinuousOn C (Icc a b))
    (hC : TendstoUniformlyOn Cₙ C atTop (Icc a b))
    (hMₙ : ∀ n t, t ∈ Icc a b → ∀ z : H, c * ‖z‖ ^ 2 ≤
      inner ℝ z (finiteAcousticEvolutionMass (Cₙ n t) z))
    (hM : ∀ t ∈ Icc a b, ∀ z : H, c * ‖z‖ ^ 2 ≤
      inner ℝ z (finiteAcousticEvolutionMass (C t) z))
    (hvc : ∀ n, ContinuousOn (v n) (Icc a b))
    (hdu : ∀ n t, t ∈ Icc a b → HasDerivAt (u n) (v n t) t)
    (he : ∀ n t, t ∈ Icc a b → FiniteAcousticProjectedEquation (degree n) J Ω (Cₙ n t) (u n t) (v n t))
    (hU : TendstoUniformlyOn (fun n t => (u n t : H)) U atTop (Icc a b))
    (hW : ∀ j, TendstoUniformlyOn (fun n t =>
      (finiteAcousticTrialFluxDeriv Ω (degree n) J j (u n t) : H)) (W j) atTop (Icc a b)) :
    ∃ V : ℝ → H, ContinuousOn V (Icc a b) ∧
      TendstoUniformlyOn (fun n t => (v n t : H)) V atTop (Icc a b) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt U (V t) (Icc a b) t ∧
        FiniteAcousticSectionEvolution (C t) (U t) (V t) (fun j => W j t)) ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, U t = U s + ∫ x in s..t, V x := by
  let I := Icc a b
  let S := fun n => shiftedAcousticTrial (degree n)
  let Mₙ (n : ℕ) (t : ℝ) := finiteAcousticEvolutionMass (Cₙ n t)
  let M (t : ℝ) := finiteAcousticEvolutionMass (C t)
  let Fₙ (n : ℕ) (t : ℝ) := finiteAcousticEvolutionSource (Cₙ n t) (u n t : H)
    (fun j => (finiteAcousticTrialFluxDeriv Ω (degree n) J j (u n t) : H))
  let F (t : ℝ) := finiteAcousticEvolutionSource (C t) (U t) (fun j => W j t)
  have hucont (n : ℕ) : ContinuousOn (u n) I := HasDerivAt.continuousOn (hdu n)
  have hUc : ContinuousOn U I := hU.continuousOn (Eventually.of_forall fun n =>
    (S n).subtypeL.continuous.comp_continuousOn (hucont n)).frequently
  have hWc (j : Fin 4) : ContinuousOn (W j) I :=
    (hW j).continuousOn (Eventually.of_forall fun n =>
      ((S n).subtypeL.comp (finiteAcousticTrialFluxDeriv Ω (degree n) J j)).continuous.comp_continuousOn
        (hucont n)).frequently
  have hMc : ContinuousOn M I := finiteAcousticSectionMultiplier.continuous.comp_continuousOn hCc.fst
  have hMu : UniformContinuous finiteAcousticEvolutionMass :=
    finiteAcousticSectionMultiplier.uniformContinuous.comp uniformContinuous_fst
  have hA : TendstoUniformlyOn Mₙ M atTop I := hMu.comp_tendstoUniformlyOn hC
  have hFc : ContinuousOn F I := finiteAcousticEvolutionSource_continuousOn hCc hUc hWc
  have hF : TendstoUniformlyOn Fₙ F atTop I :=
    tendstoUniformlyOn_finiteAcousticEvolutionSource isCompact_Icc hCc hUc hWc hC hU hW
  have hvsolve (n : ℕ) (t : ℝ) (ht : t ∈ I) :
      (S n).orthogonalProjectionOnto (Mₙ n t (v n t)) = (S n).orthogonalProjectionOnto (Fₙ n t) := by
    have hh := he n t ht
    unfold FiniteAcousticProjectedEquation at hh
    unfold Mₙ Fₙ finiteAcousticEvolutionMass finiteAcousticEvolutionSource finiteAcousticSectionMultiplier
    exact (eq_sub_of_add_eq (by simpa only [map_add] using hh)).trans (map_sub _ _ _).symm
  obtain ⟨V, hVc, hVsolve⟩ := exists_finiteAcoustic_coercive_normal_solution hc hMc hFc hM
  have hmv : TendstoUniformlyOn (fun n t => Mₙ n t (V t)) (fun t => M t (V t)) atTop I :=
    tendstoUniformlyOn_variable_clm_apply isCompact_Icc hMc hVc hA (tendstoUniformlyOn_same V I)
  have hdiff : TendstoUniformlyOn (fun n t => (Mₙ n t - M t) (V t)) (fun _ => 0) atTop I := by
    simpa only [← sub_eq_add_neg, sub_self, sub_apply] using
      tendstoUniformlyOn_pointwise_add hmv (tendstoUniformlyOn_same (fun t => -(M t (V t))) I)
  have htail : TendstoUniformlyOn (fun n t => V t - ((S n).orthogonalProjectionOnto (V t) : H))
      (fun _ => 0) atTop I := by
    simpa only [S, Submodule.starProjection_apply] using
      tendstoUniformlyOn_shiftedAcousticProjection_of_continuousOn isCompact_Icc hVc hdeg
  obtain ⟨K, hK, hbound⟩ := exists_uniform_bound_of_uniform_operator_limit isCompact_Icc hMc hA
  have hv : TendstoUniformlyOn (fun n t => (v n t : H)) V atTop I :=
    tendstoUniformlyOn_graphGalerkin_normal S Mₙ M v V Fₙ F hc hK
      (fun n t ht z => hMₙ n t ht z) hbound hvsolve (fun t ht => (hVsolve t ht).1) hF hdiff htail
  have hvc' (n : ℕ) : ContinuousOn (fun t => (v n t : H)) I :=
    (S n).subtypeL.continuous.comp_continuousOn (hvc n)
  have huid (s : ℝ) (hs : s ∈ I) (t : ℝ) (ht : t ∈ I) :
      U t = U s + ∫ r in s..t, V r := by
    have hsub : Icc (min s t) (max s t) ⊆ I := by
      intro x hx
      exact ⟨(le_min hs.1 ht.1).trans hx.1, hx.2.trans (max_le hs.2 ht.2)⟩
    have hconv : Tendsto (fun n => ∫ r in s..t, (v n r : H)) atTop (𝓝 (∫ r in s..t, V r)) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      let d := ε / (|t - s| + 1)
      have hd : 0 < d := div_pos hε (by positivity)
      have hsub' : uIcc s t ⊆ I := hsub
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hv d hd] with n hn
      rw [dist_eq_norm, ← intervalIntegral.integral_sub
        ((hvc' n).mono hsub').intervalIntegrable (hVc.mono hsub').intervalIntegrable]
      calc
        _ ≤ d * |t - s| := intervalIntegral.norm_integral_le_of_norm_le_const fun r hr =>
          (by
            rw [← dist_eq_norm, dist_comm]
            exact (hn r (hsub' (uIoc_subset_uIcc hr))).le)
        _ < d * (|t - s| + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hd
        _ = ε := div_mul_cancel₀ _ (by positivity)
    have hgal (n : ℕ) : (u n t : H) = (u n s : H) + ∫ r in s..t, (v n r : H) := by
      have hsub' : uIcc s t ⊆ I := hsub
      have hder : ∀ r ∈ uIcc s t, HasDerivAt (fun x => (u n x : H)) (v n r : H) r :=
        fun r hr => (S n).subtypeL.hasFDerivAt.comp_hasDerivAt r (hdu n r (hsub' hr))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder ((hvc' n).mono hsub').intervalIntegrable]
      abel
    exact tendsto_nhds_unique (hU.tendsto_at ht)
      (((hU.tendsto_at hs).add hconv).congr (fun n => (hgal n).symm))
  refine ⟨V, hVc, hv, fun t ht => ⟨hasDerivWithinAt_of_shifted_normal_integral hVc huid ht, ?_⟩, huid⟩
  have hh := (hVsolve t ht).1
  exact eq_add_of_sub_eq hh.symm |>.symm

/-- The compactness limits of the actual nonlinear Galerkin trajectories
satisfy the completed unprojected evolution with the original Cauchy trace.
The normal derivative converges uniformly in time in section L². -/
theorem exists_finiteAcousticNonlinearEvolution_of_compactness
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ J : ℝ) (Ω : ℝ × ℝ)
    {B : ℝ → C(X, FiniteAcousticBackground)} (hB : ContDiff ℝ ∞ B)
    {a b c : ℝ} (hab : a ≤ b) (hc : 0 < c) {degree : ℕ → ℕ}
    (hdeg : Tendsto degree atTop atTop)
    (u : (n : ℕ) → ℝ → shiftedAcousticTrial (degree n)) (u₀ : H)
    (hinit : ∀ n, u n a = (shiftedAcousticTrial (degree n)).orthogonalProjectionOnto u₀)
    (hsol : ∀ n t, t ∈ Icc a b →
      HasDerivAt (u n) (finiteAcousticNonlinearField (degree n) mode hε α ℓ δ γ J Ω B (t, u n t)) t)
    (U : ℝ → H) (W : Fin 4 → ℝ → H) (G : ℝ → C(X, Fin 6 → ℝ))
    (hU : TendstoUniformlyOn (fun n t => (u n t : H)) U atTop (Icc a b))
    (hW : ∀ j, TendstoUniformlyOn (fun n t =>
      (finiteAcousticTrialFluxDeriv Ω (degree n) J j (u n t) : H)) (W j) atTop (Icc a b))
    (hG : TendstoUniformlyOn (fun n t => shiftedAcousticTrialArrayLift (degree n) (u n t))
      G atTop (Icc a b))
    {K : Set FiniteAcousticPoint} (hK : IsCompact K)
    (hKU : K ⊆ finiteAcousticPointDomain mode ε α ℓ γ)
    (hPoint : ∀ n t, t ∈ Icc a b → ∀ x, finiteAcousticTrialPoint (degree n) B (t, u n t) x ∈ K)
    (hMass : ∀ p ∈ K, ∀ z : Fin 6 → ℝ, c * (∑ i, z i ^ 2) ≤
      dotProduct z ((Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1).mulVec z)) :
    let C (t : ℝ) := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B t).prodMk (G t))
    let v (n : ℕ) (t : ℝ) := finiteAcousticNonlinearField (degree n) mode hε α ℓ δ γ J Ω B (t, u n t)
    U a = u₀ ∧ ContinuousOn C (Icc a b) ∧
    ∃ V : ℝ → H, ContinuousOn V (Icc a b) ∧
      TendstoUniformlyOn (fun n t => (v n t : H)) V atTop (Icc a b) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt U (V t) (Icc a b) t ∧
        FiniteAcousticSectionEvolution (C t) (U t) (V t) (fun j => W j t)) ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, U t = U s + ∫ x in s..t, V x := by
  intro C v
  let I := Icc a b
  let Cₙ (n : ℕ) (t : ℝ) := finiteAcousticTrialCoefficients (degree n) mode hε α ℓ δ γ B (t, u n t)
  have ha : a ∈ I := ⟨le_rfl, hab⟩
  have htrace : U a = u₀ := by
    apply tendsto_nhds_unique (hU.tendsto_at ha)
    have hlim := (tendsto_shiftedAcousticTrial_starProjection u₀).comp hdeg
    refine hlim.congr ?_
    intro n
    rw [hinit n, ← Submodule.starProjection_apply]
    rfl
  obtain ⟨hPoint', hC⟩ := tendstoUniformlyOn_finiteAcousticTrialCoefficients mode hε α ℓ δ γ
    B u G hG hK hKU hPoint
  have hpₙ (n : ℕ) (t : ℝ) (ht : t ∈ I) :
      (t, u n t) ∈ finiteAcousticTrialDomain (degree n) mode ε α ℓ γ B := by
    unfold finiteAcousticTrialDomain
    exact fun x => hKU (hPoint n t ht x)
  have htube (n : ℕ) (t : ℝ) (ht : t ∈ I) :
      (t, u n t) ∈ finiteAcousticPositiveTube (degree n) mode hε α ℓ δ γ B :=
    mem_finiteAcousticPositiveTube_of_pointwise (degree n) mode hε α ℓ δ γ (hpₙ n t ht) hc
      (fun x => hMass _ (hPoint n t ht x))
  have hp (t : ℝ) (ht : t ∈ I) (x : X) :
      ((B t).prodMk (G t)) x ∈ finiteAcousticPointDomain mode ε α ℓ γ := hKU (hPoint' t ht x)
  have hCnc (n : ℕ) : ContinuousOn (Cₙ n) I := by
    intro t ht
    have hf := (contDiffAt_finiteAcousticTrialCoefficients (degree n) mode hε α ℓ δ γ hB
      (hpₙ n t ht)).continuousAt
    have hpair : ContinuousAt (fun r => (r, u n r)) t :=
      (HasDerivAt.prodMk (hasDerivAt_id t) (hsol n t ht)).continuousAt
    exact (hf.comp (f := fun r => (r, u n r)) hpair).continuousWithinAt
  have hCc : ContinuousOn C I := hC.continuousOn (Eventually.of_forall hCnc).frequently
  have hcoerₙ (n : ℕ) (t : ℝ) (ht : t ∈ I) (z : H) :
      c * ‖z‖ ^ 2 ≤ inner ℝ z (finiteAcousticEvolutionMass (Cₙ n t) z) :=
    finiteAcousticTrialMass_coercive (degree n) mode hε α ℓ δ γ B (hpₙ n t ht)
      (fun x => hMass _ (hPoint n t ht x)) z
  have hcoer (t : ℝ) (ht : t ∈ I) (z : H) :
      c * ‖z‖ ^ 2 ≤ inner ℝ z (finiteAcousticEvolutionMass (C t) z) :=
    finiteAcousticSectionCoefficientsOfPoint_coercive mode hε α ℓ δ γ _ (hp t ht)
      (fun x => hMass _ (hPoint' t ht x)) z
  have hvc (n : ℕ) : ContinuousOn (v n) I := by
    intro t ht
    have hf := (contDiffAt_finiteAcousticNonlinearField (degree n) mode hε α ℓ δ γ J Ω hB
      (htube n t ht)).continuousAt
    have hpair : ContinuousAt (fun r => (r, u n r)) t :=
      (HasDerivAt.prodMk (hasDerivAt_id t) (hsol n t ht)).continuousAt
    exact (hf.comp (f := fun r => (r, u n r)) hpair).continuousWithinAt
  have heq (n : ℕ) (t : ℝ) (ht : t ∈ I) :
      FiniteAcousticProjectedEquation (degree n) J Ω (Cₙ n t) (u n t) (v n t) :=
    finiteAcousticNonlinearField_projected (degree n) mode hε α ℓ δ γ J Ω (htube n t ht)
  exact ⟨htrace, hCc, exists_finiteAcousticEvolution_normal_of_projected hab hc Ω hdeg Cₙ C
    u v U W hCc hC hcoerₙ hcoer hvc hsol heq hU hW⟩

private noncomputable def acousticContinuousMatrixAction
    (A : C(X, Fin 6 → Fin 6 → ℝ)) (u : C(X, Fin 6 → ℝ)) : C(X, Fin 6 → ℝ) :=
  ⟨fun x => Matrix.of (A x) *ᵥ u x, by
    apply continuous_pi
    intro i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    refine continuous_finsetSum _ fun j _ => ?_
    have hA : Continuous (fun x => A x i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp A.continuous)
    have hu : Continuous (fun x => u x j) := (continuous_apply j).comp u.continuous
    exact hA.mul hu⟩

private theorem shiftedAcousticArrayToL2_ae (g : C(X, Fin 6 → ℝ)) :
    ∀ᵐ x ∂outerTransverseMeasure, ∀ i, shiftedAcousticArrayToL2 g i x = g x i := by
  apply (Filter.eventually_all).mpr
  intro i
  let e : (Fin 6 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  exact ContinuousMap.coeFn_toLp (μ := outerTransverseMeasure) (p := 2) (𝕜 := ℝ)
    (e.compLeftContinuous ℝ X g)

private theorem shiftedAcousticArrayToL2_continuousMatrixAction
    (A : C(X, Fin 6 → Fin 6 → ℝ)) (u : C(X, Fin 6 → ℝ)) :
    shiftedAcousticArrayToL2 (acousticContinuousMatrixAction A u) =
      finiteAcousticSectionMultiplier A (shiftedAcousticArrayToL2 u) := by
  apply PiLp.ext
  intro i
  apply Lp.ext
  filter_upwards [shiftedAcousticArrayToL2_ae (acousticContinuousMatrixAction A u),
    shiftedAcousticArrayToL2_ae u, continuous_matrix_multiplier_ae A (shiftedAcousticArrayToL2 u)]
    with x hAu hu hM
  rw [hAu i, show finiteAcousticSectionMultiplier A = continuousMatrixMultiplier A from rfl, hM i]
  simp only [acousticContinuousMatrixAction, ContinuousMap.coe_mk, Matrix.mulVec,
    dotProduct, Matrix.of_apply, hu]

/-- The section evolution is a pointwise equality wherever the state,
normal velocity and the four tangential derivatives have continuous
representatives. -/
theorem finiteAcousticSectionEvolution_pointwise
    (C : FiniteAcousticSectionCoefficients)
    (u v : C(X, Fin 6 → ℝ)) (d : Fin 4 → C(X, Fin 6 → ℝ))
    (he : FiniteAcousticSectionEvolution C (shiftedAcousticArrayToL2 u)
      (shiftedAcousticArrayToL2 v) (fun j => shiftedAcousticArrayToL2 (d j))) :
    ∀ x : X, (Matrix.of (C.1 x) *ᵥ v x) + (∑ j, Matrix.of (C.2.1 j x) *ᵥ d j x) =
      (Matrix.of (C.2.2.1 x) *ᵥ u x) + C.2.2.2 x := by
  have h :
      acousticContinuousMatrixAction C.1 v + ∑ j, acousticContinuousMatrixAction (C.2.1 j) (d j) =
        acousticContinuousMatrixAction C.2.2.1 u + C.2.2.2 := by
    apply shiftedAcousticArrayToL2_injective
    simpa only [map_add, map_sum, shiftedAcousticArrayToL2_continuousMatrixAction,
      FiniteAcousticSectionEvolution, finiteAcousticEvolutionMass] using he
  intro x
  simpa only [add_apply, sum_apply, acousticContinuousMatrixAction,
    ContinuousMap.coe_mk] using congrArg (fun f : C(X, Fin 6 → ℝ) => f x) h

/-- Five uniform tangential words of the normal velocities suffice to recover
a continuous section representative of their strong normal limit. -/
theorem exists_finiteAcoustic_continuous_normal_limit
    {a b J R : ℝ} {degree : ℕ → ℕ} (hJ : 4 ≤ J) (hR : 0 ≤ R)
    (v : (n : ℕ) → ℝ → shiftedAcousticTrial (degree n)) (V : ℝ → H)
    (hv : TendstoUniformlyOn (fun n t => (v n t : H)) V atTop (Icc a b))
    (hvc : ∀ n, ContinuousOn (v n) (Icc a b))
    (hword : ∀ n t, t ∈ Icc a b → shiftedProjectedWordNorm J 5 (v n t) ≤ R) :
    ∃ G : ℝ → C(X, Fin 6 → ℝ), ContinuousOn G (Icc a b) ∧
      TendstoUniformlyOn (fun n t => shiftedAcousticTrialArrayLift (degree n) (v n t)) G atTop (Icc a b) ∧
      ∀ t ∈ Icc a b, shiftedAcousticArrayToL2 (G t) = V t := by
  obtain ⟨F, hF, _, _, hd⟩ :=
    exists_finiteAcoustic_strong_word_limits (show J ≠ 0 by linarith) hR v V hv hvc hword
  obtain ⟨G, hG, hGc, hGL⟩ := exists_uniform_finiteAcoustic_lifted_word_limit
    (C := 536 * Real.sqrt (4 * Real.pi * J ^ 2)) (k := 4)
    (by positivity) (fun _ z => norm_shiftedAcousticTrialArrayLift_le hJ z)
      v hvc F hF [] (by decide)
  refine ⟨G, hGc, ?_, fun t ht => ?_⟩
  · simpa only [graphTangentialWord, ContinuousLinearMap.id_apply] using hG
  · exact (hGL t ht).trans (hd [] (by simp) t ht).symm

/-- With one spare normal word beyond the four-word embedding, the actual
nonlinear Galerkin family converges to a pointwise evolution. The limits
of the four flux derivatives are the actual strong tangential words. -/
theorem exists_subseq_finiteAcousticNonlinear_pointwise_evolution
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ : ℝ) (Ω : ℝ × ℝ)
    {B : ℝ → C(X, FiniteAcousticBackground)} (hB : ContDiff ℝ ∞ B)
    {a b c J R : ℝ} {m : ℕ} (hab : a ≤ b) (hm : 6 ≤ m) (hJ : 4 ≤ J)
    (hc : 0 < c) (hR : 0 ≤ R) {L : ℝ≥0} {degree : ℕ → ℕ}
    (hdeg : Tendsto degree atTop atTop)
    (u : (n : ℕ) → ℝ → shiftedAcousticTrial (degree n))
    (hsol : ∀ n t, t ∈ Icc a b →
      HasDerivAt (u n) (finiteAcousticNonlinearField (degree n) mode hε α ℓ δ γ J Ω B (t, u n t)) t)
    (hu : ∀ n t, t ∈ Icc a b → shiftedProjectedWordNorm J m (u n t) ≤ R)
    (hvel : ∀ n t, t ∈ Icc a b → shiftedProjectedWordNorm J (m - 1)
      (finiteAcousticNonlinearField (degree n) mode hε α ℓ δ γ J Ω B (t, u n t)) ≤ L)
    (d : List Letter → C(X, Fin 6 → ℝ))
    (hd : ∀ w, w.length < m →
      HasShiftedAcousticTangentialWord J w (shiftedAcousticArrayToL2 (d []))
        (shiftedAcousticArrayToL2 (d w)))
    (hinit : ∀ n, u n a = (shiftedAcousticTrial (degree n)).orthogonalProjectionOnto
      (shiftedAcousticArrayToL2 (d [])))
    {K : Set FiniteAcousticPoint} (hK : IsCompact K)
    (hKU : K ⊆ finiteAcousticPointDomain mode ε α ℓ γ)
    (hPoint : ∀ n t, t ∈ Icc a b → ∀ x, finiteAcousticTrialPoint (degree n) B (t, u n t) x ∈ K)
    (hMass : ∀ p ∈ K, ∀ z : Fin 6 → ℝ, c * (∑ i, z i ^ 2) ≤
      dotProduct z ((Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1).mulVec z)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (G : List Letter → ℝ → C(X, Fin 6 → ℝ)) (V : ℝ → C(X, Fin 6 → ℝ)),
        ContinuousOn V (Icc a b) ∧
        TendstoUniformlyOn (fun n t => shiftedAcousticTrialArrayLift (degree (φ n))
          (finiteAcousticNonlinearField (degree (φ n)) mode hε α ℓ δ γ J Ω B (t, u (φ n) t)))
            V atTop (Icc a b) ∧
        (∀ w, w.length ≤ m - 5 →
          TendstoUniformlyOn (fun n t => shiftedAcousticTrialArrayLift (degree (φ n))
            (graphTangentialWord (D (degree (φ n)) J) w (u (φ n) t))) (G w) atTop (Icc a b) ∧
          ContinuousOn (G w) (Icc a b) ∧ G w a = d w ∧
          ∀ t ∈ Icc a b, HasShiftedAcousticTangentialWord J w
            (shiftedAcousticArrayToL2 (G [] t)) (shiftedAcousticArrayToL2 (G w t))) ∧
        ∀ t ∈ Icc a b, HasDerivWithinAt (G []) (V t) (Icc a b) t ∧
          ∀ x : X,
            let C := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B t).prodMk (G [] t))
            (Matrix.of (C.1 x) *ᵥ V t x) +
              (∑ j, Matrix.of (C.2.1 j x) *ᵥ
                finiteAcousticClockDirections Ω (fun i => G [i] t x) j) =
              (Matrix.of (C.2.2.1 x) *ᵥ G [] t x) + C.2.2.2 x := by
  classical
  let I := Icc a b
  obtain ⟨φ, hφ, U, F, G, hU, _, hF, hG⟩ :=
    exists_subseq_finiteAcousticNonlinear_word_limits mode hε α ℓ δ γ Ω B hab
      (show 5 ≤ m by omega) (show J ≠ 0 by linarith) hR
      (show 0 ≤ 536 * Real.sqrt (4 * Real.pi * J ^ 2) by positivity) hdeg
      (fun _ z => norm_shiftedAcousticTrialArrayLift_le hJ z) u hsol hu hvel d hd hinit
  let degree' := degree ∘ φ
  let u' (n : ℕ) : ℝ → shiftedAcousticTrial (degree' n) := u (φ n)
  let v (n : ℕ) (t : ℝ) := finiteAcousticNonlinearField (degree' n) mode hε α ℓ δ γ J Ω B (t, u' n t)
  let w (i : Letter) : List Letter := [i]
  have hw (j : Letter) : (w j).length ≤ m - 5 := by dsimp [w]; omega
  have hnil : ([] : List Letter).length ≤ m - 5 := Nat.zero_le _
  have hG₀ : TendstoUniformlyOn (fun n t => shiftedAcousticTrialArrayLift (degree' n) (u' n t))
      (G []) atTop I := by
    simpa only [graphTangentialWord, ContinuousLinearMap.id_apply, degree', u', I,
      Function.comp_apply] using (hG [] hnil).1
  let W (j : Fin 4) (t : ℝ) := finiteAcousticClockDirections Ω (fun i => F (w i) t) j
  have hW₀ (i : Letter) : TendstoUniformlyOn
      (fun n t => (D (degree' n) J i (u' n t) : H)) (F (w i)) atTop I := by
    simpa only [w, graphTangentialWord, ContinuousLinearMap.comp_id,
      degree', u', Function.comp_apply] using (hF (w i) (by dsimp [w]; omega)).1
  have hW (j : Fin 4) : TendstoUniformlyOn
      (fun n t => (finiteAcousticTrialFluxDeriv Ω (degree' n) J j (u' n t) : H)) (W j) atTop I := by
    simpa only [W, finiteAcousticTrialFluxDeriv_coe_apply] using
      tendstoUniformlyOn_finiteAcousticClockDirections hW₀ Ω j
  obtain ⟨_, _, V, hVc, hV, hE, hIntegral⟩ :=
    exists_finiteAcousticNonlinearEvolution_of_compactness mode hε α ℓ δ γ J Ω hB hab hc
      (hdeg.comp hφ.tendsto_atTop) u' _ (fun n => hinit (φ n)) (fun n => hsol (φ n))
      U W (G []) hU hW hG₀ hK hKU (fun n => hPoint (φ n)) hMass
  have hvc (n : ℕ) : ContinuousOn (v n) I := by
    intro t ht
    have hp : (t, u' n t) ∈ finiteAcousticTrialDomain (degree' n) mode ε α ℓ γ B :=
      fun x => hKU (hPoint (φ n) t ht x)
    have htube := mem_finiteAcousticPositiveTube_of_pointwise (degree' n) mode hε α ℓ δ γ hp hc
      (fun x => hMass _ (hPoint (φ n) t ht x))
    have hf := (contDiffAt_finiteAcousticNonlinearField (degree' n) mode hε α ℓ δ γ J Ω hB
      htube).continuousAt
    have hpair : ContinuousAt (fun r => (r, u' n r)) t :=
      (HasDerivAt.prodMk (hasDerivAt_id t) (hsol (φ n) t ht)).continuousAt
    exact (hf.comp (f := fun r => (r, u' n r)) hpair).continuousWithinAt
  have hv5 (n : ℕ) (t : ℝ) (ht : t ∈ I) : shiftedProjectedWordNorm J 5 (v n t) ≤ (L : ℝ) := by
    apply le_trans _ (hvel (φ n) t ht)
    unfold shiftedProjectedWordNorm
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro q hq
      exact mem_graphWordsThrough.mpr ((mem_graphWordsThrough.mp hq).trans (by omega))
    · exact fun _ _ _ => sq_nonneg _
  obtain ⟨Z, hZc, hZ, hZL⟩ :=
    exists_finiteAcoustic_continuous_normal_limit hJ L.coe_nonneg v V hV hvc hv5
  have hG0L (t : ℝ) (ht : t ∈ I) : shiftedAcousticArrayToL2 (G [] t) = U t := by
    have hnil' : ([] : List Letter).length ≤ m - 1 := Nat.zero_le _
    have hh := ((hF [] hnil').2.2.2 t ht).1
    exact ((hG [] hnil).2.2.2 t ht).trans hh.symm
  refine ⟨φ, hφ, G, Z, hZc, hZ, ?_, fun t ht => ⟨?_, ?_⟩⟩
  · intro q hq
    obtain ⟨hq₁, hq₂, hq₃, hq₄⟩ := hG q hq
    refine ⟨hq₁, hq₂, hq₃, fun t ht => ?_⟩
    rw [hG0L t ht, hq₄ t ht]
    exact ((hF q (hq.trans (by omega))).2.2.2 t ht).1
  · have hZI (s : ℝ) (hs : s ∈ I) (t : ℝ) (ht : t ∈ I) :
        G [] t = G [] s + ∫ x in s..t, Z x := by
      apply shiftedAcousticArrayToL2_injective
      rw [map_add, hG0L t ht, hG0L s hs]
      have hseg : uIcc s t ⊆ I := uIcc_subset_Icc hs ht
      rw [← shiftedAcousticArrayToL2.intervalIntegral_comp_comm
        ((hZc.mono hseg).intervalIntegrable)]
      exact (hIntegral s hs t ht).trans (congrArg (U s + ·)
        (intervalIntegral.integral_congr fun x hx => (hZL x (hseg hx)).symm))
    exact hasDerivWithinAt_of_shifted_normal_integral hZc hZI ht
  · intro x
    let d (j : Fin 4) := finiteAcousticClockDirections Ω (fun i => G (w i) t) j
    have hdEval (j : Fin 4) : d j x =
        finiteAcousticClockDirections Ω (fun i => G [i] t x) j :=
      map_finiteAcousticClockDirections (ContinuousMap.evalCLM ℝ x).toLinearMap Ω _ j
    have hflux : (fun j => shiftedAcousticArrayToL2 (d j)) = fun j => W j t := by
      funext j
      calc
        shiftedAcousticArrayToL2 (d j) =
            finiteAcousticClockDirections Ω (fun i => shiftedAcousticArrayToL2 (G (w i) t)) j :=
          map_finiteAcousticClockDirections shiftedAcousticArrayToL2.toLinearMap Ω _ j
        _ = W j t := by
          unfold W
          rw [show (fun i => shiftedAcousticArrayToL2 (G (w i) t)) =
            fun i => F (w i) t from funext (fun i => (hG (w i) (hw i)).2.2.2 t ht)]
    have he : FiniteAcousticSectionEvolution
        (finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B t).prodMk (G [] t)))
        (shiftedAcousticArrayToL2 (G [] t)) (shiftedAcousticArrayToL2 (Z t))
        (fun j => shiftedAcousticArrayToL2 (d j)) := by
      rw [hG0L t ht, hZL t ht, hflux]
      exact (hE t ht).2
    simpa only [hdEval] using
      finiteAcousticSectionEvolution_pointwise _ _ _ _ he x

/-- Uniform Lipschitz control of the lifted trial trajectories preserves a
common compact positive range on a shortened interval. This recovers the
pointwise coercivity input from the initial trace margin alone. -/
theorem exists_finiteAcousticNonlinear_common_point_range
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ : ℝ)
    {B : ℝ → C(X, FiniteAcousticBackground)} (hB : Continuous B)
    {a T c : ℝ} (hT : 0 < T) (hc : 0 < c) {M : ℝ≥0} {degree : ℕ → ℕ}
    (u : (n : ℕ) → ℝ → shiftedAcousticTrial (degree n))
    (hLip : ∀ n, LipschitzOnWith M (fun t => shiftedAcousticTrialArrayLift (degree n) (u n t))
      (Icc a (a + T)))
    {K₀ : Set FiniteAcousticPoint} (hK₀ : IsCompact K₀)
    (hK₀U : K₀ ⊆ finiteAcousticPointDomain mode ε α ℓ γ)
    (hinit : ∀ n x, finiteAcousticTrialPoint (degree n) B (a, u n a) x ∈ K₀)
    (hMass : ∀ p ∈ K₀, ∀ z : Fin 6 → ℝ, c * (∑ i, z i ^ 2) ≤
      dotProduct z ((Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1).mulVec z)) :
    ∃ T' > (0 : ℝ), T' ≤ T ∧ ∃ K : Set FiniteAcousticPoint, IsCompact K ∧
      K ⊆ finiteAcousticPointDomain mode ε α ℓ γ ∧
      (∀ n t, t ∈ Icc a (a + T') → ∀ x, finiteAcousticTrialPoint (degree n) B (t, u n t) x ∈ K) ∧
      ∀ p ∈ K, ∀ z : Fin 6 → ℝ, (c / 2) * (∑ i, z i ^ 2) ≤
        dotProduct z ((Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1).mulVec z) := by
  obtain ⟨r, hr, hK, hKU, hmass⟩ :=
    exists_finiteAcousticPointMass_margin mode hε α ℓ δ γ hK₀ hK₀U hc hMass
  have hBd : ContinuousAt (fun t => ‖B t - B a‖) a :=
    (hB.continuousAt.sub continuousAt_const).norm
  obtain ⟨s, hs, hsmall⟩ := eventually_nhds_iff_ball.mp
    (hBd.eventually_lt continuousAt_const (by simpa using hr))
  let T' := min T (min (s / 2) (r / ((M : ℝ) + 1)))
  have hM : 0 < (M : ℝ) + 1 := by positivity
  have hT' : 0 < T' := lt_min hT (lt_min (half_pos hs) (div_pos hr hM))
  have hTT : T' ≤ T := min_le_left _ _
  refine ⟨T', hT', hTT, cthickening r K₀, hK, hKU, ?_, hmass⟩
  intro n t ht x
  have htT : t ∈ Icc a (a + T) := ⟨ht.1, ht.2.trans (add_le_add_right hTT a)⟩
  have haT : a ∈ Icc a (a + T) := ⟨le_rfl, le_add_of_nonneg_right hT.le⟩
  have hts : t ∈ ball a s := by
    rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    have hle : T' ≤ s / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [ht.2]
  have htr : ((M : ℝ) + 1) * (t - a) ≤ r := by
    have hle : T' ≤ r / ((M : ℝ) + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [mul_comm]
    apply (le_div_iff₀ hM).mp
    exact (sub_le_iff_le_add.mpr (by simpa only [add_comm] using ht.2)).trans hle
  have hlift := (hLip n).dist_le_mul t htT a haT
  rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)] at hlift
  apply mem_cthickening_of_dist_le _ _ _ _ (hinit n x)
  rw [finiteAcousticTrialPoint_apply, finiteAcousticTrialPoint_apply, Prod.dist_eq, max_le_iff,
    dist_eq_norm, dist_eq_norm]
  refine ⟨((B t - B a).norm_coe_le_norm x).trans (hsmall t hts).le, ?_⟩
  exact ((shiftedAcousticTrialArrayLift (degree n) (u n t) -
    shiftedAcousticTrialArrayLift (degree n) (u n a)).norm_coe_le_norm x).trans
      (hlift.trans ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (sub_nonneg.mpr ht.1)).trans htr))

end NLW
