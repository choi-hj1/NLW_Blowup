module

public import NLW.Acoustic.BaseFamilyOuterPrefixReference
import all NLW.Acoustic.BaseFamilyOuterPrefixComposition
import all NLW.Acoustic.FinitePhysicalMixedTame
import all NLW.Acoustic.FiniteTrialCoefficientJets
import all NLW.Acoustic.FiniteNonlinearGalerkin
import NLW.Acoustic.PolynomialComparison
import NLW.Acoustic.ParameterRange
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact residual at a solution of the leading outgoing equation

Corollary 6.4, the residuals in the proof: the solutions of the leading equation (3.16) in
Proposition 4.6 satisfy the exact equation up to an error which is `|α| + |δ|` times a power of
`ε⁻¹`, with all derivatives (`α` times a power of `ε⁻¹` at zero damping). Here this is proved for
the forcing of the finite outgoing system in every mixed word. The scaled right-hand side at `α = 0`
and zero damping is the leading equation, so only the difference in `α` and the damping remain. The
scalar `L` is the argument of the model equation `modelRhs` (which contains `2 L`); it is generic
here, and the paper's case is `L = ε² ℓ`, with `ℓ` the number `L₀` of the paper.
-/

public section

noncomputable section

open Set
open scoped ContDiff BigOperators

namespace NLW

local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "MixedLetter" => AcousticMixedLetter
local notation "Jet" => AcousticJet
local notation "Base" => AcousticJetParameters.Base

local instance instCompactSpaceUnitSphereBaseFamilyOuterLeadingResidual :
    CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- Proposition 4.6, Steps 4 and 5 of the proof: the mixed composition jet with an explicit
dependence on the derivative bound and on the word bound. -/
theorem norm_finiteAcousticCompositionJet_le_pow {E F' : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F'] [NormedSpace ℝ F'] {f : E → F'} {u : Jet E}
    {m : ℕ} {D P : ℝ} (hD : 0 ≤ D) (hP : 1 ≤ P) {w : List MixedLetter} (hw : w.length ≤ m)
    {t : ℝ} {x : X} (hd : ∀ i ≤ m, ‖iteratedFDeriv ℝ i f (u [] t x)‖ ≤ D)
    (hu : ∀ p, p.length ≤ m → ‖u p t x‖ ≤ P) :
    ‖finiteAcousticCompositionJet f u w t x‖ ≤ mixedCompositionCount m * (D * P ^ m * P) := by
  refine (norm_listSum_le (mixedChainTerms w) (fun p => p.eval f u t x)
    (A := D * P ^ m * P) ?_).trans
    (mul_le_mul_of_nonneg_right (mixedChainTerms_length_le hw) (by positivity))
  intro p hp
  obtain ⟨ho, hpos⟩ := mixedChainTerm_order w hp
  have hlen (i : Fin p.arity) : (p.word i).length ≤ m := by
    apply le_trans _ (ho ▸ hw)
    exact Finset.single_le_sum (fun q _ ↦ Nat.zero_le (p.word q).length) (Finset.mem_univ i)
  have har : p.arity ≤ m := by
    apply le_trans _ (ho ▸ hw)
    simpa [MixedChainTerm.order] using (Finset.sum_le_sum (s := Finset.univ)
      (f := fun _ : Fin p.arity ↦ (1 : ℕ)) fun i _ ↦ hpos i)
  exact norm_mixedChainTerm_le (low := m) hD hP hP (by omega) (ho ▸ hw) hpos (hd _ har)
    (fun i _ => hu _ (hlen i)) (fun i => hu _ (hlen i))

private theorem norm_iteratedFDeriv_clm_le {E F' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F'] [NormedSpace ℝ F'] (T : E →L[ℝ] F') (n : ℕ)
    {x : E} {P : ℝ} (hP : 1 ≤ P) (hx : ‖x‖ ≤ P) :
    ‖iteratedFDeriv ℝ n (fun y => T y) x‖ ≤ ‖T‖ * P := by
  have hT : fderiv ℝ (fun y => T y) = fun _ => T := funext fun _ => T.fderiv
  have h1 : ‖T‖ ≤ ‖T‖ * P := le_mul_of_one_le_right (norm_nonneg _) hP
  cases n with
  | zero =>
      rw [norm_iteratedFDeriv_zero]
      exact (T.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  | succ n =>
      rw [← norm_iteratedFDeriv_fderiv, hT]
      cases n with
      | zero => rwa [norm_iteratedFDeriv_zero]
      | succ n =>
          simp only [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n), Pi.zero_apply, norm_zero]
          exact (norm_nonneg _).trans h1

private def residualDomain' (α : ℝ) : Set (Base × ℝ) :=
  {z | AcousticJetParameters.withAlpha α z.1 ∈ AcousticJetParameters.nondegenerateDomain}

private theorem contDiff_withAlpha_fst (α : ℝ) :
    ContDiff ℝ ∞ (fun z : Base × ℝ => AcousticJetParameters.withAlpha α z.1) := by
  unfold AcousticJetParameters.withAlpha
  fun_prop

private theorem isOpen_residualDomain' (α : ℝ) : IsOpen (residualDomain' α) :=
  AcousticJetParameters.isOpen_nondegenerateDomain.preimage (contDiff_withAlpha_fst α).continuous

private def radialCoordinate : Base × ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 14 => ℝ) 0).comp
    ((ContinuousLinearMap.fst ℝ (Fin 14 → ℝ) (ℝ × ℝ × ℝ)).comp (ContinuousLinearMap.fst ℝ Base ℝ))

private theorem norm_radialCoordinate_le : ‖radialCoordinate‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  rw [one_mul]
  exact (norm_le_pi_norm z.1.1 0).trans ((norm_fst_le z.1).trans (norm_fst_le z))

/-- The forcing entry as a function of the jet parameters and the height speed,
after the leading equation has been subtracted. -/
private def leadingForcing (α δ : ℝ) (z : Base × ℝ) : ℝ :=
  (-ContinuousLinearMap.snd ℝ Base ℝ) z *
    (AcousticJetParameters.rhsDifference α z.1 + (δ • radialCoordinate) z)

private theorem contDiffOn_difference (α : ℝ) :
    ContDiffOn ℝ ∞ (fun z : Base × ℝ => AcousticJetParameters.rhsDifference α z.1)
      (residualDomain' α) :=
  (AcousticJetParameters.contDiffOn_scaledRhs.sub AcousticJetParameters.contDiffOn_modelRhs).comp
    (contDiff_withAlpha_fst α).contDiffOn (fun _ hz => hz)

private theorem contDiffOn_leadingForcing (α δ : ℝ) :
    ContDiffOn ℝ ∞ (leadingForcing α δ) (residualDomain' α) :=
  (-ContinuousLinearMap.snd ℝ Base ℝ).contDiff.contDiffOn.mul
    ((contDiffOn_difference α).add (δ • radialCoordinate).contDiff.contDiffOn)

/-- All derivatives through order `m` of the forcing entry are bounded by
`α + |δ|` times a power of the size of the point. -/
private theorem exists_norm_iteratedFDeriv_leadingForcing_le (m : ℕ) :
    ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧ ∀ (α δ P : ℝ) (z : Base × ℝ), 1 ≤ P → ‖z‖ ≤ P →
      |α| ≤ (16 * P ^ 4)⁻¹ → P⁻¹ ≤ |z.1.1 0| → z ∈ residualDomain' α ∧
      ∀ n ≤ m, ‖iteratedFDeriv ℝ n (leadingForcing α δ) z‖ ≤ C * P ^ N * (|α| + |δ|) := by
  choose C N hC hd using AcousticJetParameters.norm_iteratedFDeriv_difference_le
  set C₁ := ∑ i ∈ Finset.range (m + 1), C i with hC₁
  set N₁ := ∑ i ∈ Finset.range (m + 1), N i with hN₁
  have hC₀ (i) : 0 ≤ C i := zero_le_one.trans (hC i)
  have hCi (i) (hi : i ≤ m) : C i ≤ C₁ := Finset.single_le_sum (f := C) (fun j _ => hC₀ j)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have hNi (i) (hi : i ≤ m) : N i ≤ N₁ := Finset.single_le_sum (f := N) (fun j _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have hC₁₁ : 1 ≤ C₁ := (hC 0).trans (hCi 0 (Nat.zero_le _))
  refine ⟨2 ^ m * C₁, N₁ + 2, one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hC₁₁, ?_⟩
  intro α δ P z hP hz hα hR
  have hP₀ : 0 < P := zero_lt_one.trans_le hP
  have hz₁ : ‖z.1‖ ≤ P := (norm_fst_le z).trans hz
  have hαP : |α| ≤ P := by
    refine hα.trans ((inv_le_one₀ (by positivity)).mpr ?_ |>.trans hP)
    have := one_le_pow₀ (n := 4) hP
    linarith only [this]
  have hq : ‖AcousticJetParameters.withAlpha α z.1‖ ≤ P := by
    have h1 := norm_prod_le_iff.mp hz₁
    have h2 := norm_prod_le_iff.mp h1.2
    have h3 := norm_prod_le_iff.mp h2.2
    exact norm_prod_le_iff.mpr ⟨h1.1, norm_prod_le_iff.mpr ⟨h2.1, norm_prod_le_iff.mpr
      ⟨h3.1, norm_prod_le_iff.mpr ⟨h3.2, hαP⟩⟩⟩⟩
  have hmem : z ∈ residualDomain' α :=
    (AcousticJetParameters.reciprocal_denominator_bounds hP hq hR hα).1
  refine ⟨hmem, fun n hn => ?_⟩
  have hU := isOpen_residualDomain' α
  have hS : 0 ≤ |α| + |δ| := by positivity
  -- the difference in `α`
  have hdiff (i : ℕ) (hi : i ≤ m) :
      ‖iteratedFDerivWithin ℝ i (fun z : Base × ℝ => AcousticJetParameters.rhsDifference α z.1)
        (residualDomain' α) z‖ ≤ C₁ * P ^ N₁ * |α| := by
    let V : Set Base := {q | AcousticJetParameters.withAlpha α q ∈
      AcousticJetParameters.nondegenerateDomain}
    have hcα : ContDiff ℝ ∞ (AcousticJetParameters.withAlpha α) := by
      unfold AcousticJetParameters.withAlpha
      fun_prop
    have hV : IsOpen V := AcousticJetParameters.isOpen_nondegenerateDomain.preimage hcα.continuous
    have hg : ContDiffOn ℝ ∞ (AcousticJetParameters.rhsDifference α) V :=
      (AcousticJetParameters.contDiffOn_scaledRhs.sub
        AcousticJetParameters.contDiffOn_modelRhs).comp hcα.contDiffOn (fun _ h => h)
    have h := (ContinuousLinearMap.fst ℝ Base ℝ).iteratedFDerivWithin_comp_right hg
      hV.uniqueDiffOn (hV.preimage continuous_fst).uniqueDiffOn (x := z) hmem (i := i) (by simp)
    have h' : iteratedFDerivWithin ℝ i
        (fun z : Base × ℝ => AcousticJetParameters.rhsDifference α z.1) (residualDomain' α) z =
        (iteratedFDerivWithin ℝ i (AcousticJetParameters.rhsDifference α) V z.1).compContinuousLinearMap
          (fun _ => ContinuousLinearMap.fst ℝ Base ℝ) := h
    rw [h', iteratedFDerivWithin_of_isOpen _ hV hmem]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun _ _ => ContinuousLinearMap.norm_fst_le ℝ Base ℝ))).trans ?_
    refine (hd i z.1 α P hP hq hR hα).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    exact mul_le_mul (hCi i hi) (pow_le_pow_right₀ hP (hNi i hi)) (by positivity)
      (zero_le_one.trans hC₁₁)
  have hsum (i : ℕ) (hi : i ≤ m) :
      ‖iteratedFDerivWithin ℝ i (fun z : Base × ℝ => AcousticJetParameters.rhsDifference α z.1 +
        (δ • radialCoordinate) z) (residualDomain' α) z‖ ≤ C₁ * P ^ (N₁ + 1) * (|α| + |δ|) := by
    have h1 : ContDiffWithinAt ℝ i (fun z : Base × ℝ => AcousticJetParameters.rhsDifference α z.1)
        (residualDomain' α) z := (contDiffOn_difference α z hmem).of_le (by simp)
    have h2 : ContDiffWithinAt ℝ i (fun z : Base × ℝ => (δ • radialCoordinate) z)
        (residualDomain' α) z := (δ • radialCoordinate).contDiff.contDiffWithinAt
    have he := iteratedFDerivWithin_add_apply h1 h2 hU.uniqueDiffOn hmem
    have hlin : ‖iteratedFDerivWithin ℝ i (fun z : Base × ℝ => (δ • radialCoordinate) z)
        (residualDomain' α) z‖ ≤ |δ| * P := by
      rw [iteratedFDerivWithin_of_isOpen _ hU hmem]
      refine (norm_iteratedFDeriv_clm_le _ i hP hz).trans (mul_le_mul_of_nonneg_right ?_ hP₀.le)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) norm_radialCoordinate_le
    change ‖iteratedFDerivWithin ℝ i ((fun z : Base × ℝ =>
      AcousticJetParameters.rhsDifference α z.1) + fun z => (δ • radialCoordinate) z)
        (residualDomain' α) z‖ ≤ _
    rw [he]
    refine (norm_add_le _ _).trans ((add_le_add (hdiff i hi) hlin).trans ?_)
    have e1 : C₁ * P ^ N₁ * |α| ≤ C₁ * P ^ (N₁ + 1) * |α| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hP (Nat.le_succ _)) (zero_le_one.trans hC₁₁)) (abs_nonneg _)
    have e2 : |δ| * P ≤ C₁ * P ^ (N₁ + 1) * |δ| := by
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      calc P = 1 * P ^ 1 := by ring
        _ ≤ C₁ * P ^ (N₁ + 1) := mul_le_mul hC₁₁ (pow_le_pow_right₀ hP (by omega))
          (by positivity) (zero_le_one.trans hC₁₁)
    linarith only [e1, e2]
  have hspeed (i : ℕ) : ‖iteratedFDerivWithin ℝ i
      (fun z : Base × ℝ => (-ContinuousLinearMap.snd ℝ Base ℝ) z) (residualDomain' α) z‖ ≤ P := by
    rw [iteratedFDerivWithin_of_isOpen _ hU hmem]
    refine (norm_iteratedFDeriv_clm_le _ i hP hz).trans ?_
    rw [norm_neg]
    exact mul_le_of_le_one_left hP₀.le (ContinuousLinearMap.norm_snd_le ℝ Base ℝ)
  have hprod := norm_iteratedFDerivWithin_mul_le
    (-ContinuousLinearMap.snd ℝ Base ℝ).contDiff.contDiffOn
    ((contDiffOn_difference α).add (δ • radialCoordinate).contDiff.contDiffOn)
    hU.uniqueDiffOn hmem (n := n) (by simp)
  rw [← iteratedFDerivWithin_of_isOpen n hU hmem]
  refine hprod.trans ?_
  set Q := P * (C₁ * P ^ (N₁ + 1) * (|α| + |δ|)) with hQ
  have hQ₀ : 0 ≤ Q := by positivity
  calc _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * Q := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hspeed i)
          (hsum (n - i) ((Nat.sub_le _ _).trans hn)) (norm_nonneg _) hP₀.le) (Nat.cast_nonneg _)
    _ = 2 ^ n * Q := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose n
    _ ≤ 2 ^ m * Q := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hn) hQ₀
    _ = 2 ^ m * C₁ * P ^ (N₁ + 2) * (|α| + |δ|) := by rw [hQ]; ring

/-- The comparison jet, the height and the speed of a background in the order
of the jet parameters. -/
private def backgroundEntries (b : FiniteAcousticBackground) : Base × ℝ :=
  ((![b.2.1.1.1, b.2.1.2 0, b.2.1.2 1, b.2.1.1.2.1, b.2.1.2 2, b.2.1.1.2.2.1, b.2.1.1.2.2.2,
    b.2.1.2 3, b.2.1.2 4, b.2.1.2 5, b.2.1.2 6, b.2.1.2 7, b.2.1.2 8, b.2.1.2 9], 0,
    b.1.1.1.2, 0), b.1.1.1.1)

private theorem norm_backgroundEntries_le (b : FiniteAcousticBackground) :
    ‖backgroundEntries b‖ ≤ ‖b‖ := by
  have h2 : ‖b.2.1‖ ≤ ‖b‖ := (norm_fst_le b.2).trans (norm_snd_le b)
  have hF : ‖b.2.1.1‖ ≤ ‖b‖ := (norm_fst_le b.2.1).trans h2
  have hS (i) : ‖b.2.1.2 i‖ ≤ ‖b‖ :=
    (norm_le_pi_norm b.2.1.2 i).trans ((norm_snd_le b.2.1).trans h2)
  have hG : ‖b.1.1.1‖ ≤ ‖b‖ := (norm_fst_le b.1.1).trans ((norm_fst_le b.1).trans (norm_fst_le b))
  have f1 := norm_prod_le_iff.mp hF
  have f2 := norm_prod_le_iff.mp f1.2
  have f3 := norm_prod_le_iff.mp f2.2
  have g := norm_prod_le_iff.mp hG
  have h0 : ‖(0 : ℝ)‖ ≤ ‖b‖ := by rw [norm_zero]; exact norm_nonneg _
  refine norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨?_, norm_prod_le_iff.mpr
    ⟨h0, norm_prod_le_iff.mpr ⟨g.2, h0⟩⟩⟩, g.1⟩
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  fin_cases i
  exacts [f1.1, hS 0, hS 1, f2.1, hS 2, f3.1, f3.2, hS 3, hS 4, hS 5, hS 6, hS 7, hS 8, hS 9]

private def backgroundEntriesL : FiniteAcousticBackground →L[ℝ] Base × ℝ :=
  LinearMap.mkContinuous
    { toFun := backgroundEntries
      map_add' := fun u v => by
        refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl ?_))) rfl
        · funext i; fin_cases i <;> rfl
        · exact (add_zero (0 : ℝ)).symm
        · exact (add_zero (0 : ℝ)).symm
      map_smul' := fun c u => by
        refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl ?_))) rfl
        · funext i; fin_cases i <;> rfl
        · exact (mul_zero c).symm
        · exact (mul_zero c).symm } 1
    (fun b => by rw [one_mul]; exact norm_backgroundEntries_le b)

/-- Corollary 6.4, the residuals in the proof: if the comparison jet of the background solves the
leading equation, then every mixed word of the forcing of the exact outgoing system at zero
difference is at most `|α| + |δ|` times a power of the word bound of the background. The scalar `L`,
`|L| ≤ 1`, is that of the model equation assumed for the background; the paper takes `L = ε² ℓ`. To
make this at most a requested power `n` of `ε`, `α` and `δ` must satisfy `|α| ≤ ε ^ k` and `|δ| ≤ ε
^ k` for the corresponding `k`; see `exists_norm_leading_forcing_le_pow`. -/
theorem exists_norm_leading_forcing_le (m : ℕ) :
    ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧ ∀ {ε α L δ γ J a D Λ : ℝ} {b : Jet FiniteAcousticBackground}
      {f₀ : Jet Vec}, 1 ≤ Λ → |α| ≤ (16 * (2 * Λ) ^ 4)⁻¹ → |L| ≤ 1 → |δ| ≤ 1 →
      HasMixedJets 1 J a D m b → HasMixedJets 1 J a D m f₀ →
      (∀ t ∈ Ioo a D, ∀ x, f₀ [] t x =
        (finiteAcousticPointCoefficients .outgoing ε α L δ γ (b [] t x, 0)).2.2.2) →
      (∀ t ∈ Ioo a D, ∀ x p, p.length ≤ m → ‖b p t x‖ ≤ Λ) →
      (∀ t ∈ Ioo a D, ∀ x, 1 / 2 ≤ (b [] t x).2.1.1.1) →
      (∀ t ∈ Ioo a D, ∀ x, (acousticOuterJet (b [] t x).2.1.1 (b [] t x).2.1.2).modelRhs L
        (b [] t x).1.1.1.2 0 = 0) →
      ∀ t ∈ Ioo a D, ∀ x p, p.length ≤ m → ‖f₀ p t x‖ ≤ C * Λ ^ N * (|α| + |δ|) := by
  obtain ⟨C, N, hC, hd⟩ := exists_norm_iteratedFDeriv_leadingForcing_le m
  have hcount := mixedCompositionCount_nonneg m
  refine ⟨(mixedCompositionCount m + 1) * C * 2 ^ (N + m + 1), N + m + 1,
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (by linarith only [hcount]) hC) (one_le_pow₀ one_le_two), ?_⟩
  intro ε α L δ γ J a D Λ b f₀ hΛ hα hL hδ hb hf hread hbΛ hR hlead t ht x w hw
  let e : Base × ℝ := ((0, L, 0, δ), 0)
  have he : ‖e‖ ≤ 1 := by
    have h0 : ‖(0 : ℝ)‖ ≤ 1 := by rw [norm_zero]; exact zero_le_one
    refine norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨?_, norm_prod_le_iff.mpr
      ⟨hL, norm_prod_le_iff.mpr ⟨h0, hδ⟩⟩⟩, h0⟩
    change ‖(0 : Fin 14 → ℝ)‖ ≤ 1
    rw [norm_zero]
    exact zero_le_one
  let u : Jet (Base × ℝ) := fun p s y => backgroundEntriesL (b p s y) + if p = [] then e else 0
  have hu : HasMixedJets 1 J a D m u := by
    intro p hp j s hs y
    have h := (hb.clm backgroundEntriesL p hp j s hs y).add_const (if p = [] then e else 0)
    simpa only [u, List.cons_ne_nil, ite_false, add_zero] using h
  have huΛ (s) (hs : s ∈ Ioo a D) (y) (p) (hp : p.length ≤ m) : ‖u p s y‖ ≤ 2 * Λ := by
    have h1 : ‖(if p = [] then e else 0 : Base × ℝ)‖ ≤ 1 := by
      split_ifs
      · exact he
      · rw [norm_zero]; exact zero_le_one
    have h2 : ‖backgroundEntriesL (b p s y)‖ ≤ Λ :=
      (norm_backgroundEntries_le (b p s y)).trans (hbΛ s hs y p hp)
    exact (norm_add_le _ _).trans (by linarith only [h1, h2, hΛ])
  have hunil (s y) : u [] s y = (((backgroundEntries (b [] s y)).1.1, L, (b [] s y).1.1.1.2, δ),
      (b [] s y).1.1.1.1) := by
    change backgroundEntries (b [] s y) + (if ([] : List MixedLetter) = [] then e else 0) = _
    rw [ite_eq_left rfl]
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) ?_
    · exact add_zero _
    · exact zero_add L
    · exact add_zero _
    · exact zero_add δ
    · exact add_zero _
  have hP : 1 ≤ 2 * Λ := by linarith only [hΛ]
  have hRu (s) (hs : s ∈ Ioo a D) (y) : (2 * Λ)⁻¹ ≤ |(u [] s y).1.1 0| := by
    rw [hunil]
    change (2 * Λ)⁻¹ ≤ |(b [] s y).2.1.1.1|
    refine le_trans ?_ ((hR s hs y).trans (le_abs_self _))
    rw [one_div]
    exact inv_anti₀ two_pos (by linarith only [hΛ])
  have hpt (s) (hs : s ∈ Ioo a D) (y) := hd α δ (2 * Λ) (u [] s y) hP
    (huΛ s hs y [] (Nat.zero_le _)) hα (hRu s hs y)
  have hcomp := hu.comp (f := leadingForcing α δ) fun s hs y =>
    (contDiffOn_leadingForcing α δ).contDiffAt
      ((isOpen_residualDomain' α).mem_nhds (hpt s hs y).1)
  let S : ℝ →L[ℝ] Vec := ContinuousLinearMap.single ℝ (fun _ : Fin 6 => ℝ) 1
  have hS (r : ℝ) : ‖S r‖ = |r| := by
    change ‖(Pi.single 1 r : Vec)‖ = _
    rw [Pi.norm_single, Real.norm_eq_abs]
  have hbase (s) (hs : s ∈ Ioo a D) (y) :
      f₀ [] s y = S (finiteAcousticCompositionJet (leadingForcing α δ) u [] s y) := by
    rw [finiteAcousticCompositionJet_nil, hread s hs y, hunil]
    set j := acousticOuterJet (b [] s y).2.1.1 (b [] s y).2.1.2 with hj
    set κ := (b [] s y).1.1.1.2 with hκ
    set d := (b [] s y).1.1.1.1 with hd'
    have hval : leadingForcing α δ (((backgroundEntries (b [] s y)).1.1, L, κ, δ), d) =
        -d * j.scaledRhs α L κ δ := by
      change -d * ((j.scaledRhs α L κ δ - j.modelRhs L κ δ) + δ * j.R) = _
      have h0 := hlead s hs y
      change j.modelRhs L κ 0 = 0 at h0
      have h1 : j.modelRhs L κ δ = j.modelRhs L κ 0 + δ * j.R := by
        simp only [ScaledAcousticJet.modelRhs]; ring
      rw [h1, h0]
      ring
    rw [hval]
    change acousticOuterSignedComparisonForcing .outgoing ε d (j.scaledRhs α L κ δ) =
      (Pi.single 1 (-d * j.scaledRhs α L κ δ) : Vec)
    funext i
    simp only [acousticOuterSignedComparisonForcing, acoustic_outer_signed_comparison_source_eq]
    fin_cases i <;> rfl
  rw [hf.eq_of_nil (hcomp.clm S) hbase w hw t ht x, hS, ← Real.norm_eq_abs]
  have hA : 0 ≤ |α| + |δ| := by positivity
  have hmain := norm_finiteAcousticCompositionJet_le_pow (f := leadingForcing α δ) (u := u)
    (D := C * (2 * Λ) ^ N * (|α| + |δ|)) (by positivity) hP hw (t := t) (x := x)
    (hpt t ht x).2 (huΛ t ht x)
  refine hmain.trans ?_
  have hE : C * (2 * Λ) ^ N * (|α| + |δ|) * (2 * Λ) ^ m * (2 * Λ) =
      C * 2 ^ (N + m + 1) * Λ ^ (N + m + 1) * (|α| + |δ|) := by
    rw [mul_pow, mul_pow]; ring
  rw [hE]
  have hE₀ : 0 ≤ C * 2 ^ (N + m + 1) * Λ ^ (N + m + 1) * (|α| + |δ|) := by positivity
  calc _ ≤ (mixedCompositionCount m + 1) *
        (C * 2 ^ (N + m + 1) * Λ ^ (N + m + 1) * (|α| + |δ|)) :=
        mul_le_mul_of_nonneg_right (by linarith only) hE₀
    _ = _ := by ring

/-- The residual of `exists_norm_leading_forcing_le` in the order of the constants in Table 1: for a
background with word bound `ε⁻ᵖ` and any power `n`, there is a power `k` such that `α ≤ ε ^ k` and
`|δ| ≤ ε ^ k` give a residual at most `ε ^ n` in all words through order `m`. For the rounded
exponent every such `k` is allowed, and `δ` is chosen after `ε`. Here `L` is the scalar of the model
equation, any value with `|L| ≤ 1`; it is instantiated with `L = ε² ℓ`, `ℓ` fixed before `ε`. -/
theorem exists_norm_leading_forcing_le_pow (m p n : ℕ) :
    ∃ (k : ℕ) (ε₀ : ℝ), 0 < ε₀ ∧ ∀ {ε α L δ γ J a D : ℝ} {b : Jet FiniteAcousticBackground}
      {f₀ : Jet Vec}, 0 < ε → ε < ε₀ → |α| ≤ ε ^ k → |L| ≤ 1 → |δ| ≤ ε ^ k →
      HasMixedJets 1 J a D m b → HasMixedJets 1 J a D m f₀ →
      (∀ t ∈ Ioo a D, ∀ x, f₀ [] t x =
        (finiteAcousticPointCoefficients .outgoing ε α L δ γ (b [] t x, 0)).2.2.2) →
      (∀ t ∈ Ioo a D, ∀ x q, q.length ≤ m → ‖b q t x‖ ≤ (ε ^ p)⁻¹) →
      (∀ t ∈ Ioo a D, ∀ x, 1 / 2 ≤ (b [] t x).2.1.1.1) →
      (∀ t ∈ Ioo a D, ∀ x, (acousticOuterJet (b [] t x).2.1.1 (b [] t x).2.1.2).modelRhs L
        (b [] t x).1.1.1.2 0 = 0) →
      ∀ t ∈ Ioo a D, ∀ x q, q.length ≤ m → ‖f₀ q t x‖ ≤ ε ^ n := by
  obtain ⟨C, N, hC, h⟩ := exists_norm_leading_forcing_le m
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  refine ⟨p * N + 4 * p + n + 1, 1 / (256 * C), by positivity, ?_⟩
  intro ε α L δ γ J a D b f₀ hε hεm hα hL hδ hb hf hread hbΛ hR hlead t ht x q hq
  have hsmall : ε * (256 * C) < 1 := by rwa [lt_div_iff₀ (by positivity)] at hεm
  have hε256 : ε ≤ 1 / 256 := by nlinarith only [hsmall, hε, hC]
  have hε₁ : ε ≤ 1 := hε256.trans (by norm_num)
  have hΛ : 1 ≤ (ε ^ p)⁻¹ := (one_le_inv₀ (pow_pos hε p)).mpr (pow_le_one₀ hε.le hε₁)
  have hk (j : ℕ) (hj : j ≤ p * N + 4 * p + n) : ε ^ (p * N + 4 * p + n + 1) ≤ ε ^ j * ε := by
    rw [← pow_succ]
    exact pow_le_pow_of_le_one hε.le hε₁ (by omega)
  have hα' : |α| ≤ (16 * (2 * (ε ^ p)⁻¹) ^ 4)⁻¹ := by
    have he : (16 * (2 * (ε ^ p)⁻¹) ^ 4)⁻¹ = ε ^ (4 * p) * (1 / 256) := by
      rw [mul_comm 4 p, pow_mul]
      field_simp
      norm_num
    rw [he]
    exact hα.trans ((hk (4 * p) (by omega)).trans
      (mul_le_mul_of_nonneg_left hε256 (pow_nonneg hε.le _)))
  have hδ₁ : |δ| ≤ 1 := hδ.trans (pow_le_one₀ hε.le hε₁)
  refine (h hΛ hα' hL hδ₁ hb hf hread hbΛ hR hlead t ht x q hq).trans ?_
  have hs : |α| + |δ| ≤ 2 * (ε ^ (p * N + n) * ε) := by
    linarith only [hα, hδ, hk (p * N + n) (by omega)]
  have hinv : ((ε ^ p)⁻¹) ^ N * ε ^ (p * N + n) = ε ^ n := by
    rw [pow_add, pow_mul, inv_pow, inv_mul_cancel_left₀ (pow_pos (pow_pos hε p) N).ne']
  calc C * ((ε ^ p)⁻¹) ^ N * (|α| + |δ|)
      ≤ C * ((ε ^ p)⁻¹) ^ N * (2 * (ε ^ (p * N + n) * ε)) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (((ε ^ p)⁻¹) ^ N * ε ^ (p * N + n)) * (2 * C * ε) := by ring
    _ = ε ^ n * (2 * C * ε) := by rw [hinv]
    _ ≤ ε ^ n * 1 := mul_le_mul_of_nonneg_left (by nlinarith only [hsmall, mul_pos hε hC₀])
        (pow_nonneg hε.le n)
    _ = ε ^ n := mul_one _

end NLW
