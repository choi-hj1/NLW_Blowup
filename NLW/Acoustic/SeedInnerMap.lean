module

public import NLW.Acoustic.SeedInnerCoef
public import NLW.Acoustic.OuterExactPoint
import all NLW.Acoustic.OuterExactPoint
import all NLW.Acoustic.OuterExactCross
import all NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.OuterDampingComposition
import all NLW.Acoustic.FiniteClock
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The change of the normalization as a map

Sections 4.2 and 4.4. The coefficients of the transition system without damping and shift are the
composition `S ∘ Φ ∘ L` of those of the outgoing system `Φ` with the linear equivalence `L`, which
divides the background and multiplies the difference by diagonal factors, and with a linear map `S`
which multiplies the entries by integer powers of `ε`, up to signs. The size of the factors is
estimated in `SeedInnerSize`. Hence the words of the coefficients are obtained by applying `S`.
-/

public section

open Matrix Set
open scoped BigOperators ContDiff Topology

namespace NLW

local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ
local notation "Bg" => FiniteAcousticBackground
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Coef" => Mat × (Letter → Mat) × Mat × Vec
local notation "MixedLetter" => AcousticMixedLetter

/-- The background in the parameter `s`, from that in the parameter `r = s / ε²`. -/
@[expose] noncomputable def seedInnerUndo (ε : ℝ) (b : Bg) : Bg :=
  ((b.1.1, ((ε⁻¹ • b.1.2.1.1, (ε ^ 3)⁻¹ * b.1.2.1.2),
    ((fun i j a ↦ (seedInnerColumn ε a)⁻¹ * b.1.2.2.1 i j a), b.1.2.2.2))), b.2)

theorem seedInnerColumn_ne_zero {ε : ℝ} (hε : ε ≠ 0) (a : Fin 5) : seedInnerColumn ε a ≠ 0 := by
  refine Fin.cases ?_ (fun a ↦ ?_) a
  · exact inv_ne_zero (pow_ne_zero 2 hε)
  · exact one_ne_zero

theorem seedInnerBackground_undo {ε : ℝ} (hε : ε ≠ 0) (b : Bg) :
    seedInnerBackground ε (seedInnerUndo ε b) = b := by
  refine Prod.ext (Prod.ext rfl (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ rfl))) rfl
  · change ε • ε⁻¹ • b.1.2.1.1 = _
    rw [smul_smul, mul_inv_cancel₀ hε, one_smul]
  · change ε ^ 3 * ((ε ^ 3)⁻¹ * b.1.2.1.2) = _
    rw [mul_inv_cancel_left₀ (pow_ne_zero 3 hε)]
  · funext i j a
    change seedInnerColumn ε a * ((seedInnerColumn ε a)⁻¹ * _) = _
    rw [mul_inv_cancel_left₀ (seedInnerColumn_ne_zero hε a)]

theorem seedInnerUndo_background {ε : ℝ} (hε : ε ≠ 0) (b : Bg) :
    seedInnerUndo ε (seedInnerBackground ε b) = b := by
  refine Prod.ext (Prod.ext rfl (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ rfl))) rfl
  · change ε⁻¹ • ε • b.1.2.1.1 = _
    rw [smul_smul, inv_mul_cancel₀ hε, one_smul]
  · change (ε ^ 3)⁻¹ * (ε ^ 3 * b.1.2.1.2) = _
    rw [inv_mul_cancel_left₀ (pow_ne_zero 3 hε)]
  · funext i j a
    change (seedInnerColumn ε a)⁻¹ * (seedInnerColumn ε a * _) = _
    rw [inv_mul_cancel_left₀ (seedInnerColumn_ne_zero hε a)]

/-- The change of the background as a linear equivalence. -/
noncomputable def seedInnerUndoEquiv {ε : ℝ} (hε : ε ≠ 0) : Bg ≃L[ℝ] Bg :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := seedInnerUndo ε
      map_add' := fun b c ↦ Prod.ext (Prod.ext rfl (Prod.ext (Prod.ext (smul_add _ _ _) (mul_add _ _ _))
        (Prod.ext (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ mul_add _ _ _) rfl))) rfl
      map_smul' := fun c b ↦ Prod.ext (Prod.ext rfl (Prod.ext (Prod.ext (smul_comm _ _ _) (mul_left_comm _ _ _))
        (Prod.ext (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ mul_left_comm _ _ _) rfl))) rfl
      invFun := seedInnerBackground ε
      left_inv := seedInnerBackground_undo hε
      right_inv := seedInnerUndo_background hε }

theorem seedInnerUndoEquiv_apply {ε : ℝ} (hε : ε ≠ 0) (b : Bg) :
    seedInnerUndoEquiv hε b = seedInnerUndo ε b := by
  rfl

theorem outerExactRowFactor_ne_zero {ε : ℝ} (hε : ε ≠ 0) (i : Fin 6) : outerExactRowFactor ε i ≠ 0 := by
  unfold outerExactRowFactor
  split_ifs
  · exact neg_ne_zero.mpr (pow_ne_zero 2 hε)
  · exact neg_ne_zero.mpr (pow_ne_zero 3 hε)

/-- The change of the difference as a linear equivalence. -/
noncomputable def seedInnerStateEquiv {ε : ℝ} (hε : ε ≠ 0) : Vec ≃L[ℝ] Vec :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun u i ↦ outerExactRowFactor ε i * u i
      map_add' := fun _ _ ↦ funext fun _ ↦ mul_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ mul_left_comm _ _ _
      invFun := fun u i ↦ (outerExactRowFactor ε i)⁻¹ * u i
      left_inv := fun u ↦ funext fun i ↦ inv_mul_cancel_left₀ (outerExactRowFactor_ne_zero hε i) (u i)
      right_inv := fun u ↦ funext fun i ↦ mul_inv_cancel_left₀ (outerExactRowFactor_ne_zero hε i) (u i) }

/-- The change of the point. -/
noncomputable def seedInnerPointEquiv {ε : ℝ} (hε : ε ≠ 0) : FiniteAcousticPoint ≃L[ℝ] FiniteAcousticPoint :=
  (seedInnerUndoEquiv hε).prodCongr (seedInnerStateEquiv hε)

theorem seedInnerPointEquiv_apply {ε : ℝ} (hε : ε ≠ 0) (p : FiniteAcousticPoint) :
    seedInnerPointEquiv hε p = (seedInnerUndo ε p.1, outerExactRowMap ε p.2) := by
  rfl

/-- Multiplication of the entries of a matrix. -/
noncomputable def seedInnerEntrywise (c : Fin 6 → Fin 6 → ℝ) : Mat →L[ℝ] Mat :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
    c i j • ((ContinuousLinearMap.proj j : Vec →L[ℝ] ℝ).comp (ContinuousLinearMap.proj i : Mat →L[ℝ] Vec))

theorem seedInnerEntrywise_apply (c : Fin 6 → Fin 6 → ℝ) (X : Mat) (i j : Fin 6) :
    seedInnerEntrywise c X i j = c i j * X i j := by
  rfl

theorem norm_seedInnerEntrywise_le {c : Fin 6 → Fin 6 → ℝ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ i j, |c i j| ≤ B)
    (X : Mat) : ‖seedInnerEntrywise c X‖ ≤ B * ‖X‖ := by
  have h₀ : 0 ≤ B * ‖X‖ := mul_nonneg hB (norm_nonneg _)
  refine (pi_norm_le_iff_of_nonneg h₀).mpr fun i ↦ (pi_norm_le_iff_of_nonneg h₀).mpr fun j ↦ ?_
  rw [seedInnerEntrywise_apply, norm_mul]
  exact mul_le_mul (h i j) ((norm_le_pi_norm (X i) j).trans (norm_le_pi_norm X i)) (norm_nonneg _) hB

/-- The factors of the entries of the flux and reaction matrices. -/
@[expose] noncomputable def seedInnerFactor (ε : ℝ) (i j : Fin 6) : ℝ :=
  seedInnerRow ε i * outerExactRowFactor ε j

/-- The map of the coefficients of the outgoing system to those of the transition. -/
noncomputable def seedInnerCoefMap (ε : ℝ) : Coef →L[ℝ] Coef :=
  (seedInnerEntrywise (seedInnerEntry ε)).prodMap
    ((ContinuousLinearMap.piMap fun _ : Letter ↦ seedInnerEntrywise (seedInnerFactor ε)).prodMap
      ((seedInnerEntrywise (seedInnerFactor ε)).prodMap
        (ContinuousLinearMap.pi fun i ↦ seedInnerRow ε i • (ContinuousLinearMap.proj i : Vec →L[ℝ] ℝ))))

theorem seedInnerCoefMap_apply (ε : ℝ) (X : Coef) :
    seedInnerCoefMap ε X = (seedInnerEntrywise (seedInnerEntry ε) X.1,
      (fun l ↦ seedInnerEntrywise (seedInnerFactor ε) (X.2.1 l)),
        seedInnerEntrywise (seedInnerFactor ε) X.2.2.1, fun i ↦ seedInnerRow ε i * X.2.2.2 i) := by
  rfl

/-- The coefficients of the transition, without damping and shift, are obtained from those of the
outgoing system by the two linear changes. -/
theorem seedInner_outerExactCoefficients {ε : ℝ} (hε : ε ≠ 0) (α L : ℝ) (Ω : ℝ × ℝ) :
    outerExactCoefficients .transition ε α L 0 0 Ω =
      (seedInnerCoefMap ε) ∘ (outerExactCoefficients .outgoing ε α L 0 0 Ω) ∘ (seedInnerPointEquiv hε) := by
  funext p
  have hp : p = (seedInnerBackground ε (seedInnerUndo ε p.1), p.2) := by rw [seedInnerBackground_undo hε]
  obtain ⟨h₁, h₂, h₃, h₄⟩ := seedInner_coefficients hε α L (seedInnerUndo ε p.1) p.2
  rw [← hp] at h₁ h₂ h₃ h₄
  let C := finiteAcousticPointCoefficients .outgoing ε α L 0 0 (seedInnerUndo ε p.1, outerExactRowMap ε p.2)
  let C' := finiteAcousticPointCoefficients .transition ε α L 0 0 p
  have hflux (k : Fin 4) : C'.2.1 k = seedInnerEntrywise (seedInnerFactor ε) (C.2.1 k) := by
    funext i j
    rw [seedInnerEntrywise_apply, seedInnerFactor, mul_right_comm]
    exact h₂ k i j
  rw [Function.comp_apply, Function.comp_apply, seedInnerPointEquiv_apply, seedInnerCoefMap_apply]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext i j
    change C'.1 i j = seedInnerEntrywise (seedInnerEntry ε) C.1 i j
    rw [seedInnerEntrywise_apply]
    exact h₁ i j
  · funext l
    change finiteAcousticGeneratorFlux Ω C'.2.1 l =
      seedInnerEntrywise (seedInnerFactor ε) (finiteAcousticGeneratorFlux Ω C.2.1 l)
    rcases l with l | l
    · refine Fin.cases ?_ (fun l ↦ ?_) l
      · change Ω.1 • C'.2.1 0 = seedInnerEntrywise (seedInnerFactor ε) (Ω.1 • C.2.1 0)
        rw [map_smul, hflux]
      · change Ω.2 • C'.2.1 0 = seedInnerEntrywise (seedInnerFactor ε) (Ω.2 • C.2.1 0)
        rw [map_smul, hflux]
    · exact hflux l.succ
  · funext i j
    change C'.2.2.1 i j = seedInnerEntrywise (seedInnerFactor ε) C.2.2.1 i j
    rw [seedInnerEntrywise_apply, seedInnerFactor, mul_right_comm]
    exact h₃ i j
  · funext i
    exact h₄ i

/-- The two domains correspond to each other. -/
theorem seedInner_mem_domain {ε : ℝ} (hε : ε ≠ 0) {α L : ℝ} {p : FiniteAcousticPoint} :
    p ∈ finiteAcousticPointDomain .transition ε α L 0 ↔
      seedInnerPointEquiv hε p ∈ finiteAcousticPointDomain .outgoing ε α L 0 := by
  have hp : p = (seedInnerBackground ε (seedInnerUndo ε p.1), p.2) := by rw [seedInnerBackground_undo hε]
  have h : finiteAcousticPointSecant .transition ε 0 p =
      finiteAcousticPointSecant .outgoing ε 0 (seedInnerPointEquiv hε p) := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change finiteAcousticPointJet .transition ε 0 p = _
    rw [hp, seedInner_pointJet hε, ← hp, seedInnerPointEquiv_apply]
    rfl
  change (p.speed ≠ 0 ∧ finiteAcousticPointSecant .transition ε 0 p ∈ finiteAcousticSecantDomain α L) ↔
    ((seedInnerPointEquiv hε p).speed ≠ 0 ∧ finiteAcousticPointSecant .outgoing ε 0 (seedInnerPointEquiv hε p) ∈
      finiteAcousticSecantDomain α L)
  rw [h, seedInnerPointEquiv_apply]
  rfl

/-- The composition words under linear changes of the function on both sides. -/
theorem seedInner_dampingChain {E E' F F' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] (S : F →L[ℝ] F') (T : E' ≃L[ℝ] E) {Φ : E → F}
    {v : List MixedLetter → E'} (hΦ : ContDiffAt ℝ ∞ Φ (T (v []))) (w : List MixedLetter) :
    dampingChain (S ∘ Φ ∘ T) v w = S (dampingChain Φ (fun q ↦ T (v q)) w) := by
  unfold dampingChain
  rw [map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ ↦ ?_
  have hc : ContDiffAt ℝ ∞ (Φ ∘ T) (v []) := hΦ.comp (v []) T.contDiff.contDiffAt
  have h₁ := S.iteratedFDeriv_comp_left hc (i := p.arity) (by exact_mod_cast le_top)
  have h₂ := T.iteratedFDerivWithin_comp_right Φ (s := univ) (x := v []) uniqueDiffOn_univ (mem_univ _) p.arity
  rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h₂
  rw [h₁, h₂]
  rfl

/-- The words of the coefficients of the transition from those of the outgoing system. -/
theorem seedInner_pointWord {ε : ℝ} (hε : ε ≠ 0) {α L : ℝ} {Ω : ℝ × ℝ} {b : List MixedLetter → Bg}
    (hb : (seedInnerUndo ε (b []), (0 : Vec)) ∈ finiteAcousticPointDomain .outgoing ε α L 0)
    (w : List MixedLetter) :
    outerExactPointWord .transition ε α L Ω b w =
      seedInnerCoefMap ε (outerExactPointWord .outgoing ε α L Ω (fun q ↦ seedInnerUndo ε (b q)) w) := by
  have h₀ (β : Bg) : seedInnerPointEquiv hε (β, (0 : Vec)) = (seedInnerUndo ε β, 0) := by
    rw [seedInnerPointEquiv_apply, map_zero]
  have hΦ : ContDiffAt ℝ ∞ (outerExactCoefficients .outgoing ε α L 0 0 Ω)
      (seedInnerPointEquiv hε (b [], (0 : Vec))) := by
    rw [h₀]
    exact (contDiffOn_outerExactCoefficients (mode := .outgoing) (α := α) (ℓ := L) (δ := 0) (γ := 0)
      (Ω := Ω) hε _ hb).contDiffAt ((isOpen_finiteAcousticPointDomain .outgoing hε α L 0).mem_nhds hb)
  unfold outerExactPointWord
  rw [seedInner_outerExactCoefficients hε]
  refine (seedInner_dampingChain (seedInnerCoefMap ε) (seedInnerPointEquiv hε)
    (v := fun q ↦ (b q, (0 : Vec))) hΦ w).trans ?_
  simp only [h₀]

end NLW
