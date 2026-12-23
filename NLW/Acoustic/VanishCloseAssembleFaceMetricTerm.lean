module

public import NLW.Acoustic.VanishCloseAssembleFaceForm
public import NLW.Acoustic.VanishCloseFixedRowsDivergence

import NLW.Acoustic.VanishCloseFixedRowsLinear
import NLW.Acoustic.VanishCloseFixedRowsPairing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The metric term of the transport identity on a time slice

Lemmas 8.9 and 8.10: the imaginary part of the pairing of a test with the divergence operator. For a
real test `G` and a real symmetric metric only commutators remain, and their symbol is `H_{|ζ|²/2}
G`. Here `H_F G` is the bracket `{F, G}`.

* `assemble_flux_expansion`: the pairing with the divergence operator in terms of the gradient.
* `exists_assemble_metric`: `Im ⟨Op(G) U, M ŵ⟩ = - 2 π Re ⟨Op(H_{|ζ|²/2} G) U, U⟩`, up to a small error.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

namespace NLW

local notation "PS" => ℝ × WeylPhaseAmbient × Space

variable {G : PS × Space → ℝ} {H a : ℝ} {U : Space → ℂ} {θ : WeylPhaseAmbient}
  {p : Fin 3 → Fin 3 → Space → ℂ} {D : ℝ}

/-- The action of the entry `p i j` on the gradient `H ξₖ U`. -/
@[expose] def assembleEntry (p : Fin 3 → Fin 3 → Space → ℂ) (H : ℝ) (U : Space → ℂ) (i j k : Fin 3) :
    Space → ℂ := weylFourierOp volume (fun z _ ↦ p i j z) (assembleGradient H U k)

private theorem flux_eq (p : Fin 3 → Fin 3 → Space → ℂ) (H : ℝ) (U : Space → ℂ) (i : Fin 3) (x : Space) :
    fixedRowsFlux p (fun x ↦ H * U x) i x =
      2 * Real.pi * (assembleGradient H U i x + ∑ j, assembleEntry p H U i j j x) := by
  have hg (j : Fin 3) : fixedRowsGrad (fun x ↦ H * U x) j =
      fun x ↦ (2 * Real.pi : ℂ) * assembleGradient H U j x := by
    funext y
    simp only [fixedRowsGrad, assembleGradient]
    push_cast
    ring
  unfold fixedRowsFlux assembleEntry
  simp only [hg, fixedRows_op_const_mul]
  rw [← Finset.mul_sum]
  ring

private theorem coordinate_eq (hU : AssembleSlice H a U) (hG : AssembleTest G) (i : Fin 3) (x : Space) :
    ((x i : ℝ) : ℂ) * assembleOp G H θ U x = (H : ℂ)⁻¹ * assembleOp G H θ (assembleGradient H U i) x +
      1 / (2 * Real.pi * Complex.I) * assembleOp (assemblePos G i) H θ U x := by
  have hH₀ : (H : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hU.pos.ne'
  obtain ⟨B, hB, -, hBc⟩ := hU.exists_bound
  have e : (fun ξ : Space ↦ ((ξ i : ℝ) : ℂ) * U ξ) = fun ξ ↦ (H : ℂ)⁻¹ * assembleGradient H U i ξ := by
    funext ξ
    simp only [assembleGradient, Complex.ofReal_mul]
    field_simp
  have hB' (x : Space) : ‖((x i : ℝ) : ℂ) * U x‖ ≤ H⁻¹ * B := by
    rw [congrFun e x, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hU.pos.le]
    exact mul_le_mul_of_nonneg_left (hBc i x) (inv_nonneg.mpr hU.pos.le)
  rw [coordinate_assembleOp hG i hU.measurable hB hB' x, e]
  exact congrArg (· + 1 / (2 * Real.pi * Complex.I) * assembleOp (assemblePos G i) H θ U x)
    (fixedRows_op_const_mul _ _ _ x)

/-- The pairing of a test with the divergence operator, with one coordinate moved to the test. -/
theorem assemble_flux_expansion (hU : AssembleSlice H a U) (hG : AssembleTest G) (θ : WeylPhaseAmbient)
    (hp : ∀ i j, FixedRowsAmp D fun z _ ↦ p i j z) :
    (∫ x, assembleOp G H θ U x * conj (∑ i, ((2 * Real.pi * x i : ℝ) : ℂ) *
      fixedRowsFlux p (fun x ↦ H * U x) i x)) = (2 * Real.pi) ^ 2 * ((H : ℂ)⁻¹ *
        (∑ i, ∫ x, assembleOp G H θ (assembleGradient H U i) x * conj (assembleGradient H U i x)) +
      (H : ℂ)⁻¹ * (∑ i, ∑ j, ∫ x, assembleOp G H θ (assembleGradient H U i) x *
        conj (assembleEntry p H U i j j x)) + 1 / (2 * Real.pi * Complex.I) *
        ((∑ i, ∫ x, assembleOp (assemblePos G i) H θ U x * conj (assembleGradient H U i x)) +
          ∑ i, ∑ j, ∫ x, assembleOp (assemblePos G i) H θ U x * conj (assembleEntry p H U i j j x))) := by
  obtain ⟨CG, -, hq⟩ := exists_assembleAmp_le hG.toAssembleSmooth
  let X := assembleGradient H U
  let A (i : Fin 3) := assembleOp G H θ (X i)
  let Q (i : Fin 3) := assembleOp (assemblePos G i) H θ U
  let P (i j : Fin 3) := assembleEntry p H U i j j
  have hA (i : Fin 3) : FixedRowsLe (A i) _ :=
    ((hq H θ).op_le (hU.measurable_gradient_coordinate i) (hU.gradient_le i)).2
  have hP (i j : Fin 3) : FixedRowsLe (P i j) _ :=
    ((hp i j).op_le (hU.measurable_gradient_coordinate j) (hU.gradient_le j)).2
  have hQ (i : Fin 3) : ∃ c, FixedRowsLe (Q i) c := by
    obtain ⟨C, -, h⟩ := exists_assembleOp_le (hG.pos i)
    exact ⟨_, hU.unweight (measurable_assembleOp (hG.pos i) H θ hU.measurable)
      (h hU.pos θ hU.measurable hU.norm_le hU.bound)⟩
  have i₁ (i : Fin 3) : Integrable fun x ↦ A i x * conj (X i x) :=
    fixedRows_integrable_mul_conj (hA i) (hU.gradient_le i)
  have i₂ (i j : Fin 3) : Integrable fun x ↦ A i x * conj (P i j x) :=
    fixedRows_integrable_mul_conj (hA i) (hP i j)
  have i₃ (i : Fin 3) : Integrable fun x ↦ Q i x * conj (X i x) :=
    fixedRows_integrable_mul_conj (hQ i).choose_spec (hU.gradient_le i)
  have i₄ (i j : Fin 3) : Integrable fun x ↦ Q i x * conj (P i j x) :=
    fixedRows_integrable_mul_conj (hQ i).choose_spec (hP i j)
  let c : ℂ := 1 / (2 * Real.pi * Complex.I)
  let f (i : Fin 3) (x : Space) : ℂ := (H : ℂ)⁻¹ * (A i x * conj (X i x)) +
    (H : ℂ)⁻¹ * (∑ j, A i x * conj (P i j x)) + c * (Q i x * conj (X i x) + ∑ j, Q i x * conj (P i j x))
  have hf₁ (i : Fin 3) := (i₁ i).const_mul (H : ℂ)⁻¹
  have hf₂ (i : Fin 3) := (integrable_finsetSum Finset.univ fun j _ ↦ i₂ i j).const_mul (H : ℂ)⁻¹
  have hs₄ (i : Fin 3) := integrable_finsetSum Finset.univ fun j _ ↦ i₄ i j
  have hf₃ (i : Fin 3) := ((i₃ i).add (hs₄ i)).const_mul c
  have hf (i : Fin 3) : Integrable (f i) := ((hf₁ i).add (hf₂ i)).add (hf₃ i)
  have hfi (i : Fin 3) : ∫ x, f i x = (H : ℂ)⁻¹ * (∫ x, A i x * conj (X i x)) +
      (H : ℂ)⁻¹ * (∑ j, ∫ x, A i x * conj (P i j x)) +
        c * ((∫ x, Q i x * conj (X i x)) + ∑ j, ∫ x, Q i x * conj (P i j x)) := by
    refine (integral_add ((hf₁ i).add (hf₂ i)) (hf₃ i)).trans (congrArg₂ (· + ·)
      ((integral_add (hf₁ i) (hf₂ i)).trans (congrArg₂ (· + ·) (integral_const_mul _ _)
        ((integral_const_mul _ _).trans (congrArg _ (integral_finsetSum _ fun j _ ↦ i₂ i j)))))
      ((integral_const_mul _ _).trans (congrArg _ ((integral_add (i₃ i) (hs₄ i)).trans
        (congrArg _ (integral_finsetSum _ fun j _ ↦ i₄ i j))))))
  have hs : (2 * Real.pi) ^ 2 * ∑ i, ∫ x, f i x = (2 * Real.pi) ^ 2 * ((H : ℂ)⁻¹ *
      (∑ i, ∫ x, A i x * conj (X i x)) + (H : ℂ)⁻¹ * (∑ i, ∑ j, ∫ x, A i x * conj (P i j x)) +
        c * ((∑ i, ∫ x, Q i x * conj (X i x)) + ∑ i, ∑ j, ∫ x, Q i x * conj (P i j x))) := by
    simp only [hfi, Finset.sum_add_distrib, ← Finset.mul_sum]
  refine Eq.trans ?_ hs
  rw [← integral_finsetSum _ fun i _ ↦ hf i, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [map_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [flux_eq]
  have hc := coordinate_eq (θ := θ) hU hG i x
  simp only [map_mul, map_add, map_sum, Complex.conj_ofReal, map_ofNat, f, ← Finset.mul_sum]
  push_cast
  linear_combination (2 * Real.pi) ^ 2 * (conj (X i x) + ∑ j, conj (P i j x)) * hc

/-- The commutator pairings are the antisymmetric part of the pairings with the entries, for a real test and a real
symmetric metric perturbation. -/
theorem assemble_commutator_eq (hU : AssembleSlice H a U) (hG : AssembleTest G) (θ : WeylPhaseAmbient)
    (hp : ∀ i j, FixedRowsAmp D fun z _ ↦ p i j z) (hps : ∀ i j z, conj (p i j (-z)) = p i j z)
    (hsym : ∀ i j, p i j = p j i) (i j : Fin 3) :
    (∫ x, (assembleOp G H θ (assembleEntry p H U i j i) x -
      weylFourierOp volume (fun z _ ↦ p i j z) (assembleOp G H θ (assembleGradient H U i)) x) *
        conj (assembleGradient H U j x)) =
      conj (∫ x, assembleOp G H θ (assembleGradient H U j) x * conj (assembleEntry p H U j i i x)) -
        ∫ x, assembleOp G H θ (assembleGradient H U i) x * conj (assembleEntry p H U i j j x) := by
  obtain ⟨CG, -, hq⟩ := exists_assembleAmp_le hG.toAssembleSmooth
  have hXm := hU.measurable_gradient_coordinate
  have hX := hU.gradient_le
  have hAm (i : Fin 3) := measurable_assembleOp hG H θ (hXm i)
  have hA (i : Fin 3) := ((hq H θ).op_le (hXm i) (hX i)).2
  have hPm (i j k : Fin 3) : Measurable (assembleEntry p H U i j k) :=
    measurable_fixedRows_op (hp i j).measurable (hXm k)
  have hP (i j k : Fin 3) := ((hp i j).op_le (hXm k) (hX k)).2
  have e₁ : (∫ x, assembleOp G H θ (assembleEntry p H U i j i) x * conj (assembleGradient H U j x)) =
      conj (∫ x, assembleOp G H θ (assembleGradient H U j) x * conj (assembleEntry p H U j i i x)) := by
    refine ((hq H θ).pairing (conj_assembleAmp G H θ) (hPm i j i) (hXm j) (hP i j i) (hX j)).trans ?_
    rw [← integral_conj]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [map_mul, Complex.conj_conj, assembleEntry, hsym j i]
    exact mul_comm _ _
  have e₂ : (∫ x, weylFourierOp volume (fun z _ ↦ p i j z) (assembleOp G H θ (assembleGradient H U i)) x *
      conj (assembleGradient H U j x)) =
        ∫ x, assembleOp G H θ (assembleGradient H U i) x * conj (assembleEntry p H U i j j x) :=
    (hp i j).pairing (fun z _ ↦ hps i j z) (hAm i) (hXm j) (hA i) (hX j)
  have k₁ : Integrable fun x ↦ assembleOp G H θ (assembleEntry p H U i j i) x *
      conj (assembleGradient H U j x) :=
    fixedRows_integrable_mul_conj ((hq H θ).op_le (hPm i j i) (hP i j i)).2 (hX j)
  have k₂ := fixedRows_integrable_mul_conj ((hp i j).op_le (hAm i) (hA i)).2 (hX j)
  rw [← e₁, ← e₂]
  refine Eq.trans ?_ (integral_sub k₁ k₂)
  exact integral_congr_ae (.of_forall fun x ↦ sub_mul _ _ _)

/-- The diagonal pairings are real. -/
theorem assemble_diagonal_im (hU : AssembleSlice H a U) (hG : AssembleTest G) (θ : WeylPhaseAmbient) :
    (∑ i, ∫ x, assembleOp G H θ (assembleGradient H U i) x * conj (assembleGradient H U i x)).im = 0 := by
  obtain ⟨CG, -, hq⟩ := exists_assembleAmp_le hG.toAssembleSmooth
  have hXm := hU.measurable_gradient_coordinate
  rw [Complex.im_sum]
  refine Finset.sum_eq_zero fun i _ ↦ Complex.conj_eq_iff_im.mp ?_
  rw [← integral_conj]
  refine Eq.trans ?_ ((hq H θ).pairing (conj_assembleAmp G H θ) (hXm i) (hXm i) (hU.gradient_le i)
    (hU.gradient_le i)).symm
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [map_mul, Complex.conj_conj]
  exact mul_comm _ _

private theorem le_double_sum {f : Fin 3 → Fin 3 → ℝ} (hf : ∀ i j, 0 ≤ f i j) (i j : Fin 3) :
    f i j ≤ ∑ i, ∑ j, f i j :=
  (Finset.single_le_sum (fun j _ ↦ hf i j) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i ↦ ∑ j, f i j) (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hf i j)
      (Finset.mem_univ i))

/-- Lemmas 8.9 and 8.10: for the divergence operator `M` of the metric `1 + p`, `Im ⟨Op(G) U, M (H
U)⟩` is `- 2 π Re ⟨Op(H_{|ζ|²/2} G) U, U⟩` for the metric `1 + g`, up to an error of size `x₀ + H`,
if the Fourier coefficients of `p` differ from those of the fixed smooth `g` by `x₀`. The constant
of `x₀` depends on `G` only. -/
theorem exists_assemble_metric (hG : AssembleTest G) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {g : Fin 3 → Fin 3 → WeylPhaseAmbient × Space → ℝ}, (∀ i j, AssembleSmooth (g i j)) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {H a : ℝ} {U : Space → ℂ}, AssembleSlice H a U → ∀ θ {p : Fin 3 → Fin 3 → Space → ℂ}
      {x₀ D : ℝ}, (∀ i j, FixedRowsAmp x₀ (fun z _ ↦ p i j z - assembleFourier (g i j) θ z)) →
      (∀ i j, FixedRowsAmp D (fun z _ ↦ p i j z)) → (∀ i j z, conj (p i j (-z)) = p i j z) →
      (∀ i j, p i j = p j i) →
      |(∫ x, assembleOp G H θ U x * conj (∑ i, ((2 * Real.pi * x i : ℝ) : ℂ) *
          fixedRowsFlux p (fun x ↦ H * U x) i x)).im +
        2 * Real.pi * (assembleForm (assembleMetricSymbol g G) H θ U).re| ≤ (C₀ * x₀ + C * H) * a ^ 2 := by
  choose A₁ hA₁ h₁ using fun i ↦ exists_assemble_pair_covector (hG.pos i) i
  choose A₂ hA₂ h₂ using fun i j ↦ exists_assemble_pair_product (hG.pos i) j
  choose A₃ hA₃ h₃ using fun i j ↦ exists_assemble_pair_commutator hG i j
  let m₂ := ∑ i, ∑ j, A₂ i j
  let m₃ := ∑ i, ∑ j, A₃ i j
  have hm₂ : 0 ≤ m₂ := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hA₂ i j
  have hm₃ : 0 ≤ m₃ := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hA₃ i j
  have hπ := Real.pi_pos
  refine ⟨2 * Real.pi * (9 * m₂) + 2 * Real.pi ^ 2 * (9 * m₃), by positivity, fun {g} hg ↦ ?_⟩
  choose B₂ hB₂ h₂ using fun i j ↦ h₂ i j (hg i j)
  choose B₃ hB₃ h₃ using fun i j ↦ h₃ i j (hg i j)
  let n₁ := ∑ i, A₁ i
  let n₂ := ∑ i, ∑ j, B₂ i j
  let n₃ := ∑ i, ∑ j, B₃ i j
  have hn₁ : 0 ≤ n₁ := Finset.sum_nonneg fun i _ ↦ hA₁ i
  have hn₂ : 0 ≤ n₂ := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hB₂ i j
  have hn₃ : 0 ≤ n₃ := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hB₃ i j
  refine ⟨2 * Real.pi * (n₁ + 9 * n₂) + 2 * Real.pi ^ 2 * (9 * n₃), by positivity,
    fun {H a U} hU θ p x₀ D hx₀ hp hps hsym ↦ ?_⟩
  have hH := hU.pos
  have hx := (hx₀ 0 0).nonneg
  have ha₂ : 0 ≤ a ^ 2 := sq_nonneg a
  have hpm (i j : Fin 3) : Measurable (p i j) :=
    (hp i j).measurable.comp (measurable_id.prodMk (measurable_const (a := (0 : Space))))
  have b₁ : ‖(∑ i, ∫ x, assembleOp (assemblePos G i) H θ U x * conj (assembleGradient H U i x)) -
      ∑ i, assembleForm (assembleZeta i (assemblePos G i)) H θ U‖ ≤ n₁ * H * a ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ h₁ i hU θ).trans_eq ?_)
    rw [← Finset.sum_mul, ← Finset.sum_mul]
  have b₂ (i j : Fin 3) := (h₂ i j hU θ (hx₀ i j) (hp i j) (hps i j)).trans
    (mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right (le_double_sum hA₂ i j) hx)
      (mul_le_mul_of_nonneg_right (le_double_sum hB₂ i j) hH.le)) ha₂)
  have b₃ (i j : Fin 3) := (h₃ i j hU θ (hx₀ i j) (hpm i j)).trans
    (mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right (le_double_sum hA₃ i j) hx)
      (mul_le_mul_of_nonneg_right (le_double_sum hB₃ i j) hH.le)) ha₂)
  refine (assemble_metric_algebra (assemble_flux_expansion hU hG θ hp) (assemble_diagonal_im hU hG θ)
    (assemble_commutator_eq hU hG θ hp hps hsym) (hU.form_metricSymbol hG hg θ) b₁ b₂ b₃).trans (le_of_eq ?_)
  ring

end NLW
