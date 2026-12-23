module

public import NLW.Acoustic.VanishCloseSlotCovSymbol
public import NLW.Acoustic.VanishCloseSlotCovLimit

import all NLW.Scalar.LowCrossTime
import all NLW.Scalar.WeylJointExtraction
import all NLW.Scalar.WeylLpExtraction
import all NLW.Scalar.FastAngleWeylExtraction
import all NLW.Acoustic.VanishCloseSlotCovIdentification
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-! # The slot pairing as a quadratic form of an operator

Lemma 8.9. The evaluated matrix pairing of the extraction is an integral over time and frequency.
Here it is written as the time integral of the inner product of the pair of fields with the action
of the quantized matrix symbol, which is the form needed for the integration by parts in time.
-/

public section

noncomputable section

open Function MeasureTheory Set
open scoped ComplexConjugate ContDiff FourierTransform InnerProductSpace

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Pair" => PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (volume : Measure Space))
local notation "Op" => L² →L[ℂ] L²
local notation "PairOp" => Pair →L[ℂ] Pair

/-- The operator `S` is the quantization of the matrix of tests `a` on the Fourier side. -/
@[expose] def SlotCovRepresents (a : Fin 2 → Fin 2 → Space → Space → ℂ) (S : PairOp) : Prop :=
  ∀ (u : Pair) (i : Fin 2), S u i =ᵐ[volume]
    fun x ↦ frozenWeylMatrixAction volume (slotCovFourierMatrix a) (fun j ↦ ⇑(u j)) i x

/-- The quantization is unique. -/
theorem SlotCovRepresents.unique {a : Fin 2 → Fin 2 → Space → Space → ℂ} {S T : PairOp}
    (hS : SlotCovRepresents a S) (hT : SlotCovRepresents a T) : S = T :=
  ContinuousLinearMap.ext fun u ↦ PiLp.ext fun i ↦ Lp.ext ((hS u i).trans (hT u i).symm)

/-- Quantized entries give a quantized matrix. -/
theorem slotCovRepresents_matrixOp {a : Fin 2 → Fin 2 → Space → Space → ℂ}
    {A : Fin 2 → Fin 2 → Op}
    (h : ∀ i j (u : L²), A i j u =ᵐ[volume] weylFourierOp volume (fun z ξ ↦ 𝓕 (a i j ξ) z) u) :
    SlotCovRepresents a (slotCovMatrixOp A) := by
  intro u i
  rw [slotCovMatrixOp_apply, Fin.sum_univ_two]
  filter_upwards [Lp.coeFn_add (A i 0 (u 0)) (A i 1 (u 1)), h i 0 (u 0), h i 1 (u 1)]
    with x hx h₀ h₁
  rw [hx, Pi.add_apply, h₀, h₁]
  exact (Fin.sum_univ_two fun j : Fin 2 ↦ weylFourierOp volume
    (fun z ξ ↦ slotCovFourierMatrix a z ξ i j) (u j) x).symm

/-- A test in the class of compact evaluated symbols has a quantization. -/
theorem SlotCovTest.exists_op {a : Space → Space → ℂ} (ha : SlotCovTest a) :
    ∃ A : Op, ∀ u : L², A u =ᵐ[volume] weylFourierOp volume (fun z ξ ↦ 𝓕 (a ξ) z) u := by
  obtain ⟨C, hC⟩ := ha.bound
  obtain ⟨A, hA, -⟩ := exists_weylFourierOp_clm (μ := (volume : Measure Space)) ha.measurable
    (slotCov_integrable_weight.const_mul C) (.of_forall hC)
  exact ⟨A, hA⟩

/-- Constant multiples of a test. -/
theorem weylFourierOp_slotCov_const_mul (a : Space → Space → ℂ) (c : ℂ) (u : Space → ℂ)
    (x : Space) :
    weylFourierOp volume (fun z ξ ↦ 𝓕 (fun y ↦ c * a ξ y) z) u x =
      c * weylFourierOp volume (fun z ξ ↦ 𝓕 (a ξ) z) u x := by
  have he (z ξ : Space) : 𝓕 (fun y ↦ c * a ξ y) z = c * 𝓕 (a ξ) z := by
    simp only [Real.fourier_eq, Circle.smul_def, smul_eq_mul]
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y ↦ by ring)
  unfold weylFourierOp
  simp only [he, mul_assoc]
  exact integral_const_mul _ _

variable {r c : ℝ} {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
  {Q : FastWeylTestAmbient → Matrix (Fin 2) (Fin 2) ℂ}

/-- The joint density of the evaluated matrix pairing is integrable. -/
private theorem integrable_slotCov_pairing
    (hc : 0 < c) (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ Metric.closedBall 0 r)
    (hρ : Measurable ρ) (hρb : ∀ ξ, |ρ ξ| ≤ 1) (hQ : ∀ x, (Q x).IsHermitian)
    (hqm : ∀ k, Measurable (weylMatrixTraceProbe Q k))
    (hs : ∀ k z, ContDiff ℝ ∞ (fun x ↦ weylMatrixTraceProbe Q k (z, x)))
    (hsj : ∀ k j, j ≤ 8 → ContinuousOn (fun w : FastWeylTestAmbient ↦
      iteratedFDeriv ℝ j (fun x ↦ weylMatrixTraceProbe Q k (w.1, x)) w.2)
      (univ ×ˢ weylPolynomialTestSet r (Metric.closedBall 0 1)))
    {θ : ℝ → Circle} (hθ : Measurable θ) {p : ℝ → WeylPhaseAmbient} {H N : ℝ → ℝ}
    (hp : Measurable p) (hpA : ∀ s, p s ∈ weylPhaseTorus) (hHm : Measurable H)
    (hH : ∀ s, 0 ≤ H s) (hNm : Measurable N) (hN : ∀ s, 0 < N s)
    {F : Fin 2 → ℝ × Space → ℂ} (hF : ∀ j, Measurable (F j))
    (hF₂ : ∀ j, MemLp (F j) 2 ((volume : Measure ℝ).prod volume)) (i : Fin 2) :
    Integrable (fun x : ℝ × Space ↦ frozenWeylMatrixAction volume
        (fun z ξ ↦ evaluatedFastWeylMatrixAmplitude B χ ρ Q θ p H N (x.1, z, ξ))
        (fun j ξ ↦ F j (x.1, ξ)) i x.2 * conj (F i x)) ((volume : Measure ℝ).prod volume) := by
  let d := weylLpPolarizationCoefficients
  let a (k : Fin 4) := fastWeylAmplitude B χ ρ (weylMatrixTraceProbe Q k) θ p H N
  let S := weylPolynomialTestSet r (Metric.closedBall 0 1)
  have hS : IsCompact S := isCompact_weylPolynomialTestSet r (isCompact_closedBall _ _)
  obtain ⟨C, _, hBnd⟩ := exists_fastWeylPairing_bounds (τ := (volume : Measure ℝ)) hS
    Subset.rfl hc hEll hB hχ hχK hρ hρb
  have hdata (k : Fin 4) (l : Fin 2) :
      MemLp (timeWeylShiftIntegral volume (a k) (F l)) 2 ((volume : Measure ℝ).prod volume) ∧
      ∀ᵐ x ∂((volume : Measure ℝ).prod volume),
        Integrable (fun z ↦ a k (x.1, z, x.2 - (1 / 2 : ℝ) • z) * F l (x.1, x.2 - z)) := by
    have hf (j : Fin 9) := ((isCompact_univ : IsCompact (univ : Set Circle)).prod hS)
      |>.exists_bound_of_continuousOn (hsj k j (Nat.le_of_lt_succ j.isLt))
    choose b hb using hf
    let M := ∑ j, max (b j) 0
    have hM : 0 ≤ M := Finset.sum_nonneg fun j _ ↦ le_max_right _ _
    have h := hBnd _ (hqm k) (hs k) M hM (fun z j hj x hx ↦
      ((hb ⟨j, Nat.lt_succ_of_le hj⟩ (z, x) ⟨mem_univ _, hx⟩).trans (le_max_left _ _)).trans
        (Finset.single_le_sum (fun k _ ↦ le_max_right (b k) 0)
          (Finset.mem_univ (⟨j, Nat.lt_succ_of_le hj⟩ : Fin 9))))
      hθ hp hpA hHm hH hNm hN (hF l) (hF₂ l)
    exact ⟨h.2.1, h.2.2.2⟩
  have hrow (j : Fin 2) :
      (fun x : ℝ × Space ↦ weylFourierOp volume
        (fun z ξ ↦ evaluatedFastWeylMatrixAmplitude B χ ρ Q θ p H N (x.1, z, ξ) i j)
        (fun ξ ↦ F j (x.1, ξ)) x.2) =ᵐ[(volume : Measure ℝ).prod volume]
      (fun x ↦ ∑ k, (conj (d k i) * d k j) * timeWeylShiftIntegral volume (a k) (F j) x) := by
    have he (w : ℝ × Space × Space) :
        evaluatedFastWeylMatrixAmplitude B χ ρ Q θ p H N w i j =
          ∑ k, (conj (d k i) * d k j) * a k w :=
      evaluatedWeylLpMatrixAmplitude_expand (ρ := ρ) hc hEll hB hχ hχK
        (Q := fun x ↦ Q (θ w.1, x)) (fun x ↦ hQ _) (fun k ↦ hs k (θ w.1)) hpA hH hN w i j
    filter_upwards [ae_all_iff.2 (fun k ↦ (hdata k j).2)] with x hx
    simp only [weylFourierOp, weylShiftIntegral, timeWeylShiftIntegral, he, Finset.sum_mul]
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun k _ ↦ by simp only [mul_assoc, integral_const_mul]
    · exact fun k _ ↦ by simpa only [mul_assoc] using (hx k).const_mul (conj (d k i) * d k j)
  have hact (j : Fin 2) := (memLp_congr_ae (hrow j)).mpr
    (memLp_finsetSum Finset.univ fun k _ ↦ (hdata k j).1.const_mul (conj (d k i) * d k j))
  refine MemLp.integrable_mul (p := 2) (q := 2) ?_ (memLp_joint_conj (hF₂ i))
  simpa only [frozenWeylMatrixAction] using memLp_finsetSum Finset.univ fun j _ ↦ hact j

/-- Lemma 8.9: the evaluated pairing is the real part of the time integral of `⟨U t, l t⟩`, where `U
t` is the pair of slices of the two fields and `l t` is the action on it of the quantization of the
matrix symbol at time `t`. -/
theorem evaluatedFastWeylMatrixPairing_eq_integral_inner
    (hc : 0 < c) (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ Metric.closedBall 0 r)
    (hρ : Measurable ρ) (hρb : ∀ ξ, |ρ ξ| ≤ 1) (hQ : ∀ x, (Q x).IsHermitian)
    (hqm : ∀ k, Measurable (weylMatrixTraceProbe Q k))
    (hs : ∀ k z, ContDiff ℝ ∞ (fun x ↦ weylMatrixTraceProbe Q k (z, x)))
    (hsj : ∀ k j, j ≤ 8 → ContinuousOn (fun w : FastWeylTestAmbient ↦
      iteratedFDeriv ℝ j (fun x ↦ weylMatrixTraceProbe Q k (w.1, x)) w.2)
      (univ ×ˢ weylPolynomialTestSet r (Metric.closedBall 0 1)))
    {θ : ℝ → Circle} (hθ : Measurable θ) {p : ℝ → WeylPhaseAmbient} {H N : ℝ → ℝ}
    (hp : Measurable p) (hpA : ∀ s, p s ∈ weylPhaseTorus) (hHm : Measurable H)
    (hH : ∀ s, 0 ≤ H s) (hNm : Measurable N) (hN : ∀ s, 0 < N s)
    {Z Y : ℝ × Space → ℂ} (hZ : Measurable Z) (hY : Measurable Y)
    (hZ₂ : MemLp Z 2 ((volume : Measure ℝ).prod volume))
    (hY₂ : MemLp Y 2 ((volume : Measure ℝ).prod volume)) {U : ℝ → Pair} {L : ℝ → PairOp}
    (hU : ∀ t, (U t 0 =ᵐ[volume] fun x ↦ Z (t, x)) ∧ U t 1 =ᵐ[volume] fun x ↦ Y (t, x))
    (hL : ∀ t, SlotCovRepresents (slotCovEval B (fun y ↦ (χ y : ℂ)) (fun ξ ↦ (ρ ξ : ℂ) ^ 2)
      (fun x ↦ Q (θ t, x)) (p t) (H t) (N t)) (L t)) :
    evaluatedFastWeylMatrixPairing volume B χ ρ Q θ p H N Z Y =
      (∫ t, inner ℂ (U t) (L t (U t))).re := by
  let F : Fin 2 → ℝ × Space → ℂ := ![Z, Y]
  have hF (j : Fin 2) : Measurable (F j) := by
    fin_cases j
    · exact hZ
    · exact hY
  have hF₂ (j : Fin 2) : MemLp (F j) 2 ((volume : Measure ℝ).prod volume) := by
    fin_cases j
    · exact hZ₂
    · exact hY₂
  have hUF (t : ℝ) (j : Fin 2) : U t j =ᵐ[volume] fun x ↦ F j (t, x) := by
    fin_cases j
    · exact (hU t).1
    · exact (hU t).2
  have hint (i : Fin 2) := integrable_slotCov_pairing hc hEll hB hχ hχK hρ hρb hQ hqm hs hsj hθ hp
    hpA hHm hH hNm hN hF hF₂ i
  rw [evaluatedFastWeylMatrixPairing_eq_frozenWeylMatrixAction hc hEll hB hχ hχK hρ hρb hQ hqm hs
    hsj hθ hp hpA hHm hH hNm hN hZ hY hZ₂ hY₂]
  congr 1
  rw [integral_prod _ (integrable_finsetSum _ fun i _ ↦ hint i)]
  have hslice (i : Fin 2) : ∀ᵐ t ∂(volume : Measure ℝ), Integrable fun x : Space ↦
      frozenWeylMatrixAction volume
        (fun z ξ ↦ evaluatedFastWeylMatrixAmplitude B χ ρ Q θ p H N (t, z, ξ))
        (fun j ξ ↦ F j (t, ξ)) i x * conj (F i (t, x)) := (hint i).prod_right_ae
  refine integral_congr_ae ?_
  filter_upwards [hslice 0, hslice 1] with t h₀ h₁
  have hi (i : Fin 2) : Integrable fun x : Space ↦
      frozenWeylMatrixAction volume
        (fun z ξ ↦ evaluatedFastWeylMatrixAmplitude B χ ρ Q θ p H N (t, z, ξ))
        (fun j ξ ↦ F j (t, ξ)) i x * conj (F i (t, x)) := by
    fin_cases i
    · exact h₀
    · exact h₁
  rw [integral_finsetSum _ fun i _ ↦ hi i, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [L2.inner_def]
  have hact : ∀ᵐ x ∂(volume : Measure Space), ∀ j : Fin 2,
      weylFourierOp volume
        (fun z ξ ↦ evaluatedFastWeylMatrixAmplitude B χ ρ Q θ p H N (t, z, ξ) i j) (U t j) x =
      weylFourierOp volume
        (fun z ξ ↦ evaluatedFastWeylMatrixAmplitude B χ ρ Q θ p H N (t, z, ξ) i j)
        (fun ξ ↦ F j (t, ξ)) x :=
    ae_all_iff.mpr fun j ↦ weylFourierOp_congr_ae (Lp.stronglyMeasurable (U t j)).measurable
      ((hF j).comp (measurable_const.prodMk measurable_id)) (hUF t j)
  refine integral_congr_ae ?_
  filter_upwards [hact, hL t (U t) i, hUF t i] with x h₂ h₃ h₄
  rw [h₃, h₄, RCLike.inner_apply]
  congr 1
  exact (Finset.sum_congr rfl fun j _ ↦ h₂ j).symm

end NLW
