module

public import NLW.Acoustic.VanishCloseLowActualBand
public import NLW.Acoustic.VanishCloseLowActualRoot
public import NLW.Acoustic.VanishCloseLowActualRows

import NLW.Scalar.CurrentDomination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The cut-off inverse frame of the low rows

Lemma A.7. The inverse of the regular frame is cut off to an open band of frequencies containing
`[0, 1 / 8]`. Its entries are smooth functions of the fast angle and the Bloch frequency with
compact support in the frequency, and solve the frame equation at every frequency.

* `vanishCloseLowActualFrame`: the entries of the cut-off inverse frame.
* `VanishCloseLowActualCutoff`: the cutoff and the extension of the divided phase.
* `exists_vanishCloseLowActualCutoff`: their existence.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Matrix Matrix.Norms.Operator Topology

namespace NLW

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ

/-- The row of the inverse frame which belongs to a sign; `true` is the sign plus. -/
@[expose] def vanishCloseLowActualIndex (i : Bool) : Fin 2 := if i then 0 else 1

/-- The entries of the inverse regular frame at the angle `x.1` and the frequency `x.2`, cut off in
the frequency. -/
@[expose] def vanishCloseLowActualFrame (p : ℕ) {P g : ℝ → ℝ} (hP : Continuous P)
    (hg : Continuous g) (χ : ℝ → ℝ) (i : Bool) (j : Fin 2) (x : ℝ × ℝ) : ℂ :=
  χ x.2 * (oscillatorRegularHillFrame p hP hg x)⁻¹ (vanishCloseLowActualIndex i) j

/-- The cutoff `χ` of the frame, which is one near `[0, 1 / 8]`, and the smooth function `ζ` with
compact support which is the divided Bloch phase on the support of the cutoff. The entries of the
frame are smooth and periodic in the angle, vanish at frequencies beyond `Λ`, and solve the frame
equation at all frequencies. -/
structure VanishCloseLowActualCutoff (p : ℕ) {P g : ℝ → ℝ} (hP : Continuous P) (hg : Continuous g)
    (χ ζ : ℝ → ℝ) (Λ : ℝ) : Prop where
  energy : 0 < smallHillEnergy p P g
  one : ∀ κ ∈ Icc (0 : ℝ) (1 / 8), χ =ᶠ[𝓝 κ] fun _ ↦ 1
  smooth_quotient : ContDiff ℝ ∞ ζ
  support_quotient : ∀ κ, Λ < |κ| → ζ κ = 0
  quotient : ∀ κ, χ κ ≠ 0 → ζ κ = smallBlochPhaseDivided (smallHillPeriodMatrix p hP hg) κ
  quotient_band : ∀ κ ∈ Icc (0 : ℝ) (1 / 8),
    ζ κ = smallBlochPhaseDivided (smallHillPeriodMatrix p hP hg) κ
  smooth : ∀ i j, ContDiff ℝ ∞ (vanishCloseLowActualFrame p hP hg χ i j)
  periodic : ∀ i j θ κ, vanishCloseLowActualFrame p hP hg χ i j (θ + Real.pi, κ) =
    vanishCloseLowActualFrame p hP hg χ i j (θ, κ)
  support : ∀ i j θ κ, Λ < |κ| → vanishCloseLowActualFrame p hP hg χ i j (θ, κ) = 0
  angle : ∀ i j θ κ, HasDerivAt (fun s ↦ vanishCloseLowActualFrame p hP hg χ i j (s, κ))
    (κ * (-(vanishCloseLowActualFrame p hP hg χ i 0 (θ, κ) *
      (smallHillReducedGenerator P g (oscillatorAlpha p) (smallHillEnergy p P g) κ θ 0 j : ℂ) +
        vanishCloseLowActualFrame p hP hg χ i 1 (θ, κ) *
          (smallHillReducedGenerator P g (oscillatorAlpha p) (smallHillEnergy p P g) κ θ 1 j : ℂ)) +
      Complex.I * lowSheetSign i * ζ κ * vanishCloseLowActualFrame p hP hg χ i j (θ, κ))) θ

private def matrixEntry (i j : Fin 2) : Mat₂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)

private theorem contDiffAt_inverse {f : ℝ × ℝ → Mat₂} {x : ℝ × ℝ} (hf : ContDiffAt ℝ ∞ f x)
    (hd : (f x).det ≠ 0) (i j : Fin 2) : ContDiffAt ℝ ∞ (fun x ↦ (f x)⁻¹ i j) x := by
  have : CompleteSpace Mat₂ := FiniteDimensional.completeSpace ℝ _
  obtain ⟨u, hu⟩ := (f x).isUnit_iff_isUnit_det.2 (isUnit_iff_ne_zero.2 hd)
  have h : ContDiffAt ℝ ∞ (Ring.inverse : Mat₂ → Mat₂) (f x) := hu ▸ contDiffAt_ringInverse ℝ u
  have h₁ : ContDiffAt ℝ ∞ (fun x ↦ (f x)⁻¹) x := by
    simp_rw [Matrix.nonsing_inv_eq_ringInverse]
    exact h.comp x hf
  exact (matrixEntry i j).contDiff.contDiffAt.comp x h₁

/-- For exponents above a numerical bound there are a cutoff of the frame and an extension of the
divided phase. -/
theorem exists_vanishCloseLowActualCutoff :
    ∃ p₀ : ℕ, 2 ≤ p₀ ∧ ∀ {p : ℕ} {P g : ℝ → ℝ}, p₀ ≤ p → Odd p →
      (hP : ∀ θ, HasDerivAt P (g θ) θ) → (hg : ∀ θ, HasDerivAt g (-(P θ ^ p)) θ) →
      0 < P 0 → Function.Even P → Function.Antiperiodic P Real.pi →
      let hPc : Continuous P := continuous_iff_continuousAt.mpr fun θ ↦ (hP θ).continuousAt
      let hgc : Continuous g := continuous_iff_continuousAt.mpr fun θ ↦ (hg θ).continuousAt
      ∃ (χ ζ : ℝ → ℝ) (Λ : ℝ), 0 ≤ Λ ∧ VanishCloseLowActualCutoff p hPc hgc χ ζ Λ := by
  obtain ⟨p₀, hp₀, hband⟩ := exists_lowActual_open_band
  refine ⟨p₀, hp₀, ?_⟩
  intro p P g hp hodd hP hg h₀ heven hanti hPc hgc
  obtain ⟨hE, U, hU, hIU, hb, hR, hk⟩ := hband hp hodd hP hg h₀ heven hanti
  let R := oscillatorRegularHillFrame p hPc hgc
  let b := smallBlochPhaseDivided (smallHillPeriodMatrix p hPc hgc)
  obtain ⟨K, hK, hIK, hKU⟩ := exists_compact_between isCompact_Icc hU hIU
  obtain ⟨χ, hχ, hχc, hχU, -, hχ₁⟩ := exists_contDiff_cutoff_of_isCompact_subset hK hU hKU
  obtain ⟨η, hη, hηc, hηU, -, hη₁⟩ := exists_contDiff_cutoff_of_isCompact_subset
    (hK.union hχc.isCompact) hU (union_subset hKU hχU)
  let ζ (κ : ℝ) : ℝ := η κ * b κ
  obtain ⟨Λ₁, h₁⟩ := hχc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨Λ₂, h₂⟩ := hηc.isCompact.isBounded.subset_closedBall 0
  have hχ₀ (κ : ℝ) (h : max 0 (max Λ₁ Λ₂) < |κ|) : χ κ = 0 :=
    image_eq_zero_of_notMem_tsupport fun hκ ↦ by
      have h₃ : |κ| ≤ Λ₁ := by simpa using h₁ hκ
      exact absurd (h.trans_le h₃) (((le_max_left _ _).trans (le_max_right _ _)).not_gt)
  have hη₀ (κ : ℝ) (h : max 0 (max Λ₁ Λ₂) < |κ|) : η κ = 0 :=
    image_eq_zero_of_notMem_tsupport fun hκ ↦ by
      have h₃ : |κ| ≤ Λ₂ := by simpa using h₂ hκ
      exact absurd (h.trans_le h₃) (((le_max_right _ _).trans (le_max_right _ _)).not_gt)
  have hζχ (κ : ℝ) (h : χ κ ≠ 0) : ζ κ = b κ := by
    have h₃ : η κ = 1 := hη₁ (Or.inr (subset_tsupport _ h))
    simp only [ζ, h₃, one_mul]
  refine ⟨χ, ζ, max 0 (max Λ₁ Λ₂), le_max_left _ _, hE, fun κ hκ ↦ ?_, ?_, fun κ h ↦ ?_, hζχ,
    fun κ hκ ↦ ?_, fun i j ↦ ?_, fun i j θ κ ↦ ?_, fun i j θ κ h ↦ ?_, fun i j θ κ ↦ ?_⟩
  · filter_upwards [mem_interior_iff_mem_nhds.1 (hIK hκ)] with x hx using hχ₁ hx
  · refine contDiff_iff_contDiffAt.2 fun κ ↦ ?_
    by_cases h : κ ∈ U
    · exact hη.contDiffAt.mul (hb.contDiffAt (hU.mem_nhds h))
    · have he := notMem_tsupport_iff_eventuallyEq.1 fun h' ↦ h (hηU h')
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [he] with x hx
      simp only [ζ, hx, Pi.zero_apply, zero_mul]
  · simp only [ζ, hη₀ κ h, zero_mul]
  · have h₃ : η κ = 1 := hη₁ (Or.inl (interior_subset (hIK hκ)))
    simp only [ζ, h₃, one_mul]
    rfl
  · refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
    by_cases h : x.2 ∈ U
    · have hx : (univ : Set ℝ) ×ˢ U ∈ 𝓝 x := (isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, h⟩
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x (hχ.contDiffAt.comp x contDiffAt_snd)).mul
        (contDiffAt_inverse (hR.contDiffAt hx) ((hk _ h).2 _).1 _ _)
    · have he := notMem_tsupport_iff_eventuallyEq.1 fun h' ↦ h (hχU h')
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.eventually he] with y hy
      simp only [vanishCloseLowActualFrame, hy, Pi.zero_apply, Complex.ofReal_zero, zero_mul]
  · by_cases h : χ κ = 0
    · simp only [vanishCloseLowActualFrame, h, Complex.ofReal_zero, zero_mul]
    · have h₃ := (hk κ (hχU (subset_tsupport _ h))).1 θ
      dsimp only at h₃
      simp only [vanishCloseLowActualFrame, h₃]
  · simp only [vanishCloseLowActualFrame, hχ₀ κ h, Complex.ofReal_zero, zero_mul]
  · by_cases h : χ κ = 0
    · simp only [vanishCloseLowActualFrame, h, Complex.ofReal_zero, zero_mul, mul_zero, add_zero,
        neg_zero]
      exact hasDerivAt_const _ _
    · obtain ⟨hd, ha⟩ := (hk κ (hχU (subset_tsupport _ h))).2 θ
      have hi := hasDerivAt_small_hill_inverse_frame_angle ha hd
      have hphase : smallBlochPhase (smallHillPeriodMatrix p hPc hgc) κ = κ * ζ κ := by
        rw [hζχ κ h]
        exact (mul_small_bloch_phase_divided _ κ).symm
      refine (((matrixEntry (vanishCloseLowActualIndex i) j).hasFDerivAt.comp_hasDerivAt θ
        hi).const_mul (χ κ : ℂ)).congr_deriv ?_
      change _ * ((_ - _ : Mat₂) (vanishCloseLowActualIndex i) j) = _
      rw [hphase, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      cases i <;>
        simp only [vanishCloseLowActualFrame, vanishCloseLowActualIndex, lowFrameDiagonal,
          lowSheetSign, Matrix.diagonal_apply, Matrix.map_apply, Complex.real_smul,
          Bool.false_eq_true, ite_true, ite_false, Matrix.cons_val_zero, Matrix.cons_val_one,
          one_ne_zero, zero_ne_one, zero_mul, add_zero, zero_add] <;>
        push_cast <;> ring

end NLW
