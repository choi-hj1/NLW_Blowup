module

public import NLW.Acoustic.VanishCloseLowActualTransfer
public import NLW.Acoustic.VanishCloseLowPreMidpoint
public import NLW.Acoustic.VanishCloseLowPreRadian

import all NLW.Acoustic.VanishCloseLowPreRadian
import all NLW.Scalar.WeylJointExtraction
import all NLW.Scalar.WeylLpExtraction
import all NLW.Scalar.HighSignedReconstruction
import all NLW.Scalar.HighSeparatedPhysicalTransport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pairings of the extraction as midpoint pairings at angular frequencies

(8.8) and Lemma 8.11. The extraction pairs the fields at cycle frequencies. For a symbol with
compact support in the position and six bounded spatial jets this is the midpoint pairing at angular
frequencies, with no other factor. The symbol need not come from a smooth metric.

* `integral_lowActual_cycle`: the sesquilinear identity.
* `evaluatedWeylPairing_twoPi`: the pairing of the extraction.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ContDiff FourierTransform InnerProductSpace Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "ν₀" => highSignedShiftMeasure

/-- The dilation commutes with the polarizations. -/
theorem weylLpPolarization_vanishCloseLowTwoPi (u v : FT → ℂ) (j : Fin 4) :
    weylLpPolarization (vanishCloseLowTwoPi u) (vanishCloseLowTwoPi v) j =
      vanishCloseLowTwoPi (weylLpPolarization u v j) := by
  funext x
  fin_cases j
  · rfl
  · rfl
  · exact (smul_add _ _ _).symm
  · let c : ℝ := (Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹))⁻¹
    let y : FT := (x.1, adjointAngularFrequency x.2)
    change c • u y + (-Complex.I) • (c • v y) = c • (u y + (-Complex.I) • v y)
    rw [smul_add, smul_comm (-Complex.I)]

variable {K : Set Space} {S : ℝ → Space → Space → ℂ} {D : ℝ} {u v : FT → ℂ}

/-- (8.8). The pairing at cycle frequencies of the symbol `S t (2 π ξ) y` with the dilated fields is
the midpoint pairing of `S` at angular frequencies. -/
theorem integral_lowActual_cycle (hK : IsCompact K)
    (hm : Measurable fun x : ℝ × Space × Space ↦ S x.1 x.2.1 x.2.2)
    (hs : ∀ t η, ContDiff ℝ 6 (S t η) ∧ tsupport (S t η) ⊆ K)
    (hD : ∀ t η, ∀ j ≤ 6, ∀ y, ‖iteratedFDeriv ℝ j (S t η) y‖ ≤ D)
    (hum : Measurable u) (hvm : Measurable v) (hu : MemLp u 2 MFT) (hv : MemLp v 2 MFT) :
    ∫ x : FT, timeWeylShiftIntegral volume (fun q : ℝ × Space × Space ↦
        𝓕 (fun y ↦ S q.1 ((2 * Real.pi) • q.2.2) y) q.2.1) (vanishCloseLowTwoPi u) x *
          conj (vanishCloseLowTwoPi v x) ∂MFT =
      ∫ x, highPhysicalMidpointKernel id (fun t ↦ highSignedShiftAmplitude 0 fun y η ↦ S t η y)
        u v x ∂(Measure.prod ν₀ MFT) := by
  have hc : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  let S₀ (t : ℝ) (ξ y : Space) : ℂ := S t ((2 * Real.pi) • ξ) y
  let a (q : ℝ × Space × Space) : ℂ := 𝓕 (S₀ q.1 q.2.2) q.2.1
  have ha : Measurable a := by
    have h₀ : Measurable fun w : (ℝ × Space) × Space ↦ S₀ w.1.1 w.1.2 w.2 :=
      hm.comp (measurable_fst.fst.prodMk ((measurable_fst.snd.const_smul (2 * Real.pi)).prodMk
        measurable_snd))
    have h := measurable_spatialFourierSlices (T := ℝ × Space) h₀
    have he : Measurable (fun w : ℝ × Space × Space ↦ ((w.1, w.2.2), w.2.1)) :=
      (measurable_fst.prodMk measurable_snd.snd).prodMk measurable_snd.fst
    change Measurable ((spatialFourierSlices (fun w : (ℝ × Space) × Space ↦ S₀ w.1.1 w.1.2 w.2)) ∘
      (fun w : ℝ × Space × Space ↦ ((w.1, w.2.2), w.2.1)))
    exact h.comp he
  let W (z : Space) : ℝ := compactFourierDecayConstant 3 K * D * J z ^ (-6 : ℤ)
  have haW (t : ℝ) (z ξ : Space) : ‖a (t, z, ξ)‖ ≤ W z := by
    have h₁ : ContDiff ℝ (2 * 3 : ℕ) (S₀ t ξ) := (hs t ((2 * Real.pi) • ξ)).1
    have h₂ : ∀ j ≤ 2 * 3, ∀ y, ‖iteratedFDeriv ℝ j (S₀ t ξ) y‖ ≤ D := hD t ((2 * Real.pi) • ξ)
    have h := norm_fourier_le_compact_derivative_bound (n := 3) hK h₁
      (hs t ((2 * Real.pi) • ξ)).2 h₂ z
    have e : (-(((2 * 3 : ℕ) : ℤ))) = -6 := by norm_num
    rw [e] at h
    exact h
  have hW : Integrable W := by
    refine Integrable.const_mul ?_ _
    refine integrable_japaneseBracket_neg_four.mono'
      (lipschitzWith_japaneseBracket.continuous.zpow₀ (-6)
        (fun z ↦ Or.inl (japaneseBracket_pos z).ne')).aestronglyMeasurable (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (zpow_nonneg (japaneseBracket_pos z).le _)]
    exact zpow_le_zpow_right₀ (one_le_japaneseBracket z) (by decide)
  have hUm := measurable_vanishCloseLowTwoPi hum
  have hU := (memLp_vanishCloseLowTwoPi hu).1
  have hV := (memLp_vanishCloseLowTwoPi hv).1
  have hj := (memLp_weyl_joint_order_zero ha hW haW hUm hU).integrable_mul (memLp_joint_conj hV)
  have hS (t : ℝ) (η y : Space) : (1 : ℂ) * S₀ t ((2 * Real.pi)⁻¹ • η) y = S t η y := by
    simp only [S₀, one_mul, smul_inv_smul₀ hc.ne']
  -- the midpoint kernel is integrable
  obtain ⟨C, hC, hamp⟩ := exists_norm_shiftAmplitude_six_le hK
  have hb (t : ℝ) (z x : Space) : ‖highSignedShiftAmplitude 0 (fun y η ↦ S t η y) z x‖ ≤
      D * C * (2 * J z) ^ 6 := hamp (a := S t x) x (hs t x).1 (hs t x).2 (hD t x) z
  have hi : Integrable (highPhysicalMidpointKernel id
      (fun t ↦ highSignedShiftAmplitude 0 fun y η ↦ S t η y) u v) (Measure.prod ν₀ MFT) :=
    integrable_high_separated_shift_kernel measurable_id (measurable_lowPre_amplitude hm)
      ((integrable_lowActual_bracket_pow (n := 6) (by norm_num)).const_mul (D * C)) hb hum hvm hu hv
  have hTwo (w : FT → ℂ) : vanishCloseLowTwoPi w = fun x : FT ↦
      ((Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹))⁻¹ : ℝ) * w (x.1, (2 * Real.pi) • x.2) := by
    funext x
    exact Complex.real_smul
  have key := integral_lowPre_cycle_eq_midpoint (S := S₀) (w := fun _ ↦ 1) (u := u) (v := v)
    (U := vanishCloseLowTwoPi u) (V := vanishCloseLowTwoPi v) hum hUm
    (.of_forall fun x ↦ congrFun (hTwo u) x) (.of_forall fun x ↦ congrFun (hTwo v) x)
    (hj.congr (.of_forall fun x ↦ (one_mul _).symm)) (by simp only [hS]; exact hi)
  simp only [hS, one_mul] at key
  refine key.trans ?_
  have hd : 0 < ((2 * Real.pi) ^ (3 : ℕ))⁻¹ := inv_pos.mpr (pow_pos hc 3)
  have hs2 := Real.mul_self_sqrt hd.le
  have hs0 := Real.sqrt_pos.2 hd
  have hone : (((Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹))⁻¹ : ℝ) : ℂ) *
      conj (((Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹))⁻¹ : ℝ) : ℂ) *
        (((2 * Real.pi) ^ 3 : ℝ)⁻¹ : ℝ) = 1 := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv, hs2,
      inv_mul_cancel₀ hd.ne', Complex.ofReal_one]
  rw [hone, one_mul]

/-- (8.8). The pairing of the extraction with a dilated field is the real part of the midpoint
pairing at angular frequencies of its evaluated symbol. -/
theorem evaluatedWeylPairing_twoPi {P : Type*} {B : P × Space → Space →L[ℝ] Space}
    {χ ρ : Space → ℝ} {Q : P × Space × Space × (ℝ × ℝ) → ℝ} {p : ℝ → P} {H N : ℝ → ℝ}
    (hS : ∀ t η y, compactWeylTestWithDirection B (fun y ↦ (χ y : ℂ)) (fun ξ ↦ (ρ ξ : ℂ) ^ 2)
      (fun r ↦ (Q r : ℂ)) (p t) (H t) (N t) ((2 * Real.pi)⁻¹ • η) y = S t η y) (hK : IsCompact K)
    (hm : Measurable fun x : ℝ × Space × Space ↦ S x.1 x.2.1 x.2.2)
    (hs : ∀ t η, ContDiff ℝ 6 (S t η) ∧ tsupport (S t η) ⊆ K)
    (hD : ∀ t η, ∀ j ≤ 6, ∀ y, ‖iteratedFDeriv ℝ j (S t η) y‖ ≤ D)
    (hum : Measurable u) (hu : MemLp u 2 MFT) :
    evaluatedWeylPairing (volume : Measure ℝ) B χ ρ Q p H N (vanishCloseLowTwoPi u) =
      (∫ x, highPhysicalMidpointKernel id (fun t ↦ highSignedShiftAmplitude 0 fun y η ↦ S t η y)
        u u x ∂(Measure.prod ν₀ MFT)).re := by
  rw [← integral_lowActual_cycle hK hm hs hD hum hum hu hu]
  have h (t : ℝ) (ξ : Space) : compactWeylTestWithDirection B (fun y ↦ (χ y : ℂ))
      (fun ξ ↦ (ρ ξ : ℂ) ^ 2) (fun r ↦ (Q r : ℂ)) (p t) (H t) (N t) ξ =
        fun y ↦ S t ((2 * Real.pi) • ξ) y := by
    funext y
    rw [← hS, inv_smul_smul₀ Real.two_pi_pos.ne']
  simp only [evaluatedWeylPairing, h]

end NLW
