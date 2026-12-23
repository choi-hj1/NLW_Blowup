module

public import NLW.Acoustic.VanishCloseReadoutMagnitude
public import NLW.Acoustic.VanishClosePairingFace

import all NLW.Acoustic.VanishCloseGapExtraction
import all NLW.Acoustic.VanishCloseGapExtractionWeak
import all NLW.Acoustic.VanishCloseGapExtractionFace
import all NLW.Acoustic.VanishClosePositiveObstruction
import all NLW.Scalar.WeylPolynomialTests
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The average of the current balance over the fast angle

Lemma 8.10.

The integrated derivative of the pairing with a scalar slow test times `𝖩` has two principal terms.
The transport term is a slow multiple of `𝖩`. The commutator with the generator `A` is a slow
multiple of `𝖩 A_k / i = diag ((1 - 𝒱 / k²) / 2, 1 / 2)`, which depends on the fast angle. The
readout of (8.13) has instead the angle-free matrix `diag (1, 0)` in this place. The two have the
same integral against the limit measure, by (8.23), but their finite-scale pairings are not equal.

* `vanishCloseTransportMatrix`: the matrix of the two principal terms.
* `VanishClosePrelimitTransport`: the finite-scale balance (8.22) with `𝖬 = 𝖩`, for smooth
  approximations of the two terms.
* `GraphJoinFailureSequence.vanishClose_window_pairings_of_transport`: the smallness
  of the slow window pairings.
* `GraphJoinFailureSequence.vanishClose_positionWindowLaw_of_transport`: the windowed
  two-measure identity from the finite-scale balance and covariance.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexOrder ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise NNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Ray" => (Fin 11 → ℝ)
local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- The matrix of the two principal terms in step 2 of the proof of Lemma 8.10: the coefficient `r`
of `𝖩 A_k / i` at potential `𝒱 = q` and frequency `k`, and the coefficient `s` of the current. -/
@[expose] def vanishCloseTransportMatrix (q k r s : ℝ) : Mat₂ :=
  !![((r * ((1 - q / k ^ 2) / 2) : ℝ) : ℂ), 0; 0, ((r * (1 / 2) : ℝ) : ℂ)] +
    (s : ℂ) • hillCurrentMatrix

/-- Step 2 of the proof of Lemma 8.10: the finite-scale balance (8.22). For every ray test in a
window of finite magnitudes above `b` and every `η > 0` there is one admissible symbol, depending on
the fast angle, which is within `η` of the two principal terms at all unit directions, and whose
pairings are eventually at most `η`. The frequency is the graph length of `2 π ξ`.

The states carry a cutoff in `H ⟨ξ⟩`. The commutator of `D` with this cutoff is bounded but does not
tend to zero in its transition (Lemma 8.8), and here it is not multiplied by `H`. So `b` has to be
above this transition. -/
@[expose] def VanishClosePrelimitTransport (V : C(ℝ, ℝ)) {outer : ℝ} (ho : 0 < outer)
    (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (phase : ℕ → ℝ → WeylPhaseAmbient)
    (H : ℕ → ℝ → ℝ) (θ : ℕ → ℝ → Circle) (Z Y : ℕ → ST → ℂ)
    (L : GraphJoinPlateauLimitSymbols (outer + 1)) (δ c b : ℝ) : Prop :=
  ∀ a d : ℝ, b ≤ a → ∀ f : Ray → ℝ, ContDiff ℝ ∞ f → (∀ x, x 10 ∉ Icc a d → f x = 0) →
    ∀ η > (0 : ℝ), ∃ Q : FastWeylTestAmbient → Mat₂,
      (∀ j, Continuous (weylMatrixTraceProbe Q j) ∧
        (∀ z, ContDiff ℝ ∞ fun x ↦ weylMatrixTraceProbe Q j (z, x)) ∧
        ∀ k ≤ 8, Continuous fun w : FastWeylTestAmbient ↦
          iteratedFDeriv ℝ k (fun x ↦ weylMatrixTraceProbe Q j (w.1, x)) w.2) ∧
      (∀ (t : Circle) (x : Carrier outer), ‖x.val.2.2.1‖ = 1 → ∀ i j,
        ‖Q (t, x.val) i j - vanishCloseTransportMatrix (V (Complex.arg t))
          (2 * Real.pi * vanishCloseFrozenMagnitude L B x.val)
          (vanishCloseTransport (L.field δ c) f
            (graphJoinRayCoordinates (vanishCloseFrozenMagnitude L B) x.val) 0)
          (vanishCloseTransport (L.field δ c) f
            (graphJoinRayCoordinates (vanishCloseFrozenMagnitude L B) x.val) 1 -
              vanishCloseTransport (L.field δ c) f
                (graphJoinRayCoordinates (vanishCloseFrozenMagnitude L B) x.val) 0) i j‖ ≤ η) ∧
      ∀ᶠ n in atTop, |evaluatedFastWeylMatrixPairing (volume : Measure ℝ) B
        (graphSourceCutoff ho (lt_add_one outer))
        (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) Q
        (θ n) (phase n) (H n) (fun a ↦ max 1 (Real.log (1 / H n a))) (Z n) (Y n)| ≤ η

section Algebra

/-- The probes of the difference between `𝖩 A_k / i` and `diag (1, 0)`. -/
private def averageDefect (q k : ℝ) : Fin 4 → ℝ := ![-((1 + q / k ^ 2) / 2), 1 / 2, 0, 0]

private theorem averageDefect_abs_le {q k D b : ℝ} (hb : 0 < b) (hk : b ≤ k) (hq : |q| ≤ D)
    (j : Fin 4) : |averageDefect q k j| ≤ 1 + D / b ^ 2 := by
  have hD : 0 ≤ D := (abs_nonneg _).trans hq
  have h₀ : 0 ≤ D / b ^ 2 := by positivity
  have h₁ : |q / k ^ 2| ≤ D / b ^ 2 := by
    rw [abs_div, abs_of_nonneg (sq_nonneg k)]
    exact div_le_div₀ hD hq (pow_pos hb 2) (pow_le_pow_left₀ hb.le hk 2)
  obtain ⟨h₂, h₃⟩ := abs_le.mp h₁
  fin_cases j
  · change |-((1 + q / k ^ 2) / 2)| ≤ _
    rw [abs_le]
    constructor <;> linarith
  · change |(1 / 2 : ℝ)| ≤ _
    rw [abs_of_nonneg (by norm_num)]
    linarith
  · change |(0 : ℝ)| ≤ _
    rw [abs_zero]
    linarith
  · change |(0 : ℝ)| ≤ _
    rw [abs_zero]
    linarith

private theorem trace_transportMatrix_sub (q k r s : ℝ) (j : Fin 4) :
    (Matrix.trace (vanishCloseTransportMatrix q k r s *
      weylPolarizationMatrix (Pi.single j 1))).re -
        (Matrix.trace (vanishClosePositionReadoutMatrix r s *
          weylPolarizationMatrix (Pi.single j 1))).re = r * averageDefect q k j := by
  rw [vanishCloseTransportMatrix, vanishClosePositionReadoutMatrix, add_mul, add_mul,
    Matrix.trace_add, Matrix.trace_add, Complex.add_re, Complex.add_re, add_sub_add_right_eq_sub]
  generalize hy : (1 - q / k ^ 2) / 2 = y
  have hy' : -((1 + q / k ^ 2) / 2) = y - 1 := by linarith
  unfold averageDefect
  rw [hy']
  fin_cases j <;>
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two,
      weylPolarizationMatrix, -Complex.ofReal_mul, -Complex.ofReal_div]
  ring

private theorem positionReadout_zero_zero (r s : ℝ) :
    vanishClosePositionReadoutMatrix r s 0 0 = (r : ℂ) := by
  simp [vanishClosePositionReadoutMatrix, hillCurrentMatrix]

/-- Slots of the points whose frequency lies in a window. -/
private theorem average_slot {α β c F r u : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : 0 < c)
    (hr : c ≤ r) (hrF : r ≤ F) (hu : 0 ≤ u) (hu₁ : u < 1)
    (h : r * (u / (1 - u)) ∈ Icc α β) : u ∈ Icc (α / (F + α)) (β / (c + β)) := by
  have hd : 0 < 1 - u := sub_pos.mpr hu₁
  obtain ⟨h₁, h₂⟩ := h
  rw [← mul_div_assoc] at h₁ h₂
  rw [le_div_iff₀ hd] at h₁
  rw [div_le_iff₀ hd] at h₂
  have h₃ := mul_le_mul_of_nonneg_right hr hu
  have h₄ := mul_le_mul_of_nonneg_right hrF hu
  constructor
  · rw [div_le_iff₀ (by linarith)]
    linarith
  · rw [le_div_iff₀ (by linarith)]
    linarith

end Algebra

section Average

variable {outer : ℝ} {ho : 0 < outer} {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {phase : ℕ → ℝ → WeylPhaseAmbient} {H : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → Circle} {Z Y : ℕ → ST → ℂ}
  {μ : Fin 4 → Measure (Carrier outer)}

/-- (8.23), for all continuous slow weights: the integral of the defect between `𝖩 A_k / i` and
`diag (1, 0)` is zero. The weight is localized to slots in a compact part of `(0, 1)`. -/
private theorem exists_average_defect
    (E : VanishCloseGapFastExtraction ho B phase H θ Z Y μ) {V : C(ℝ, ℝ)}
    (hV : Periodic V (2 * Real.pi)) {f : (Carrier outer) → ℝ} (hf : Continuous f)
    (hf₀ : ∀ x, 0 < f x)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {s b : ℝ}
    (hcov : VanishClosePositiveSlotCovariance V ho B phase H θ Z Y f (fun _ ↦ 1) s)
    (hs : 0 < s) (hsb : s ≤ b) (hb : b < 1)
    (hχs : ∀ u, χ u ≠ 0 → u ∈ Icc s b) (w : C(Carrier outer, ℝ)) :
    ∃ D : Fin 4 → C(Circle × Carrier outer, ℝ), (∀ j z, D j z = w z.2 * χ z.2.val.2.2.2.1 *
      averageDefect (V (Complex.arg z.1)) (f z.2 * graphJoinCompactMagnitude z.2.val) j) ∧
        ∑ j, ∫ z, D j z ∂E.ν j = 0 := by
  have := E.isFiniteMeasure
  let R (_ : ℝ) : Mat₂ := !![0, 1; 1, 0]
  have hR : ContDiff ℝ ∞ R := contDiff_const
  have hherm (t : ℝ) : (R t).IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [R, Matrix.conjTranspose_apply]
  let k (z : Circle × Carrier outer) := f z.2 * graphJoinCompactMagnitude z.2.val
  let M (z : Circle × Carrier outer) : Mat₂ := vanishCloseGapMatrix V R 1 (k z) z.1
  let G (j : Fin 4) : C(Circle × Carrier outer, ℝ) :=
    ⟨fun z ↦ vanishCloseGapProbe j (χ z.2.val.2.2.2.1 • M z),
      (vanishCloseGapProbe j).continuous.comp (continuous_vanishCloseGap_weighted hV hR
        (fun _ ↦ rfl) hf hf₀ (r := fun _ ↦ 1) continuous_const
        (φ := fun x ↦ χ x.val.2.2.2.1) (hχ.continuous.comp continuous_carrier_u) hs hb
        fun x hx ↦ hχs _ hx)⟩
  have hG (w : C(Carrier outer, ℝ)) : ∑ j, ∫ z, w z.2 * G j z ∂E.ν j = 0 := by
    refine vanishCloseGap_extend_smooth E.ν G (fun ψ hψ ↦ ?_) w
    have hψs : ContDiff ℝ ∞ fun x : WeylTestAmbient ↦ ψ x * χ x.2.2.2.1 :=
      hψ.mul (hχ.comp (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))))
    have hsupp (x : WeylTestAmbient) (hx : ψ x * χ x.2.2.2.1 ≠ 0) : x.2.2.2.1 ∈ Icc s b :=
      hχs _ (right_ne_zero_of_mul hx)
    refine Eq.trans ?_ (E.integral_symbol_eq_zero_of_test hV hf hf₀ (r := fun _ ↦ 1)
      continuous_const hs hb hψs hsupp hR (fun _ ↦ rfl)
        (hcov _ s b R le_rfl hs hb hψs hsupp hR (fun _ ↦ rfl) hherm))
    unfold weylMatrixMeasureTraceIntegral
    refine Finset.sum_congr rfl fun j _ ↦ integral_congr_ae (.of_forall fun z ↦ ?_)
    change ψ z.2.val * vanishCloseGapProbe j (χ z.2.val.2.2.2.1 • M z) =
      vanishCloseGapProbe j ((ψ z.2.val * χ z.2.val.2.2.2.1) • M z)
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
  obtain ⟨m, hm, hmk⟩ := exists_vanishCloseGap_magnitude (outer := outer) hs hsb hb
  let v : C(Carrier outer, ℝ) := ⟨fun x ↦ w x * (4 * (f x * m x))⁻¹, w.continuous.mul
    ((continuous_const.mul (hf.mul m.continuous)).inv₀ fun x ↦
      (mul_pos four_pos (mul_pos (hf₀ x) (hm x))).ne')⟩
  refine ⟨fun j ↦ ⟨fun z ↦ v z.2 * G j z, (v.continuous.comp continuous_snd).mul
    (G j).continuous⟩, fun j z ↦ ?_, hG v⟩
  change w z.2 * (4 * (f z.2 * m z.2))⁻¹ * vanishCloseGapProbe j (χ z.2.val.2.2.2.1 • M z) =
    w z.2 * χ z.2.val.2.2.2.1 * averageDefect (V (Complex.arg z.1)) (k z) j
  rw [map_smul, smul_eq_mul]
  by_cases hz : χ z.2.val.2.2.2.1 = 0
  · rw [hz, zero_mul, mul_zero, mul_zero, zero_mul]
  · have hkz : f z.2 * m z.2 = k z := by rw [hmk _ (hχs _ hz)]
    have hk₀ : 0 < k z := hkz ▸ mul_pos (hf₀ _) (hm _)
    have hp : vanishCloseGapProbe j (M z) = 4 * k z * averageDefect (V (Complex.arg z.1)) (k z) j := by
      refine (vanishClosePositive_probe_offDiag V 1 (k z) z.1 j).trans ?_
      generalize k z = k₀ at hk₀
      generalize V (Complex.arg z.1) = q
      have hk' := hk₀.ne'
      fin_cases j
      · change -(2 * 1 ^ 2 * (k₀ + q / k₀)) = 4 * k₀ * -((1 + q / k₀ ^ 2) / 2)
        field_simp
        ring
      · change 2 * k₀ = 4 * k₀ * (1 / 2)
        ring
      · change (0 : ℝ) = 4 * k₀ * 0
        ring
      · change (0 : ℝ) = 4 * k₀ * 0
        ring
    rw [hp, hkz]
    field_simp

end Average

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a₀ outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer ho rate L₁ L₂ Bcomp F g)
  {phase : ℕ → ℝ → WeylPhaseAmbient} {H : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → Circle} {Z Y : ℕ → ST → ℂ}

/-- Lemma 8.10: the finite-scale balance with the fast angle and the finite-scale covariance make
the slow window pairings of (8.13) small. This is the hypothesis on pairings of
`vanishClose_window_identity_of_pairings`. -/
theorem vanishClose_window_pairings_of_transport
    (E : VanishCloseGapFastExtraction ho Bcomp phase H θ Z Y S.μ)
    (L : GraphJoinPlateauLimitSymbols (outer + 1)) (hB : Continuous Bcomp) {κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, κ₀ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (p, y) x))
    {V : C(ℝ, ℝ)} (hV : Periodic V (2 * Real.pi))
    (hcov : ∀ s ∈ Ioo (0 : ℝ) 1, VanishClosePositiveSlotCovariance V ho Bcomp phase H θ Z Y
      (vanishCloseGapFrequencyRatio L Bcomp) (fun _ ↦ 1) s) {δ' c' : ℝ}
    {a₁ : ℝ} (htrans : VanishClosePrelimitTransport V ho Bcomp phase H θ Z Y L δ' c' a₁)
    {a d : ℝ} (ha₁ : a₁ ≤ a) (ha : 0 < a) {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf₀ : ∀ x, x 10 ∉ Icc a d → f x = 0) :
    ∃ C > (0 : ℝ), ∀ η > (0 : ℝ), ∀ Q : WeylTestAmbient → Mat₂,
      (∀ i j, ContDiff ℝ ∞ fun x ↦ Q x i j) →
      (∀ x : Carrier outer, ‖x.val.2.2.1‖ = 1 → ∀ i j,
        ‖Q x.val i j - vanishClosePositionReadoutMatrix
          (vanishCloseTransport (L.field δ' c') f
            (graphJoinRayCoordinates (vanishCloseFrozenMagnitude L Bcomp) x.val) 0)
          (vanishCloseTransport (L.field δ' c') f
            (graphJoinRayCoordinates (vanishCloseFrozenMagnitude L Bcomp) x.val) 1 -
            vanishCloseTransport (L.field δ' c') f
              (graphJoinRayCoordinates (vanishCloseFrozenMagnitude L Bcomp) x.val) 0) i j‖ ≤ η) →
      ∀ᶠ m in atTop, |(S.vanishClosePairing Q m).re| ≤ C * η := by
  have := E.isFiniteMeasure
  have := S.isFiniteMeasure
  have hπ := Real.two_pi_pos
  let r (x : WeylTestAmbient) := graphJoinRayCoordinates (vanishCloseFrozenMagnitude L Bcomp) x
  let T₀ (x : WeylTestAmbient) := vanishCloseTransport (L.field δ' c') f (r x) 0
  let T₁ (x : WeylTestAmbient) := vanishCloseTransport (L.field δ' c') f (r x) 1 - T₀ x
  let W (j : Fin 4) : Mat₂ := weylPolarizationMatrix (Pi.single j 1)
  let fr : (Carrier outer) → ℝ := vanishCloseGapFrequencyRatio L Bcomp
  have hfr : Continuous fr := continuous_const.mul (continuous_vanishCloseFactor_carrier L hB hκ₀ hell)
  have hfr₀ : ∀ x, 0 < fr x := vanishCloseGapFrequencyRatio_pos L (Bcomp := Bcomp)
  have hfκ (x : Carrier outer) : fr x * graphJoinCompactMagnitude x.val =
      2 * Real.pi * vanishCloseFrozenMagnitude L Bcomp x.val := mul_assoc _ _ _
  obtain ⟨Ctr, hCtr, htr⟩ := exists_norm_trace_sub_trace_le
  obtain ⟨c, hc, hcf⟩ := exists_vanishCloseGap_pos_lower hfr hfr₀
  obtain ⟨Fr, hFr⟩ := isCompact_univ.exists_bound_of_continuousOn hfr.continuousOn
  obtain ⟨DV, hDV⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-Real.pi) Real.pi) V.continuous.continuousOn
  have hVb (t : Circle) : |V (Complex.arg t)| ≤ DV :=
    hDV _ ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
  -- the slots of the window
  let α := 2 * Real.pi * a
  let β := 2 * Real.pi * max d a
  let cm := min c 1
  let FM := |Fr| + 1
  have hα : 0 < α := mul_pos hπ ha
  have hαβ : α ≤ β := mul_le_mul_of_nonneg_left (le_max_right _ _) hπ.le
  have hβ : 0 < β := hα.trans_le hαβ
  have hcm : 0 < cm := lt_min hc one_pos
  have hFM : 1 ≤ FM := le_add_of_nonneg_left (abs_nonneg _)
  let u₀ := α / (FM + α)
  let u₁ := β / (cm + β)
  have hu₀ : 0 < u₀ := div_pos hα (by linarith)
  have hu₁ : u₁ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hu₀₁ : u₀ ≤ u₁ := by
    change α / (FM + α) ≤ β / (cm + β)
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have h₁ : cm * α ≤ 1 * α := mul_le_mul_of_nonneg_right (min_le_right _ _) hα.le
    have h₂ : 1 * β ≤ FM * β := mul_le_mul_of_nonneg_right hFM hβ.le
    linarith
  have hslot (x : Carrier outer) (hx : vanishCloseFrozenMagnitude L Bcomp x.val ∈ Icc a d) :
      x.val.2.2.2.1 ∈ Icc u₀ u₁ := by
    have hu := vanishCloseGap_carrier_u x
    have hu' : x.val.2.2.2.1 < 1 := by
      refine lt_of_le_of_ne hu.2 fun h ↦ ?_
      have hz := hx.1
      rw [vanishCloseFrozenMagnitude_of_infinite L h] at hz
      exact ha.not_ge hz
    refine average_slot (r := fr x) hα hβ hcm
      ((min_le_left _ _).trans (hcf x)) ?_ hu.1 hu' ?_
    · exact (le_abs_self _).trans ((hFr x (mem_univ _)).trans
        ((le_abs_self Fr).trans (le_add_of_nonneg_right zero_le_one)))
    · change fr x * graphJoinCompactMagnitude x.val ∈ _
      rw [hfκ]
      exact ⟨mul_le_mul_of_nonneg_left hx.1 hπ.le,
        mul_le_mul_of_nonneg_left (hx.2.trans (le_max_left _ _)) hπ.le⟩
  -- a cutoff in the slot, equal to one on these slots
  obtain ⟨e, he, he₀, he₁⟩ : ∃ e : ℝ, 0 < e ∧ 0 < u₀ - 2 * e ∧ u₁ + 2 * e < 1 := by
    have hm : 0 < min u₀ (1 - u₁) := lt_min hu₀ (by linarith)
    exact ⟨min u₀ (1 - u₁) / 3, by linarith, by linarith [min_le_left u₀ (1 - u₁)],
      by linarith [min_le_right u₀ (1 - u₁)]⟩
  let χ : ContDiffBump ((u₀ + u₁) / 2) :=
    ⟨(u₁ - u₀) / 2 + e, (u₁ - u₀) / 2 + 2 * e, by linarith, by linarith⟩
  have hχ₁ (u : ℝ) (hu : u ∈ Icc u₀ u₁) : χ u = 1 := by
    apply χ.one_of_mem_closedBall
    rw [mem_closedBall, Real.dist_eq, abs_le]
    change -((u₁ - u₀) / 2 + e) ≤ _ ∧ _ ≤ (u₁ - u₀) / 2 + e
    constructor <;> linarith [hu.1, hu.2]
  have hχ₀ (u : ℝ) (hu : χ u ≠ 0) : u ∈ Icc (u₀ - 2 * e) (u₁ + 2 * e) := by
    have hm : u ∈ Function.support χ := hu
    rw [χ.support_eq, mem_ball, Real.dist_eq, abs_lt] at hm
    have h1 : -((u₁ - u₀) / 2 + 2 * e) < u - (u₀ + u₁) / 2 := hm.1
    have h2 : u - (u₀ + u₁) / 2 < (u₁ - u₀) / 2 + 2 * e := hm.2
    constructor <;> linarith
  let b := c * (u₀ - 2 * e)
  have hb : 0 < b := mul_pos hc he₀
  let K := 1 + DV / b ^ 2
  have hK : 0 ≤ K := (abs_nonneg _).trans (averageDefect_abs_le hb le_rfl (hVb 1) 0)
  have hdef (z : Circle × Carrier outer) (hz : χ z.2.val.2.2.2.1 ≠ 0) (j : Fin 4) :
      |averageDefect (V (Complex.arg z.1)) (fr z.2 * graphJoinCompactMagnitude z.2.val) j| ≤ K := by
    refine averageDefect_abs_le hb ?_ (hVb z.1) j
    have hu := hχ₀ _ hz
    have hd : 0 < 1 - z.2.val.2.2.2.1 := by linarith [hu.2]
    refine mul_le_mul (hcf _) ?_ he₀.le (hfr₀ _).le
    change _ ≤ z.2.val.2.2.2.1 / (1 - z.2.val.2.2.2.1)
    rw [le_div_iff₀ hd]
    nlinarith [hu.1]
  let N := ∑ j, (E.ν j).real univ
  have hN : 0 ≤ N := Finset.sum_nonneg fun j _ ↦ measureReal_nonneg
  let C₁ := 2 * Ctr + K
  have hC₁ : 0 ≤ C₁ := by positivity
  refine ⟨C₁ * N + 2, by positivity, fun η hη Q hQ hQr ↦ ?_⟩
  obtain ⟨P, hPs, hPr, hPm⟩ := htrans a d ha₁ f hf hf₀ η hη
  have hzero (x : WeylTestAmbient) (hx : vanishCloseFrozenMagnitude L Bcomp x ∉ Icc a d) :
      T₀ x = 0 := vanishCloseTransport_eq_zero_of_window _ hf₀ hx 0
  -- the limit of the balance along the extraction
  have hPlim : |weylMatrixMeasureTraceIntegral E.ν
      (fun z : Circle × Carrier outer ↦ P (z.1, z.2))| ≤ η :=
    le_of_tendsto (tendsto_evaluatedFastWeylMatrixPairing E.ν P fun j ↦
      E.tendsto_pairing j _ (hPs j).1 (hPs j).2.1 (hPs j).2.2).abs
        (E.strictMono.tendsto_atTop.eventually hPm)
  let q : C(Carrier outer, ℝ) := ⟨fun x ↦ (Q x.val 0 0).re,
    Complex.continuous_re.comp ((hQ 0 0).continuous.comp continuous_subtypeVal)⟩
  obtain ⟨D, hD, hD₀⟩ := exists_average_defect E hV hfr hfr₀ χ.contDiff
    (hcov (u₀ - 2 * e) ⟨he₀, by linarith⟩) he₀ (by linarith : u₀ - 2 * e ≤ u₁ + 2 * e) he₁ hχ₀ q
  let A (j : Fin 4) (x : Carrier outer) : ℝ := (Matrix.trace (Q x.val * W j)).re
  have hA (j : Fin 4) : Continuous (A j) := Complex.continuous_re.comp
    ((contDiff_trace_mul_const hQ (W j)).continuous.comp continuous_subtypeVal)
  let R (j : Fin 4) (z : Circle × Carrier outer) : ℝ := weylMatrixTraceProbe P j (z.1, z.2)
  have hR (j : Fin 4) : Continuous (R j) := (hPs j).1.comp
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  have hi {G : Circle × (Carrier outer) → ℝ} (hG : Continuous G) (j : Fin 4) :
      Integrable G (E.ν j) := hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace G)
  have hpt (j : Fin 4) (z : Circle × Carrier outer) (hz : ‖z.2.val.2.2.1‖ = 1) :
      ‖A j z.2 - R j z + D j z‖ ≤ C₁ * η := by
    let k := fr z.2 * graphJoinCompactMagnitude z.2.val
    let Δ := averageDefect (V (Complex.arg z.1)) k j
    let n := (Matrix.trace (vanishClosePositionReadoutMatrix (T₀ z.2) (T₁ z.2) * W j)).re
    let t := (Matrix.trace (vanishCloseTransportMatrix (V (Complex.arg z.1)) k
      (T₀ z.2) (T₁ z.2) * W j)).re
    have h₁ : |A j z.2 - n| ≤ Ctr * η := by
      have h := htr (Q z.2.val) (vanishClosePositionReadoutMatrix (T₀ z.2) (T₁ z.2)) j
        (hQr z.2 hz)
      refine le_trans ?_ h
      change |(Matrix.trace (Q z.2.val * W j)).re - n| ≤ _
      rw [← Complex.sub_re]
      exact Complex.abs_re_le_norm _
    have h₂ : |R j z - t| ≤ Ctr * η := by
      have h := htr (P (z.1, z.2.val)) (vanishCloseTransportMatrix (V (Complex.arg z.1)) k
        (T₀ z.2) (T₁ z.2)) j (η := η) (by
          change ∀ i l, ‖_ - vanishCloseTransportMatrix _ (fr z.2 *
            graphJoinCompactMagnitude z.2.val) _ _ i l‖ ≤ η
          rw [hfκ]
          exact hPr z.1 z.2 hz)
      refine le_trans ?_ h
      change |(Matrix.trace (P (z.1, z.2.val) * W j)).re - t| ≤ _
      rw [← Complex.sub_re]
      exact Complex.abs_re_le_norm _
    have h₃ : t - n = T₀ z.2 * Δ := trace_transportMatrix_sub _ _ _ _ j
    have hq : |q z.2 - T₀ z.2| ≤ η := by
      have h := (Complex.abs_re_le_norm _).trans (hQr z.2 hz 0 0)
      rwa [positionReadout_zero_zero, Complex.sub_re, Complex.ofReal_re] at h
    have h₄ : |(q z.2 * χ z.2.val.2.2.2.1 - T₀ z.2) * Δ| ≤ η * K := by
      by_cases hw : vanishCloseFrozenMagnitude L Bcomp z.2.val ∈ Icc a d
      · have h1 := hχ₁ _ (hslot z.2 hw)
        rw [h1, mul_one, abs_mul]
        exact mul_le_mul hq (hdef z (by rw [h1]; exact one_ne_zero) j) (abs_nonneg _) hη.le
      · have hT : T₀ z.2 = 0 := hzero _ hw
        rw [hT, sub_zero] at hq ⊢
        by_cases h0 : χ z.2.val.2.2.2.1 = 0
        · rw [h0, mul_zero, zero_mul, abs_zero]
          exact mul_nonneg hη.le hK
        · rw [abs_mul]
          refine mul_le_mul ?_ (hdef z h0 j) (abs_nonneg _) hη.le
          rw [abs_mul, abs_of_nonneg χ.nonneg]
          exact (mul_le_of_le_one_right (abs_nonneg _) χ.le_one).trans hq
    have hDz : D j z = q z.2 * χ z.2.val.2.2.2.1 * Δ := hD j z
    have hsum : A j z.2 - R j z + D j z =
        (A j z.2 - n) - (R j z - t) + (q z.2 * χ z.2.val.2.2.2.1 - T₀ z.2) * Δ := by
      rw [hDz, sub_mul, ← h₃]
      ring
    rw [hsum, Real.norm_eq_abs, abs_le]
    obtain ⟨p₁, p₂⟩ := abs_le.mp h₁
    obtain ⟨p₃, p₄⟩ := abs_le.mp h₂
    obtain ⟨p₅, p₆⟩ := abs_le.mp h₄
    have hexp : C₁ * η = Ctr * η + Ctr * η + η * K := by
      change (2 * Ctr + K) * η = _
      ring
    rw [hexp]
    constructor <;> linarith only [p₁, p₂, p₃, p₄, p₅, p₆]
  have hdir (j : Fin 4) : ∀ᵐ z ∂E.ν j, ‖z.2.val.2.2.1‖ = 1 := by
    have h := S.vanishClose_ae_unit_direction_limit j
    rw [← E.map_snd j] at h
    exact ae_of_ae_map measurable_snd.aemeasurable h
  have hint (j : Fin 4) : (∫ z, A j z.2 ∂E.ν j) - (∫ z, R j z ∂E.ν j) + ∫ z, D j z ∂E.ν j =
      ∫ z, (A j z.2 - R j z + D j z) ∂E.ν j := by
    have hA' : Integrable (fun z : Circle × (Carrier outer) ↦ A j z.2) (E.ν j) :=
      hi ((hA j).comp continuous_snd) j
    have hd : Integrable (fun z : Circle × (Carrier outer) ↦ A j z.2 - R j z) (E.ν j) :=
      hA'.sub (hi (hR j) j)
    rw [integral_add hd (hi (D j).continuous j),
      integral_sub hA' (hi (hR j) j)]
  have hbound : |∑ j, ∫ z, A j z.2 ∂E.ν j| ≤ C₁ * η * N + η := by
    have hs : (∑ j, ∫ z, A j z.2 ∂E.ν j) - (∑ j, ∫ z, R j z ∂E.ν j) =
        ∑ j, ∫ z, (A j z.2 - R j z + D j z) ∂E.ν j := by
      simp only [← hint, Finset.sum_add_distrib, Finset.sum_sub_distrib, hD₀, add_zero]
    have hs' : |∑ j, ∫ z, (A j z.2 - R j z + D j z) ∂E.ν j| ≤ C₁ * η * N := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦
        norm_integral_le_of_norm_le_const ((hdir j).mono fun z hz ↦ hpt j z hz)
    have hP' : |∑ j, ∫ z, R j z ∂E.ν j| ≤ η := hPlim
    rw [← hs] at hs'
    obtain ⟨p₁, p₂⟩ := abs_le.mp hs'
    obtain ⟨p₃, p₄⟩ := abs_le.mp hP'
    rw [abs_le]
    constructor <;> linarith only [p₁, p₂, p₃, p₄]
  -- the limit of the slow pairing
  have hlim := (Complex.continuous_re.tendsto _).comp (S.tendsto_vanishClosePairing hQ)
  have hre : (∑ j, ∫ x : Carrier outer, Matrix.trace (Q x.val * W j) ∂S.μ j).re =
      ∑ j, ∫ z, A j z.2 ∂E.ν j := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hc : Continuous fun x : Carrier outer ↦ Matrix.trace (Q x.val * W j) :=
      (contDiff_trace_mul_const hQ (W j)).continuous.comp continuous_subtypeVal
    have hci : Integrable (fun x : Carrier outer ↦ Matrix.trace (Q x.val * W j)) (S.μ j) :=
      hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    refine (Complex.reCLM.integral_comp_comm hci).symm.trans ?_
    change ∫ x, A j x ∂S.μ j = _
    rw [← E.map_snd j]
    exact integral_map measurable_snd.aemeasurable (hA j).aestronglyMeasurable
  have hlt : |(∑ j, ∫ x : Carrier outer, Matrix.trace (Q x.val * W j) ∂S.μ j).re| <
      (C₁ * N + 2) * η := by
    rw [hre]
    refine hbound.trans_lt ?_
    have h : (C₁ * N + 2) * η = C₁ * η * N + η + η := by ring
    rw [h]
    linarith only [hη]
  exact (hlim.abs.eventually (gt_mem_nhds hlt)).mono fun m hm ↦ hm.le

/-- (8.13): the windowed two-measure identity of the actual failure sequence from its two
finite-scale statements, the covariance and the balance of the scalar test times `𝖩`. -/
theorem vanishClose_positionWindowLaw_of_transport
    (E : VanishCloseGapFastExtraction ho Bcomp phase H θ Z Y S.μ)
    (L : GraphJoinPlateauLimitSymbols (outer + 1)) (hB : Continuous Bcomp) {κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, κ₀ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (p, y) x))
    {V : C(ℝ, ℝ)} (hV : Periodic V (2 * Real.pi))
    (hcov : ∀ s ∈ Ioo (0 : ℝ) 1, VanishClosePositiveSlotCovariance V ho Bcomp phase H θ Z Y
      (vanishCloseGapFrequencyRatio L Bcomp) (fun _ ↦ 1) s) {δ' c' : ℝ}
    {b : ℝ} (hb : 0 < b)
    (htrans : VanishClosePrelimitTransport V ho Bcomp phase H θ Z Y L δ' c' b) :
    vanishCloseWindowSignedLawAbove b (L.field δ' c')
      (logFaceRescaledMeasure (S.μ 0) (graphJoinFiniteLogFace outer) (fun x ↦
        graphJoinRayCoordinates (vanishCloseFrozenMagnitude L Bcomp) x.val) fun _ ↦ 1)
      (logFaceRescaledMeasure S.μPlus (graphJoinFiniteLogFace outer) (fun x ↦
        graphJoinRayCoordinates (vanishCloseFrozenMagnitude L Bcomp) x.val) fun _ ↦ 1)
      (logFaceRescaledMeasure S.μMinus (graphJoinFiniteLogFace outer) (fun x ↦
        graphJoinRayCoordinates (vanishCloseFrozenMagnitude L Bcomp) x.val) fun _ ↦ 1) :=
  fun _ _ ha _ hf hf₀ ↦ S.vanishClose_window_identity_of_pairings L hB hκ₀ hell
    (hb.trans_le ha) hf hf₀ (S.vanishClose_window_pairings_of_transport E L hB hκ₀ hell hV hcov
      htrans ha (hb.trans_le ha) hf hf₀)

end GraphJoinFailureSequence

/-- Step 1 of the proof of Proposition 8.1 above the first instability band, for the actual failure
sequence, from its two finite-scale statements: the covariance on each range of positive slots, and
the balance of a scalar test times `𝖩` above the magnitude `b`. The constants `C₀` and `M` and the
lower bound for the exponent come first, and `n₁ ≤ max (1/π) (M b)`. The other hypotheses are the
support in the ball of the tests and the class (i) estimates of Proposition 7.1. -/
theorem exists_vanishClosePairing_finite_face_null_of_transport :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ M : ℝ, 1 ≤ M ∧ ∃ p₀ : ℕ, 3 ≤ p₀ ∧
      ∀ {p : ℕ} {P v : ℝ → ℝ}, Odd p → p₀ ≤ p → (∀ t, HasDerivAt P (v t) t) →
        (∀ t, HasDerivAt v (-(P t ^ p)) t) → 0 < P 0 → v 0 = 0 →
        IsLeast {r : ℝ | 0 < r ∧ Periodic P r} (2 * Real.pi) →
        ∀ hVc : Continuous fun t ↦ (p : ℝ) * P t ^ (p - 1),
        ∀ {outer : ℝ} {ho : 0 < outer} (L : GraphJoinPlateauLimitSymbols (outer + 1))
          {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ₀ : ℝ},
          Continuous Bcomp → 0 < κ₀ →
          (∀ q ∈ weylPhaseTorus, ∀ y x, κ₀ * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (q, y) x)) →
          ∀ {b : ℝ}, 0 < b → ∃ n₁ ∈ Icc (1 / (3 * Real.pi)) (max (1 / Real.pi) (M * b)),
          ∀ {δ h₀ c₀ c₁ a : ℝ} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
            {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
            {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
            (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer ho rate L₁ L₂ Bcomp F g)
            {phase : ℕ → ℝ → WeylPhaseAmbient} {H : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → Circle}
            {Z Y : ℕ → ST → ℂ} (_ : VanishCloseGapFastExtraction ho Bcomp phase H θ Z Y S.μ)
            {δ' c' : ℝ}, δ' < 2 * c' →
            (∀ s ∈ Ioo (0 : ℝ) 1, VanishClosePositiveSlotCovariance
              ⟨fun t ↦ (p : ℝ) * P t ^ (p - 1), hVc⟩ ho Bcomp phase H θ Z Y
                (vanishCloseGapFrequencyRatio L Bcomp) (fun _ ↦ 1) s) →
            VanishClosePrelimitTransport ⟨fun t ↦ (p : ℝ) * P t ^ (p - 1), hVc⟩ ho Bcomp
              phase H θ Z Y L δ' c' b →
            (∀ᵐ x ∂(S.μPlus + S.μMinus), ‖x.val.2.1‖ ≤ outer) →
            (∀ lo hi, 0 < lo → lo ≤ hi → hi ≤ M * lo →
              vanishCloseControlledBoxGeometry (L.mono (le_add_of_nonneg_right zero_le_one) :
                GraphJoinPlateauLimitSymbols outer) δ' C₀ lo hi) →
            (S.μPlus + S.μMinus) {x | x ∈ graphJoinFiniteLogFace outer ∧
              n₁ ≤ vanishCloseFrozenMagnitude L Bcomp x.val} = 0 := by
  obtain ⟨C₀, hC₀, M, hM, p₀, hp₀, h⟩ := exists_vanishClosePairing_finite_face_null
  refine ⟨C₀, hC₀, M, hM, p₀, hp₀, ?_⟩
  intro p P v hp hpp hP hv hP₀ hv₀ hleast hVc outer ho L Bcomp κ₀ hB hκ₀ hell b hb
  obtain ⟨n₁, hn₁, a₀, ha₀, h⟩ := h hp hpp hP hv hP₀ hv₀ hleast hVc (ho := ho) L hB hκ₀ hell hb
  refine ⟨n₁, hn₁, ?_⟩
  intro δ h₀ c₀ c₁ a rate L₁ L₂ F g S phase H θ Z Y E δ' c' hc hcov htrans hball hpath
  have hV : Periodic (fun t ↦ (p : ℝ) * P t ^ (p - 1)) (2 * Real.pi) := fun t ↦ by
    simp only [hleast.1.2 t]
  exact h S E hc (hcov a₀ ha₀) hball
    (S.vanishClose_positionWindowLaw_of_transport E L hB hκ₀ hell
      (V := ⟨fun t ↦ (p : ℝ) * P t ^ (p - 1), hVc⟩) hV hcov hb htrans) hpath

end NLW
