module

public import NLW.Acoustic.SeedTrialOpOuterParts
public import NLW.Acoustic.SeedTrialOpAverage
import NLW.Acoustic.ShiftedInteriorEndpointBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The coefficients of the trial operator in the outer chart

Proof of Lemma 6.2 on the outer interval. In the scaled chart the principal coefficients are
evaluated at the trial endpoint and the first variation is taken with the known second jet; its
average on the trial segment is not taken in this file (see `SeedTrialOpPair.average`). The
coefficients of two systems and their difference have polynomial bounds in fixed derivatives. The
systems may differ in the trial field, in the base jets and in the parameter `α`.
-/

public section

open Filter Set MeasureTheory
open scoped Topology Interval ContDiff

namespace NLW

open ScaledAcousticJet

/-- The principal part of the scaled residual through the reciprocals of its
denominators. -/
theorem acousticOuterPrincipal_eq (α L κ : ℝ) (X : AcousticOuterFirstJet)
    (K : AcousticOuterSecondJet) :
    acousticOuterPrincipal α L κ X K =
      κ * K 0 + 1 / 2 * (angularCoeff α L κ * (K 7 + K 9)) -
        (1 - α * (κ * X.1)) * (((acousticOuterJet X K).numeratorκ α L κ -
          (acousticOuterJet X 0).numeratorκ α L κ) * (acousticOuterNumerator α L κ X)⁻¹) +
        α * (1 / 2 * (angularCoeff α L κ * ((acousticOuterJet X K).gradGNumerator α L κ *
          (acousticOuterNumerator α L κ X)⁻¹))) +
        1 / 2 * ((1 + 2 * α) * ((acousticOuterJet X K).numeratorA α L κ *
            (acousticOuterSlope α X)⁻¹ -
          α * (K 2 * (acousticOuterNumerator α L κ X *
            ((acousticOuterSlope α X)⁻¹ * (acousticOuterSlope α X)⁻¹))))) := by
  rw [acousticOuterPrincipal, acousticOuterResidual_eq, acousticOuterResidual_eq]
  have h1 : (acousticOuterJet X 0).gradGNumerator α L κ = 0 := by
    simp [gradGNumerator_acousticOuterJet]
  have h2 : (acousticOuterJet X 0).numeratorA α L κ = 0 := by
    simp [numeratorA_acousticOuterJet]
  rw [h1, h2]
  simp only [Pi.zero_apply, div_eq_mul_inv, pow_two, mul_inv]
  ring

/-- The first variation through the reciprocals of the denominators. -/
theorem seedTrialOpOuterVar_eq (α L κ : ℝ) (X q : AcousticOuterFirstJet)
    (H : AcousticOuterSecondJet) :
    seedTrialOpOuterVar α L κ 0 X q H =
      (α - 2 * (α * (L * (κ * (chartDenom α L κ)⁻¹)))) * q.1 +
        α * (κ * (q.1 * ((acousticOuterJet X H).numeratorκ α L κ *
          (acousticOuterNumerator α L κ X)⁻¹))) -
        (1 - α * (κ * X.1)) * ((seedTrialOpNumeratorRadialVar α L κ X q H *
            acousticOuterNumerator α L κ X -
          (acousticOuterJet X H).numeratorκ α L κ * seedTrialOpNumeratorVar α L κ X q) *
            ((acousticOuterNumerator α L κ X)⁻¹ * (acousticOuterNumerator α L κ X)⁻¹)) +
        α * (1 / 2 * (angularCoeff α L κ * ((seedTrialOpGradNumeratorVar α L κ X q H *
            acousticOuterNumerator α L κ X -
          (acousticOuterJet X H).gradGNumerator α L κ * seedTrialOpNumeratorVar α L κ X q) *
            ((acousticOuterNumerator α L κ X)⁻¹ * (acousticOuterNumerator α L κ X)⁻¹)))) +
        1 / 2 * ((1 + 2 * α) * ((seedTrialOpNumeratorTimeVar α L κ q H * acousticOuterSlope α X -
            (acousticOuterJet X H).numeratorA α L κ * (α * q.2.1)) *
              ((acousticOuterSlope α X)⁻¹ * (acousticOuterSlope α X)⁻¹) -
          α * (H 2 * ((seedTrialOpNumeratorVar α L κ X q * (acousticOuterSlope α X *
              acousticOuterSlope α X) -
            acousticOuterNumerator α L κ X * (2 * (acousticOuterSlope α X * (α * q.2.1)))) *
              (((acousticOuterSlope α X)⁻¹ * (acousticOuterSlope α X)⁻¹) *
                ((acousticOuterSlope α X)⁻¹ * (acousticOuterSlope α X)⁻¹)))))) := by
  simp only [seedTrialOpOuterVar, zero_mul, add_zero, div_eq_mul_inv, pow_two, mul_inv]
  ring

section

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

private theorem half_pair {m : ℕ} {Λ η α α' L : ℝ} (s : SeedTrialOpOuterScale m Λ η α α' L)
    (x : D) : SeedTrialOpPair m Λ η 0 (fun _ : D => (1 / 2 : ℝ)) (fun _ => 1 / 2) x :=
  s.test_pair (by norm_num [abs_of_pos]) x

private theorem lapse_pair {m : ℕ} {Λ η α α' L : ℝ} (s : SeedTrialOpOuterScale m Λ η α α' L)
    (x : D) : SeedTrialOpPair m Λ η 4 (fun _ : D => 1 + 2 * α) (fun _ => 1 + 2 * α') x :=
  (s.add (s.test_pair (c := 1) (by norm_num) x)
    (s.mul (s.const_pair (c := 2) (by norm_num [abs_of_pos]) x) (s.alpha_pair x))).mono
      (one_le_two.trans s.two_le) s.eta (by omega)

/-- The principal coefficients of the scaled equation at the trial endpoint. -/
theorem exists_seedTrialOp_outerPrincipal_pair (m j k : ℕ) : ∃ N : ℕ,
    ∀ {Λ η α α' L : ℝ} {κ : D → ℝ} {X X' : D → AcousticOuterFirstJet}
      {H H' : D → AcousticOuterSecondJet} {q : D → AcousticOuterFirstJet}
      {K : D → AcousticOuterSecondJet} {x : D},
    SeedTrialOpOuterData m j k Λ η α α' L κ X X' H H' x → SeedTrialOpOuterTest m k Λ q K x →
    SeedTrialOpPair m Λ η N (fun y => acousticOuterPrincipal α L (κ y) (X y) (K y))
      (fun y => acousticOuterPrincipal α' L (κ y) (X' y) (K y)) x := by
  obtain ⟨B, hB⟩ := exists_seedTrialOp_angular_pair (D := D) m k
  obtain ⟨N₀, hN₀⟩ := exists_seedTrialOp_numerator_pair (D := D) m k
  obtain ⟨N₁, hN₁⟩ := exists_seedTrialOp_numeratorInv_pair (D := D) m k j
  obtain ⟨W, hW⟩ := exists_seedTrialOp_slopeInv_pair (D := D) m k
  obtain ⟨R, hR⟩ := exists_seedTrialOp_numeratorRadial_pair (D := D) m j k
  obtain ⟨T, hT⟩ := exists_seedTrialOp_numeratorTime_pair (D := D) m j k
  obtain ⟨G, hG⟩ := exists_seedTrialOp_gradNumerator_pair (D := D) m j k
  apply Exists.intro
  intro Λ η α α' L κ X X' H H' q K x h hK
  have s := h.scale
  have t := fun i => SeedTrialOpPair.same (hK.second i) s.nonneg s.eta
  have one := s.test_pair (c := 1) (by norm_num) x
  have hb := hB s h.height h.gap.chart h.gap'.chart
  have hn := hN₀ s h.height h.first h.gap h.gap'
  have hi := hN₁ s h.height h.first h.gap h.gap'
  have hw := hW s h.first h.gap.slope h.gap'.slope
  have hT' := h.withTest hK
  have hz : SeedTrialOpJet m (fun _ : D => (0 : ℝ)) x (Λ ^ k) :=
    SeedTrialOpJet.const (by rw [abs_zero]; exact pow_nonneg s.nonneg k)
  have h0 := h.withTest (q := fun _ => 0) (K := fun _ => 0) ⟨hz, hz, hz, hz, fun _ => hz⟩
  simp only [acousticOuterPrincipal_eq]
  exact s.add (s.add (s.sub (s.add (s.mul h.height_pair (t 0))
      (s.mul (half_pair s x) (s.mul hb (s.add (t 7) (t 9)))))
    (s.mul (s.sub one (s.mul (s.alpha_pair x) (s.mul h.height_pair h.first.radial)))
      (s.mul (s.sub (hR hT') (hR h0)) hi)))
    (s.mul (s.alpha_pair x) (s.mul (half_pair s x) (s.mul hb (s.mul (hG hT') hi)))))
    (s.mul (half_pair s x) (s.mul (lapse_pair s x) (s.sub (s.mul (hT hT') hw)
      (s.mul (s.alpha_pair x) (s.mul (t 2) (s.mul hn (s.mul hw hw)))))))

/-- The coefficients of the first variation of the scaled equation, with the
second jet of the base fixed. -/
theorem exists_seedTrialOp_outerVariation_pair (m j k : ℕ) : ∃ N : ℕ,
    ∀ {Λ η α α' L : ℝ} {κ : D → ℝ} {X X' : D → AcousticOuterFirstJet}
      {H H' : D → AcousticOuterSecondJet} {q : D → AcousticOuterFirstJet}
      {K : D → AcousticOuterSecondJet} {x : D},
    SeedTrialOpOuterData m j k Λ η α α' L κ X X' H H' x → SeedTrialOpOuterTest m k Λ q K x →
    SeedTrialOpPair m Λ η N (fun y => seedTrialOpOuterVar α L (κ y) 0 (X y) (q y) (H y))
      (fun y => seedTrialOpOuterVar α' L (κ y) 0 (X' y) (q y) (H' y)) x := by
  obtain ⟨C, hC⟩ := exists_seedTrialOp_chart_pair (D := D) m k
  obtain ⟨B, hB⟩ := exists_seedTrialOp_angular_pair (D := D) m k
  obtain ⟨N₀, hN₀⟩ := exists_seedTrialOp_numerator_pair (D := D) m k
  obtain ⟨N₁, hN₁⟩ := exists_seedTrialOp_numeratorInv_pair (D := D) m k j
  obtain ⟨W, hW⟩ := exists_seedTrialOp_slopeInv_pair (D := D) m k
  obtain ⟨R, hR⟩ := exists_seedTrialOp_numeratorRadial_pair (D := D) m j k
  obtain ⟨T, hT⟩ := exists_seedTrialOp_numeratorTime_pair (D := D) m j k
  obtain ⟨G, hG⟩ := exists_seedTrialOp_gradNumerator_pair (D := D) m j k
  obtain ⟨V, hV⟩ := exists_seedTrialOp_numeratorVar_pair (D := D) m j k
  obtain ⟨R', hR'⟩ := exists_seedTrialOp_numeratorRadialVar_pair (D := D) m j k
  obtain ⟨T', hT'⟩ := exists_seedTrialOp_numeratorTimeVar_pair (D := D) m j k
  obtain ⟨G', hG'⟩ := exists_seedTrialOp_gradNumeratorVar_pair (D := D) m j k
  apply Exists.intro
  intro Λ η α α' L κ X X' H H' q K x h hK
  have s := h.scale
  have a := s.alpha_pair x
  have q₀ := SeedTrialOpPair.same hK.radial s.nonneg s.eta
  have q₁ := SeedTrialOpPair.same hK.time s.nonneg s.eta
  have one := s.test_pair (c := 1) (by norm_num) x
  have two := s.const_pair (c := 2) (by norm_num [abs_of_pos]) x
  have hd := hC s h.height h.gap.chart h.gap'.chart
  have hb := hB s h.height h.gap.chart h.gap'.chart
  have hn := hN₀ s h.height h.first h.gap h.gap'
  have hi := hN₁ s h.height h.first h.gap h.gap'
  have hw := hW s h.first h.gap.slope h.gap'.slope
  have hs := seedTrialOp_slope_pair s h.first
  have hv := hV h hK
  have hw2 := s.mul hw hw
  simp only [seedTrialOpOuterVar_eq]
  exact s.add (s.add (s.sub (s.add
      (s.mul (s.sub a (s.mul two (s.mul a (s.mul (s.scale_pair x) (s.mul h.height_pair hd))))) q₀)
      (s.mul a (s.mul h.height_pair (s.mul q₀ (s.mul (hR h) hi)))))
    (s.mul (s.sub one (s.mul a (s.mul h.height_pair h.first.radial)))
      (s.mul (s.sub (s.mul (hR' h hK) hn) (s.mul (hR h) hv)) (s.mul hi hi))))
    (s.mul a (s.mul (half_pair s x) (s.mul hb
      (s.mul (s.sub (s.mul (hG' h hK) hn) (s.mul (hG h) hv)) (s.mul hi hi))))))
    (s.mul (half_pair s x) (s.mul (lapse_pair s x) (s.sub
      (s.mul (s.sub (s.mul (hT' h hK) hs) (s.mul (hT h) (s.mul a q₁))) hw2)
      (s.mul a (s.mul (h.second 2) (s.mul (s.sub (s.mul hv (s.mul hs hs))
        (s.mul hn (s.mul two (s.mul hs (s.mul a q₁))))) (s.mul hw2 hw2)))))))

end

end NLW
