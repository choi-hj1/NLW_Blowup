module

public import NLW.Radial.BallForcingDensity
public import NLW.Radial.ComplexModeReconstruction
public import NLW.Radial.ShellModeContinuation

import all NLW.Radial.BallForcingDensity
import all NLW.Radial.ComplexModeReconstruction
import all NLW.Radial.SolidHarmonicDensity
import NLW.Angular.HeatPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Ring

/-! # Dirichlet reconstruction of matched radial Fourier pairs -/

public section

open Set MeasureTheory
open scoped ContDiff ComplexConjugate BigOperators

namespace NLW

/-- Smooth shell coefficients and forcing give smooth position and flux up to both ends. -/
theorem IsComplexShellMode.contDiffOn {a c : ℝ} {P : ℝ → ℝ}
    {D : ℂ} {V g F J : ℝ → ℂ}
    (hs : IsComplexShellMode a c P D V g F J) (hac : a < c)
    (hP : ContDiffOn ℝ ∞ P (Icc a c)) (hP₀ : ∀ x ∈ Icc a c, P x ≠ 0)
    (hV : ContDiffOn ℝ ∞ V (Icc a c)) (hg : ContDiffOn ℝ ∞ g (Icc a c)) :
    ContDiffOn ℝ ∞ F (Icc a c) ∧ ContDiffOn ℝ ∞ J (Icc a c) := by
  have hs₀ := uniqueDiffOn_Icc hac
  have hF : DifferentiableOn ℝ F (Icc a c) :=
    fun x hx => (hs.hasDerivWithinAt_position x hx).differentiableWithinAt
  have hJ : DifferentiableOn ℝ J (Icc a c) :=
    fun x hx => (hs.hasDerivWithinAt_flux x hx).differentiableWithinAt
  have eF : EqOn (derivWithin F (Icc a c)) (fun x => J x / (P x : ℂ)) (Icc a c) :=
    fun x hx => (hs.hasDerivWithinAt_position x hx).derivWithin (hs₀ x hx)
  have eJ : EqOn (derivWithin J (Icc a c))
      (fun x => g x - D * (J x / (P x : ℂ)) + V x * F x) (Icc a c) :=
    fun x hx => (hs.hasDerivWithinAt_flux x hx).derivWithin (hs₀ x hx)
  have hNat (n : ℕ) :
      ContDiffOn ℝ n F (Icc a c) ∧ ContDiffOn ℝ n J (Icc a c) := by
    induction n with
    | zero =>
      exact ⟨contDiffOn_zero.mpr hF.continuousOn, contDiffOn_zero.mpr hJ.continuousOn⟩
    | succ n ih =>
      have hn : (n : ℕ∞ω) ≤ ∞ := by simp
      have hPC : ContDiffOn ℝ n (fun x => (P x : ℂ)) (Icc a c) :=
        (Complex.ofRealCLM.contDiff.comp_contDiffOn hP).of_le hn
      have hdiv : ContDiffOn ℝ n (fun x => J x / (P x : ℂ)) (Icc a c) := by
        simp only [div_eq_mul_inv]
        exact ih.2.mul (hPC.inv fun x hx => Complex.ofReal_ne_zero.mpr (hP₀ x hx))
      have hrhs := ((hg.of_le hn).sub ((contDiffOn_const (c := D)).mul hdiv)).add
        ((hV.of_le hn).mul ih.1)
      rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin hs₀,
        contDiffOn_succ_iff_derivWithin hs₀]
      exact ⟨⟨hF, by simp, hdiv.congr eF⟩, ⟨hJ, by simp, hrhs.congr eJ⟩⟩
  rw [contDiffOn_infty, contDiffOn_infty]
  exact ⟨fun n => (hNat n).1, fun n => (hNat n).2⟩

/-- The normalized period-one torus velocity for the physical time flow. -/
@[expose] noncomputable def ballPhysicalTorusVelocity (Ω : ℝ × ℝ) (ε : ℝ) : ℝ × ℝ :=
  (Ω.1 / (2 * Real.pi * ε), Ω.2 / (2 * Real.pi * ε))

/-- The physical frequency of a normalized two-circle character. -/
@[expose] noncomputable def matchedBallFrequency (m : ℤ × ℤ) (Ω : ℝ × ℝ) (ε : ℝ) : ℝ :=
  ((m.1 : ℝ) * Ω.1 + (m.2 : ℝ) * Ω.2) / ε

/-- The period-one characters pull back to physical frequency (m·Ω)/ε. -/
theorem ballTimeCharacter_physicalFlow (m : ℤ × ℤ) (Ω : ℝ × ℝ) {ε : ℝ}
    (hε : ε ≠ 0) (t : ℝ) :
    ballTimeCharacter m (outerPhaseShift (ballPhysicalTorusVelocity Ω ε) t) =
      acousticTimeCharacter (matchedBallFrequency m Ω ε) t := by
  rw [ballTimeCharacter_outerPhaseShift, acousticTimeCharacter, matchedBallFrequency]
  congr 2
  apply congrArg (Complex.I * ·)
  apply congrArg Complex.ofReal
  unfold ballPhysicalTorusVelocity
  field_simp [Real.pi_ne_zero, hε]

/-- A conjugate Fourier pair on the normalized torus, with real angular factor. -/
@[expose] noncomputable def matchedTorusPair (m : ℤ × ℤ) (θ : OuterTorus) (Y : ℝ) (z : ℂ) : ℝ :=
  Y * (2 * (ballTimeCharacter m θ * z).re)

/-- The complex expression for a torus pair equals its real reconstruction. -/
theorem ofReal_matchedTorusPair (m : ℤ × ℤ) (θ : OuterTorus) (Y : ℝ) (z : ℂ) :
    (matchedTorusPair m θ Y z : ℂ) =
      (Y : ℂ) * (ballTimeCharacter m θ * z + conj (ballTimeCharacter m θ * z)) := by
  rw [Complex.add_conj, matchedTorusPair, Complex.ofReal_mul]

/-- The transition factor implements the inverse time shift and scalar conjugation. -/
theorem ballToShellMode_pair (ν t ξ Y : ℝ) (d H : ℝ → ℝ) (z : ℂ) :
    Y * (2 * (acousticTimeCharacter ν t * (ballToShellModeFactor ν d H ξ * z)).re) =
      d ξ * (Y * (2 * (acousticTimeCharacter ν (t - H ξ) * z).re)) := by
  have e : acousticTimeCharacter ν t * (ballToShellModeFactor ν d H ξ * z) =
      (d ξ : ℂ) * (acousticTimeCharacter ν (t - H ξ) * z) := by
    rw [ballToShellModeFactor, acousticTimeCharacter, acousticTimeCharacter, complex_mode_inverse_shift]
    ring
  rw [e, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- The shell PDE in a separated mode, including endpoint derivatives. -/
theorem IsComplexShellMode.hasDerivWithinAt_physicalFlux
    {a c ε ν s B Rstar : ℝ} {l : ℕ} {P b q : ℝ → ℝ} {g F J : ℝ → ℂ}
    (hs : IsComplexShellMode a c P (shellFourierDrift ε ν s B)
      (shellFourierPotential l Rstar b q) g F J) (hac : a < c)
    (hP₀ : ∀ x ∈ Icc a c, P x ≠ 0) {x : ℝ} (hx : x ∈ Icc a c) :
    HasDerivWithinAt (fun y => (P y : ℂ) * derivWithin F (Icc a c) y)
      (g x - shellFourierDrift ε ν s B * derivWithin F (Icc a c) x +
        shellFourierPotential l Rstar b q x * F x) (Icc a c) x := by
  have e (y : ℝ) (hy : y ∈ Icc a c) :
      derivWithin F (Icc a c) y = J y / (P y : ℂ) :=
    (hs.hasDerivWithinAt_position y hy).derivWithin (uniqueDiffOn_Icc hac y hy)
  rw [e x hx]
  have hEq : EqOn (fun y => (P y : ℂ) * derivWithin F (Icc a c) y) J (Icc a c) := by
    intro y hy
    change (P y : ℂ) * derivWithin F (Icc a c) y = J y
    rw [e y hy, mul_comm, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hP₀ y hy))]
  exact (hs.hasDerivWithinAt_flux x hx).congr hEq (hEq hx)

section Dirichlet

variable {l : ℕ} {R α ν dξ Hξ ε K xMinus xc s B Rstar : ℝ}
variable {v P b q : ℝ → ℝ} {h g : ℝ → ℂ}

local notation "D" => shellFourierDrift ε ν s B
local notation "V" => shellFourierPotential l Rstar b q
local notation "C₁" => ballFourierC₁ α ν v
local notation "C₀" => ballFourierC₀ l α ν v

/-- The affine correction of a forced zero shot by a homogeneous unit shot
imposes zero Dirichlet data given the nonzero homogeneous Dirichlet trace. -/
theorem exists_matchedBallShellMode_zero_dirichlet
    (hR : 0 < R) (hx : xMinus ≤ xc)
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v)
    (hw : ∀ ξ ∈ Icc (-R) R, 1 - v ξ ^ 2 ≠ 0)
    (ha : ∀ ξ ∈ Icc (-R) R, radialA α (v ξ) ≠ 0)
    (hh : ContDiffOn ℝ ∞ h (Icc (-R) R)) (he : Function.Even h)
    (hP : ContinuousOn P (Icc xMinus xc))
    (hP₀ : ∀ x ∈ Icc xMinus xc, P x ≠ 0)
    (hb : ContinuousOn b (Icc xMinus xc)) (hq : ContinuousOn q (Icc xMinus xc))
    (hg : ContinuousOn g (Icc xMinus xc))
    {O : Set ℝ} {κ d H χ : ℝ → ℝ} (hmap : MapsTo χ O (Icc xMinus xc))
    (hsource : EqOn (g ∘ χ) (ballToShellModeSource ε ν κ d H
      (fun ξ => radialA α (v ξ) * (ξ : ℂ) ^ l * h ξ)) O)
    (htrace : ∃ u p F J,
      IsComplexRegularCenterSolution l R 1 0 C₁ C₀ u p ∧
      IsMatchedShellMode l ν R dξ Hξ ε K xMinus xc P D V 0 u p F J ∧ F xMinus ≠ 0) :
    ∃ a u p F J,
      IsComplexRegularCenterSolution l R a h C₁ C₀ u p ∧
      IsMatchedShellMode l ν R dξ Hξ ε K xMinus xc P D V g u p F J ∧
      ContDiffOn ℝ ∞ u (Icc (-R) R) ∧ ContDiffOn ℝ ∞ p (Icc (-R) R) ∧
      F xMinus = 0 := by
  obtain ⟨u₁, p₁, F₁, J₁, hu₁, hF₁, ht⟩ := htrace
  obtain ⟨u₀, p₀, F₀, J₀, hu₀, hF₀, _⟩ :=
    exists_matchedBallShellMode (dξ := dξ) (Hξ := Hξ) (K := K) (s := s) (B := B)
      (Rstar := Rstar) hR hx 0 hv ho hw ha hh he hP hP₀ hb hq hg hmap hsource
  let a := -F₀ xMinus / F₁ xMinus
  obtain ⟨u, p, F, J, hu, hF, hus, hps, _⟩ :=
    exists_matchedBallShellMode (dξ := dξ) (Hξ := Hξ) (K := K) (s := s) (B := B)
      (Rstar := Rstar) hR hx a hv ho hw ha hh he hP hP₀ hb hq hg hmap hsource
  have hV : ContinuousOn V (Icc xMinus xc) :=
    Complex.continuous_ofReal.comp_continuousOn
      ((((hb.mul continuousOn_const).mul continuousOn_const).div_const _).add hq)
  obtain ⟨hc₁, hc₀⟩ := contDiffOn_ballFourierCoefficients (ν := ν) l hv hw ha
  refine ⟨a, u, p, F, J, hu, hF, hus, hps, ?_⟩
  rw [matchedShellMode_dirichlet_trace_affine hR hx hh.continuousOn hc₁.continuousOn
    hc₀.continuousOn hP hP₀ hV hu₀ hu₁ hu hF₀ hF₁ hF]
  dsimp only [a]
  rw [div_mul_cancel₀ _ ht, add_neg_cancel]

end Dirichlet

/-- The opposite period-one torus mode is exactly the conjugated character. -/
theorem ballTimeCharacter_opposite (m : ℤ × ℤ) (θ : OuterTorus) :
    ballTimeCharacter (-m.1, -m.2) θ = conj (ballTimeCharacter m θ) := by
  simp only [ballTimeCharacter_apply, AddCircle.fourier_neg, map_mul]

/-- A finite conjugate sum is the real torus field formed from its representative modes. -/
theorem ofReal_sum_matchedTorusPair {ι : Type*} (S : Finset ι)
    (m : ι → ℤ × ℤ) (θ : OuterTorus) (Y : ι → ℝ) (z : ι → ℂ) :
    ((∑ i ∈ S, matchedTorusPair (m i) θ (Y i) (z i) : ℝ) : ℂ) =
      ∑ i ∈ S, (Y i : ℂ) *
        (ballTimeCharacter (m i) θ * z i +
          ballTimeCharacter (-(m i).1, -(m i).2) θ * conj (z i)) := by
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [ofReal_matchedTorusPair, ballTimeCharacter_opposite, map_mul]

/-- The physical shell abscissa at the interface takes the prescribed value. -/
theorem IsMatchedShellMode.physical_value_match
    {l : ℕ} {α L ν R dξ Hξ ε K xMinus : ℝ} {P : ℝ → ℝ}
    {D : ℂ} {V g u p F J : ℝ → ℂ} {d H : ℝ → ℝ}
    (hm : IsMatchedShellMode l ν R dξ Hξ ε K xMinus ((K - 1) / ε) P D V g u p F J)
    (hK₀ : radialKappa α L R = K) (hd₀ : d R = 1) (hH₀ : H R = 0) :
    F ((radialKappa α L R - 1) / ε) =
      ballToShellModeFactor ν d H R * ((R : ℂ) ^ l * u R) := by
  rw [hK₀, hm.value_match, ballToShellModeFactor, hd₀, hH₀]
  simp only [Complex.ofReal_zero, Complex.ofReal_one, mul_zero, Complex.exp_zero, one_mul]

/-- In the common shell coordinates the physical ball pair and shell pair
have equal values and a single radial derivative at the interface, for every
torus point and spherical direction. -/
theorem IsMatchedShellMode.physical_pair_paste
    {l : ℕ} {α L ν R ε K B A vR xMinus : ℝ} {P d H : ℝ → ℝ}
    {D : ℂ} {V g u p F J : ℝ → ℂ} {inner outer : Set ℝ}
    (hm : IsMatchedShellMode l ν R ((Real.cosh R / Real.sinh R - B) / A)
      (((1 + 2 * α) * vR - Real.sqrt (1 + 2 * α)) / A)
      ε K xMinus ((K - 1) / ε) P D V g u p F J)
    (hK₀ : radialKappa α L R = K) (hxc : xMinus ≤ (K - 1) / ε)
    (hε : ε ≠ 0) (hK : K ≠ 0) (hP : P ((K - 1) / ε) ≠ 0)
    (hd₀ : d R = 1) (hH₀ : H R = 0)
    (hd : HasDerivWithinAt d ((Real.cosh R / Real.sinh R - B) / A) inner R)
    (hH : HasDerivWithinAt H (((1 + 2 * α) * vR - Real.sqrt (1 + 2 * α)) / A) inner R)
    (hu : HasDerivWithinAt u (p R) inner R)
    (hmaps : MapsTo (fun ξ => (radialKappa α L ξ - 1) / ε) outer
      (Icc xMinus ((K - 1) / ε))) (hi : inner ⊆ Iic R) (ho : outer ⊆ Ici R)
    (m : ℤ × ℤ) (θ : OuterTorus) (Y : ℝ) :
    let χ := fun ξ => (radialKappa α L ξ - 1) / ε
    let left := fun ξ => ballToShellModeFactor ν d H ξ * ((ξ : ℂ) ^ l * u ξ)
    matchedTorusPair m θ Y (F (χ R)) = matchedTorusPair m θ Y (left R) ∧
    HasDerivWithinAt
      (fun ξ => matchedTorusPair m θ Y (if ξ ≤ R then left ξ else F (χ ξ)))
      (matchedTorusPair m θ Y
        (ballToShellModeSlope l ν R ((Real.cosh R / Real.sinh R - B) / A)
          (((1 + 2 * α) * vR - Real.sqrt (1 + 2 * α)) / A) (u R) (p R)))
      (inner ∪ outer) R := by
  intro χ left
  refine ⟨congrArg (matchedTorusPair m θ Y) (hm.physical_value_match hK₀ hd₀ hH₀), ?_⟩
  have hp := hm.physical_paste hK₀ hxc hε hK hP hd₀ hH₀ hd hH hu hmaps hi ho
  exact ((Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt R
    (hp.const_mul (ballTimeCharacter m θ))).const_mul 2).const_mul Y

/-- On the physical time line, the torus pair in normal coordinates is the
Cartesian reconstruction used by the ball PDE. -/
theorem matchedTorusPair_cartesianFlow
    (m : ℤ × ℤ) (Ω : ℝ × ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (Y : Space → ℝ) (u : ℝ → ℂ) (t : ℝ) (x : Space) :
    matchedTorusPair m (outerPhaseShift (ballPhysicalTorusVelocity Ω ε) t) (Y x) (u ‖x‖) =
      acousticModePair (matchedBallFrequency m Ω ε) Y u t x := by
  rw [matchedTorusPair, ballTimeCharacter_physicalFlow m Ω hε, acousticModePair]


/-- Reconstruct the real Cartesian and shell charts from a separated forcing.
The shell uses the same conjugated source on the physical overlap, and
the pasted torus pair has one radial derivative at the interface. -/
theorem exists_physical_matchedBallPair
    {R α L ε K xMinus s B Rstar : ℝ} {v P b q d H : ℝ → ℝ}
    (m : ℤ × ℤ) (Ω : ℝ × ℝ) {l : ℕ} {Y : Space → ℝ} (hY : IsSolidHarmonic l Y)
    (hR : 0 < R) (hε : ε ≠ 0) (hK : K ≠ 0) (hK₀ : radialKappa α L R = K)
    (hx : xMinus < (K - 1) / ε)
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v)
    (hw : ∀ ξ ∈ Icc (-R) R, 1 - v ξ ^ 2 ≠ 0)
    (ha : ∀ ξ ∈ Icc (-R) R, radialA α (v ξ) ≠ 0)
    {h g : ℝ → ℂ} (hh : ContDiffOn ℝ ∞ h (Icc (-R) R)) (he : Function.Even h)
    (hP : ContDiffOn ℝ ∞ P (Icc xMinus ((K - 1) / ε)))
    (hP₀ : ∀ x ∈ Icc xMinus ((K - 1) / ε), P x ≠ 0)
    (hb : ContDiffOn ℝ ∞ b (Icc xMinus ((K - 1) / ε)))
    (hq : ContDiffOn ℝ ∞ q (Icc xMinus ((K - 1) / ε)))
    (hg : ContDiffOn ℝ ∞ g (Icc xMinus ((K - 1) / ε)))
    (hd₀ : d R = 1) (hH₀ : H R = 0)
    (hd : HasDerivWithinAt d ((Real.cosh R / Real.sinh R - B) / radialA α (v R)) (Icc (-R) R) R)
    (hH : HasDerivWithinAt H (((1 + 2 * α) * v R - Real.sqrt (1 + 2 * α)) / radialA α (v R))
      (Icc (-R) R) R)
    {O outer : Set ℝ} (houter : outer ⊆ Ici R)
    (homap : MapsTo (fun ξ => (radialKappa α L ξ - 1) / ε) outer (Icc xMinus ((K - 1) / ε)))
    (hmap : MapsTo (fun ξ => (radialKappa α L ξ - 1) / ε) O (Icc xMinus ((K - 1) / ε)))
    (hsource : EqOn (g ∘ fun ξ => (radialKappa α L ξ - 1) / ε)
      (ballToShellModeSource ε (matchedBallFrequency m Ω ε) (radialKappa α L) d H
        (fun ξ => radialA α (v ξ) * (ξ : ℂ) ^ l * h ξ)) O)
    (htrace :
      let ν := matchedBallFrequency m Ω ε
      ∃ u p F J,
        IsComplexRegularCenterSolution l R 1 0 (ballFourierC₁ α ν v) (ballFourierC₀ l α ν v) u p ∧
        IsMatchedShellMode l ν R ((Real.cosh R / Real.sinh R - B) / radialA α (v R))
          (((1 + 2 * α) * v R - Real.sqrt (1 + 2 * α)) / radialA α (v R))
          ε K xMinus ((K - 1) / ε) P (shellFourierDrift ε ν s B)
          (shellFourierPotential l Rstar b q) 0 u p F J ∧ F xMinus ≠ 0) :
    let ν := matchedBallFrequency m Ω ε
    let xc := (K - 1) / ε
    let χ := fun ξ => (radialKappa α L ξ - 1) / ε
    let D := shellFourierDrift ε ν s B
    let V := shellFourierPotential l Rstar b q
    ∃ a u p F J, IsComplexRegularCenterSolution l R a h
        (ballFourierC₁ α ν v) (ballFourierC₀ l α ν v) u p ∧
      IsMatchedShellMode l ν R ((Real.cosh R / Real.sinh R - B) / radialA α (v R))
        (((1 + 2 * α) * v R - Real.sqrt (1 + 2 * α)) / radialA α (v R))
        ε K xMinus xc P D V g u p F J ∧
      F xMinus = 0 ∧ ContDiffOn ℝ ∞ F (Icc xMinus xc) ∧ ContDiffOn ℝ ∞ J (Icc xMinus xc) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × Space => acousticModePair ν Y u z.1 z.2)
        (univ ×ˢ Metric.ball 0 R) ∧
      (∀ t x, x ∈ Metric.ball (0 : Space) R →
        acousticCartesianBallOperator α v (acousticModePair ν Y u) t x =
          acousticModePair ν Y (fun r => radialA α (v r) • h r) t x) ∧
      (∀ ξ ∈ O, HasDerivWithinAt J
        (ballToShellModeSource ε ν (radialKappa α L) d H
            (fun r => radialA α (v r) * (r : ℂ) ^ l * h r) ξ -
          D * (J (χ ξ) / (P (χ ξ) : ℂ)) + V (χ ξ) * F (χ ξ))
        (Icc xMinus xc) (χ ξ)) ∧
      ∀ θ : OuterTorus, ∀ y : UnitSphere,
        let left := fun ξ => ballToShellModeFactor ν d H ξ * ((ξ : ℂ) ^ l * u ξ)
        matchedTorusPair m θ (Y y) (F (χ R)) = matchedTorusPair m θ (Y y) (left R) ∧
        HasDerivWithinAt
          (fun ξ => matchedTorusPair m θ (Y y) (if ξ ≤ R then left ξ else F (χ ξ)))
          (matchedTorusPair m θ (Y y)
            (ballToShellModeSlope l ν R ((Real.cosh R / Real.sinh R - B) / radialA α (v R))
              (((1 + 2 * α) * v R - Real.sqrt (1 + 2 * α)) / radialA α (v R)) (u R) (p R)))
          (Icc (-R) R ∪ outer) R := by
  intro ν xc χ D V
  obtain ⟨a, u, p, F, J, hu, hF, _, _, hz⟩ :=
    exists_matchedBallShellMode_zero_dirichlet hR hx.le hv ho hw ha hh he
      hP.continuousOn hP₀ hb.continuousOn hq.continuousOn hg.continuousOn hmap hsource htrace
  have hV : ContDiffOn ℝ ∞ V (Icc xMinus xc) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((((hb.mul contDiffOn_const).mul contDiffOn_const).div_const _).add hq)
  obtain ⟨hFs, hJs⟩ := hF.shell.contDiffOn hx hP hP₀ hV hg
  obtain ⟨hball, hpde⟩ := hu.acousticModePair_cartesian hR hv ho hw ha hY hh he
  refine ⟨a, u, p, F, J, hu, hF, hz, hFs, hJs, hball, hpde,
    fun ξ hξ => hF.flux_equation_on_overlap hmap hsource hξ, ?_⟩
  intro θ y
  exact hF.physical_pair_paste hK₀ hx.le hε hK (hP₀ _ (right_mem_Icc.mpr hx.le))
    hd₀ hH₀ hd hH (hu.hasDerivWithinAt_position R (right_mem_Icc.mpr (neg_le_self hR.le)))
    homap (fun _ hξ => hξ.2) houter m θ (Y y)


private theorem ball_time_partial_smooth {R : ℝ} {U : ℝ → Space → ℝ}
    (hU : ContDiffOn ℝ ∞ (fun z : ℝ × Space => U z.1 z.2) (univ ×ˢ Metric.ball 0 R)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Space => deriv (fun t => U t z.2) z.1)
      (univ ×ˢ Metric.ball 0 R) := by
  let S : Set (ℝ × Space) := univ ×ˢ Metric.ball 0 R
  have hS : IsOpen S := isOpen_univ.prod Metric.isOpen_ball
  have hfd := hU.fderiv_of_isOpen (m := ∞) hS (by simp)
  apply (hfd.clm_apply (contDiffOn_const (c := (1, 0)))).congr
  intro z hz
  have hAt := (hU.contDiffAt (hS.mem_nhds hz)).differentiableAt (by simp)
  have hLine : HasDerivAt (fun t : ℝ => (t, z.2)) (1, 0) z.1 :=
    (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
  exact (hAt.hasFDerivAt.comp_hasDerivAt z.1 hLine).deriv

/-- The Cartesian background operator is additive on fields smooth in the
physical ball chart, including at the Cartesian origin. -/
theorem acousticCartesianBallOperator_add {R α : ℝ} {v : ℝ → ℝ} {U W : ℝ → Space → ℝ}
    (hU : ContDiffOn ℝ ∞ (fun z : ℝ × Space => U z.1 z.2) (univ ×ˢ Metric.ball 0 R))
    (hW : ContDiffOn ℝ ∞ (fun z : ℝ × Space => W z.1 z.2) (univ ×ˢ Metric.ball 0 R))
    (t : ℝ) {x : Space} (hx : x ∈ Metric.ball (0 : Space) R) :
    acousticCartesianBallOperator α v (fun s y => U s y + W s y) t x =
      acousticCartesianBallOperator α v U t x + acousticCartesianBallOperator α v W t x := by
  let S : Set (ℝ × Space) := univ ×ˢ Metric.ball 0 R
  have hS : IsOpen S := isOpen_univ.prod Metric.isOpen_ball
  have atPoint (Q : ℝ → Space → ℝ)
      (hQ : ContDiffOn ℝ ∞ (fun z : ℝ × Space => Q z.1 z.2) S) (s : ℝ) :
      ContDiffAt ℝ ∞ (fun z : ℝ × Space => Q z.1 z.2) (s, x) :=
    hQ.contDiffAt (hS.mem_nhds ⟨mem_univ _, hx⟩)
  have space (Q : ℝ → Space → ℝ)
      (hQ : ContDiffOn ℝ ∞ (fun z : ℝ × Space => Q z.1 z.2) S) :
      ContDiffAt ℝ ∞ (Q t) x :=
    (atPoint Q hQ t).comp x
      (show ContDiffAt ℝ ∞ (fun y : Space => (t, y)) x from
        contDiffAt_const.prodMk contDiffAt_id)
  have time (Q : ℝ → Space → ℝ)
      (hQ : ContDiffOn ℝ ∞ (fun z : ℝ × Space => Q z.1 z.2) S) (s : ℝ) :
      DifferentiableAt ℝ (fun a => Q a x) s := by
    have h : ContDiffAt ℝ ∞ (fun a => Q a x) s :=
      (atPoint Q hQ s).comp (g := fun z : ℝ × Space => Q z.1 z.2) s
        (show ContDiffAt ℝ ∞ (fun a : ℝ => (a, x)) s from
          contDiffAt_id.prodMk contDiffAt_const)
    exact h.differentiableAt (by simp)
  have eTime (s : ℝ) :
      deriv (fun a => U a x + W a x) s = deriv (fun a => U a x) s + deriv (fun a => W a x) s :=
    deriv_add (time U hU s) (time W hW s)
  have eSpace :
      (fun y => deriv (fun s => U s y + W s y) t) =ᶠ[nhds x]
        (fun y => deriv (fun s => U s y) t + deriv (fun s => W s y) t) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    have hAt (Q : ℝ → Space → ℝ)
        (hQ : ContDiffOn ℝ ∞ (fun z : ℝ × Space => Q z.1 z.2) S) :
        DifferentiableAt ℝ (fun s => Q s y) t := by
      have h : ContDiffAt ℝ ∞ (fun s => Q s y) t :=
        (hQ.contDiffAt (hS.mem_nhds (show (t, y) ∈ S from ⟨mem_univ _, hy⟩))).comp
          (g := fun z : ℝ × Space => Q z.1 z.2) t
          (show ContDiffAt ℝ ∞ (fun s : ℝ => (s, y)) t from
            contDiffAt_id.prodMk contDiffAt_const)
      exact h.differentiableAt (by simp)
    exact deriv_add (hAt U hU) (hAt W hW)
  have sU := space U hU
  have sW := space W hW
  have h₂ : (2 : ℕ∞ω) ≤ ∞ := by simp
  have dU := sU.differentiableAt (by simp)
  have dW := sW.differentiableAt (by simp)
  let D (Q : ℝ → Space → ℝ) (s : ℝ) (y : Space) := deriv (fun a => Q a y) s
  change acousticCartesianBallOperator α v (fun s y => U s y + W s y) t x = _
  simp only [acousticCartesianBallOperator]
  rw [show (fun y => U t y + W t y) = U t + W t from rfl,
    (sU.of_le h₂).laplacian_add (sW.of_le h₂),
    iteratedFDeriv_add_apply (sU.of_le h₂) (sW.of_le h₂), fderiv_add dU dW,
    eSpace.fderiv_eq,
    show (fun y => deriv (fun s => U s y) t + deriv (fun s => W s y) t) = D U t + D W t from rfl,
    fderiv_add ((space (D U) (ball_time_partial_smooth hU)).differentiableAt (by simp))
      ((space (D W) (ball_time_partial_smooth hW)).differentiableAt (by simp)),
    show (fun s => deriv (fun a => U a x + W a x) s) =
      ((fun s => D U s x) + (fun s => D W s x)) from funext eTime,
    deriv_add (time (D U) (ball_time_partial_smooth hU) t)
      (time (D W) (ball_time_partial_smooth hW) t)]
  simp only [add_apply]
  ring

/-- A finite sum of smooth Cartesian solutions solves the summed forcing equation. -/
theorem acousticCartesianBallOperator_finset_sum {ι : Type*} (S : Finset ι)
    {R α : ℝ} {v : ℝ → ℝ} {U : ι → ℝ → Space → ℝ}
    (hU : ∀ i ∈ S,
      ContDiffOn ℝ ∞ (fun z : ℝ × Space => U i z.1 z.2) (univ ×ˢ Metric.ball 0 R))
    (t : ℝ) {x : Space} (hx : x ∈ Metric.ball (0 : Space) R) :
    acousticCartesianBallOperator α v (fun s y => ∑ i ∈ S, U i s y) t x =
      ∑ i ∈ S, acousticCartesianBallOperator α v (U i) t x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [acousticCartesianBallOperator]
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    rw [acousticCartesianBallOperator_add (hU i (Finset.mem_insert_self i S))
      (ContDiffOn.sum fun j hj => hU j (Finset.mem_insert_of_mem hj)) t hx,
      ih fun j hj => hU j (Finset.mem_insert_of_mem hj)]

/-- The finite separated forcing class used in the reconstruction is dense in
the Cartesian ball with the physical principal coefficient. Each coefficient
is carried by the finite-support representation used by the mode solver. -/
theorem exists_matchedBallForcing_coefficients {R α : ℝ} {v : ℝ → ℝ}
    (ρ : C(BallForcingDomain R, ℝ)) (hv : ContDiff ℝ ∞ v)
    (hw : ∀ x ∈ Icc (-R) R, 1 - v x ^ 2 ≠ 0)
    (ha : ∀ x ∈ Icc (-R) R, radialA α (v x) ≠ 0)
    (f : Lp ℂ 2 (ballForcingCartesianMeasure R ρ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : BallForcingMode R →₀ ℂ,
      ‖(∑ m ∈ c.support, c m • ContinuousMap.toLp 2 (ballForcingCartesianMeasure R ρ) ℂ
        (m.cartesianSource (contDiffOn_ballForcing_radialA (α := α) hv hw).continuousOn)) - f‖ < δ := by
  exact exists_radialInverseBallForcing_approx ρ hv hw ha f hδ


/-- A finite sum of the density modes, paired with their opposite frequencies,
has a real smooth Cartesian solution and real matched shell modes with zero
outer trace. The common field is the sum of the individually conjugated
amplitudes, with one derivative in the common radial coordinate. -/
theorem exists_finite_physical_matchedBallPairs
    {R α L ε K xMinus s B Rstar : ℝ} {v P b q d H : ℝ → ℝ}
    (c : BallForcingMode R →₀ ℂ) (Ω : ℝ × ℝ)
    (hR : 0 < R) (hε : ε ≠ 0) (hK : K ≠ 0) (hK₀ : radialKappa α L R = K)
    (hx : xMinus < (K - 1) / ε)
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v)
    (hw : ∀ ξ ∈ Icc (-R) R, 1 - v ξ ^ 2 ≠ 0)
    (ha : ∀ ξ ∈ Icc (-R) R, radialA α (v ξ) ≠ 0)
    (hP : ContDiffOn ℝ ∞ P (Icc xMinus ((K - 1) / ε)))
    (hP₀ : ∀ x ∈ Icc xMinus ((K - 1) / ε), P x ≠ 0)
    (hb : ContDiffOn ℝ ∞ b (Icc xMinus ((K - 1) / ε)))
    (hq : ContDiffOn ℝ ∞ q (Icc xMinus ((K - 1) / ε)))
    (hd₀ : d R = 1) (hH₀ : H R = 0)
    (hd : HasDerivWithinAt d ((Real.cosh R / Real.sinh R - B) / radialA α (v R)) (Icc (-R) R) R)
    (hH : HasDerivWithinAt H (((1 + 2 * α) * v R - Real.sqrt (1 + 2 * α)) / radialA α (v R))
      (Icc (-R) R) R)
    {O outer : Set ℝ} (houter : outer ⊆ Ici R)
    (homap : MapsTo (fun ξ => (radialKappa α L ξ - 1) / ε) outer (Icc xMinus ((K - 1) / ε)))
    (hmap : MapsTo (fun ξ => (radialKappa α L ξ - 1) / ε) O (Icc xMinus ((K - 1) / ε)))
    (g : (m : c.support) → ℝ → ℂ)
    (hg : ∀ m, ContDiffOn ℝ ∞ (g m) (Icc xMinus ((K - 1) / ε)))
    (hsource : ∀ m : c.support, EqOn (g m ∘ fun ξ => (radialKappa α L ξ - 1) / ε)
      (ballToShellModeSource ε (matchedBallFrequency m.val.frequency Ω ε) (radialKappa α L) d H
        (fun ξ => radialA α (v ξ) * (ξ : ℂ) ^ m.val.degree * (c m.val * m.val.divided ξ))) O)
    (htrace : ∀ m : c.support,
      let ν := matchedBallFrequency m.val.frequency Ω ε
      let l := m.val.degree
      ∃ u p F J,
        IsComplexRegularCenterSolution l R 1 0 (ballFourierC₁ α ν v) (ballFourierC₀ l α ν v) u p ∧
        IsMatchedShellMode l ν R ((Real.cosh R / Real.sinh R - B) / radialA α (v R))
          (((1 + 2 * α) * v R - Real.sqrt (1 + 2 * α)) / radialA α (v R))
          ε K xMinus ((K - 1) / ε) P (shellFourierDrift ε ν s B)
          (shellFourierPotential l Rstar b q) 0 u p F J ∧ F xMinus ≠ 0) :
    let ν := fun m : c.support => matchedBallFrequency m.val.frequency Ω ε
    let xc := (K - 1) / ε
    let χ := fun ξ => (radialKappa α L ξ - 1) / ε
    ∃ u F J : (m : c.support) → ℝ → ℂ,
      (∀ m, IsComplexShellMode xMinus xc P (shellFourierDrift ε (ν m) s B)
        (shellFourierPotential m.val.degree Rstar b q) (g m) (F m) (J m) ∧
        ContDiffOn ℝ ∞ (F m) (Icc xMinus xc) ∧ ContDiffOn ℝ ∞ (J m) (Icc xMinus xc) ∧
        ∀ ξ ∈ O, HasDerivWithinAt (J m)
          (ballToShellModeSource ε (ν m) (radialKappa α L) d H
              (fun r => radialA α (v r) * (r : ℂ) ^ m.val.degree * (c m.val * m.val.divided r)) ξ -
            shellFourierDrift ε (ν m) s B * (J m (χ ξ) / (P (χ ξ) : ℂ)) +
            shellFourierPotential m.val.degree Rstar b q (χ ξ) * F m (χ ξ))
          (Icc xMinus xc) (χ ξ)) ∧
      (∀ θ : OuterTorus, ∀ y : UnitSphere,
        ∑ m : c.support, matchedTorusPair m.val.frequency θ (m.val.harmonic y) (F m xMinus) = 0) ∧
      ContDiffOn ℝ ∞
        (fun z : ℝ × Space => ∑ m : c.support, acousticModePair (ν m) m.val.harmonic (u m) z.1 z.2)
        (univ ×ˢ Metric.ball 0 R) ∧
      (∀ t x, x ∈ Metric.ball (0 : Space) R →
        acousticCartesianBallOperator α v
          (fun t y => ∑ m : c.support, acousticModePair (ν m) m.val.harmonic (u m) t y) t x =
          ∑ m : c.support, acousticModePair (ν m) m.val.harmonic
            (fun r => radialA α (v r) • (c m.val * m.val.divided r)) t x) ∧
      ∀ θ : OuterTorus, ∀ y : UnitSphere,
        let left := fun (m : c.support) ξ =>
          ballToShellModeFactor (ν m) d H ξ * ((ξ : ℂ) ^ m.val.degree * u m ξ)
        (∑ m : c.support, matchedTorusPair m.val.frequency θ (m.val.harmonic y) (F m (χ R))) =
          (∑ m : c.support, matchedTorusPair m.val.frequency θ (m.val.harmonic y) (left m R)) ∧
        ∃ slope : ℝ, HasDerivWithinAt
          (fun ξ => ∑ m : c.support, matchedTorusPair m.val.frequency θ (m.val.harmonic y)
            (if ξ ≤ R then left m ξ else F m (χ ξ))) slope (Icc (-R) R ∪ outer) R := by
  classical
  intro ν xc χ
  have modes (m : c.support) :=
    exists_physical_matchedBallPair m.val.frequency Ω m.val.isSolidHarmonic
      hR hε hK hK₀ hx hv ho hw ha
      (contDiffOn_const.mul m.val.smooth_divided)
      (fun ξ => congrArg (c m.val * ·) (m.val.even_divided ξ))
      hP hP₀ hb hq (hg m) hd₀ hH₀ hd hH houter homap hmap (hsource m) (htrace m)
  choose a u p F J hu hF hz hFs hJs hball hpde hover hseam using modes
  refine ⟨u, F, J, fun m => ⟨(hF m).shell, hFs m, hJs m, hover m⟩, ?_, ?_, ?_, ?_⟩
  · intro θ y
    apply Finset.sum_eq_zero
    intro m _
    rw [hz m]
    simp only [matchedTorusPair, mul_zero, Complex.zero_re]
  · exact ContDiffOn.sum fun m _ => hball m
  · intro t x hxt
    rw [acousticCartesianBallOperator_finset_sum Finset.univ (fun m _ => hball m) t hxt]
    exact Finset.sum_congr rfl fun m _ => hpde m t x hxt
  · intro θ y left
    refine ⟨Finset.sum_congr rfl (fun m _ => (hseam m θ y).1), ?_⟩
    exact ⟨_, HasDerivWithinAt.fun_sum (fun m (_ : m ∈ Finset.univ) => (hseam m θ y).2)⟩


/-- The Cartesian continuous representative used in the density theorem
evaluates to the same forcing pair as the one in the exact PDE. -/
theorem BallForcingMode.cartesianSource_pair {R α : ℝ} {v : ℝ → ℝ}
    (m : BallForcingMode R) (a : ℂ)
    (hA : ContinuousOn (fun r => (radialA α (v r) : ℂ)) (Icc 0 R))
    (z : BallForcingCartesian R) :
    2 * (a * m.cartesianSource hA z).re =
      matchedTorusPair m.frequency z.1 (m.harmonic z.2)
        (radialA α (v ‖(z.2 : Space)‖) • (a * m.divided ‖(z.2 : Space)‖)) := by
  change 2 * (a * ((radialA α (v ‖(z.2 : Space)‖) : ℂ) * m.divided ‖(z.2 : Space)‖ *
    ballTimeCharacter m.frequency z.1 * (m.harmonic z.2 : ℂ))).re = _
  rw [matchedTorusPair, Complex.real_smul]
  have e : a * ((radialA α (v ‖(z.2 : Space)‖) : ℂ) * m.divided ‖(z.2 : Space)‖ *
      ballTimeCharacter m.frequency z.1 * (m.harmonic z.2 : ℂ)) =
      (m.harmonic z.2 : ℂ) * (ballTimeCharacter m.frequency z.1 *
        ((radialA α (v ‖(z.2 : Space)‖) : ℂ) * (a * m.divided ‖(z.2 : Space)‖))) := by
    ring
  rw [e, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- Taking twice the real part of the complex approximants gives dense finite
conjugate forcing pairs in the real Cartesian L² space. -/
theorem exists_real_matchedBallForcing_approx {R α : ℝ} {v : ℝ → ℝ}
    (ρ : C(BallForcingDomain R, ℝ)) (hv : ContDiff ℝ ∞ v)
    (hw : ∀ x ∈ Icc (-R) R, 1 - v x ^ 2 ≠ 0)
    (ha : ∀ x ∈ Icc (-R) R, radialA α (v x) ≠ 0)
    (f : Lp ℝ 2 (ballForcingCartesianMeasure R ρ)) {δ : ℝ} (hδ : 0 < δ) :
    let μ := ballForcingCartesianMeasure R ρ
    ∃ c : BallForcingMode R →₀ ℂ,
      ‖(2 : ℝ) • Complex.reCLM.compLpL 2 μ
        (∑ m ∈ c.support, c m • ContinuousMap.toLp 2 μ ℂ
          (m.cartesianSource (contDiffOn_ballForcing_radialA (α := α) hv hw).continuousOn)) - f‖ < δ := by
  intro μ
  let fC : Lp ℂ 2 μ := Complex.ofRealCLM.compLp ((1 / 2 : ℝ) • f)
  let re := Complex.reCLM.compLpL 2 μ
  have hre : re fC = (1 / 2 : ℝ) • f := by
    apply Lp.ext
    filter_upwards [Complex.reCLM.coeFn_compLpL fC,
      Complex.ofRealCLM.coeFn_compLp ((1 / 2 : ℝ) • f)] with x hx hy
    exact hx.trans (by rw [show fC x = _ from hy]; rfl)
  obtain ⟨c, hc⟩ := exists_matchedBallForcing_coefficients ρ hv hw ha fC (half_pos hδ)
  refine ⟨c, ?_⟩
  change ‖(2 : ℝ) • re _ - f‖ < δ
  have hhalf : (2 : ℝ) • re fC = f := by
    rw [hre, smul_smul]
    norm_num
  rw [← hhalf, ← smul_sub, ← map_sub, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  have hbound := Complex.reCLM.norm_compLp_le
    ((∑ m ∈ c.support, c m • ContinuousMap.toLp 2 μ ℂ
      (m.cartesianSource (contDiffOn_ballForcing_radialA (α := α) hv hw).continuousOn)) - fC)
  have hreNorm : ‖Complex.reCLM‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    simpa only [Complex.reCLM_apply, Real.norm_eq_abs, one_mul] using Complex.abs_re_le_norm z
  have hcNorm := hbound.trans (mul_le_of_le_one_left (norm_nonneg _) hreNorm)
  exact (mul_le_mul_of_nonneg_left hcNorm (by norm_num)).trans_lt
    (by linarith only [hc])


/-- Opposite shell frequencies have conjugate sources, positions, and fluxes. -/
theorem IsComplexShellMode.reverse_frequency
    {a c ε ν s B Rstar : ℝ} {l : ℕ} {P b q : ℝ → ℝ} {g F J : ℝ → ℂ}
    (h : IsComplexShellMode a c P (shellFourierDrift ε ν s B)
      (shellFourierPotential l Rstar b q) g F J) :
    IsComplexShellMode a c P (shellFourierDrift ε (-ν) s B)
      (shellFourierPotential l Rstar b q)
      (fun x => conj (g x)) (fun x => conj (F x)) (fun x => conj (J x)) := by
  have hD : shellFourierDrift ε (-ν) s B = conj (shellFourierDrift ε ν s B) := by
    simp only [shellFourierDrift, mul_neg, Complex.ofReal_neg, map_sub, map_mul,
      Complex.conj_I, Complex.conj_ofReal]
    ring
  constructor
  · intro x hx
    have hd := Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt x
      (h.hasDerivWithinAt_position x hx)
    change HasDerivWithinAt (fun r => conj (F r)) (conj (J x / (P x : ℂ))) (Icc a c) x at hd
    simpa only [map_div₀, Complex.conj_ofReal] using hd
  · intro x hx
    rw [hD]
    have hd := Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt x
      (h.hasDerivWithinAt_flux x hx)
    change HasDerivWithinAt (fun r => conj (J r))
      (conj (g x - shellFourierDrift ε ν s B * (J x / (P x : ℂ)) +
        shellFourierPotential l Rstar b q x * F x)) (Icc a c) x at hd
    simpa only [map_add, map_sub, map_mul, map_div₀, Complex.conj_ofReal,
      shellFourierPotential] using hd

/-- The real shell pair on the slow time line, with frequency ε times the
physical frequency of the ball pair. -/
@[expose] noncomputable def acousticShellPair (ω₀ : ℝ) (Y : Space → ℝ) (F : ℝ → ℂ)
    (t x : ℝ) (y : UnitSphere) : ℝ :=
  Y y * (2 * (acousticTimeCharacter ω₀ t * F x).re)

/-- The shell operator on the slow time line, using the angular Laplacian
of the round sphere of radius Rstar. -/
@[expose] noncomputable def acousticShellOperator (S : Set ℝ)
    (ε s B Rstar : ℝ) (P b q : ℝ → ℝ) (U : ℝ → ℝ → UnitSphere → ℝ)
    (t x : ℝ) (y : UnitSphere) : ℝ :=
  derivWithin (fun r => P r * derivWithin (fun z => U t z y) S r) S x +
    s * deriv (fun τ => derivWithin (fun z => U τ z y) S x) t -
    ε * B * derivWithin (fun z => U t z y) S x +
    b x / (4 * Rstar ^ 2) * sphereLaplacian (U t x) y - q x * U t x y

/-- A modal divergence solution reconstructs the exact real shell PDE.
The mixed time-radial and spherical terms use their respective eigenvalues. -/
theorem IsComplexShellMode.acousticShellPair_equation
    {a c ε ν s B Rstar : ℝ} {l : ℕ} {P b q : ℝ → ℝ} {g F J : ℝ → ℂ}
    {Y : Space → ℝ} (hY : IsSolidHarmonic l Y)
    (hs : IsComplexShellMode a c P (shellFourierDrift ε ν s B)
      (shellFourierPotential l Rstar b q) g F J)
    (hac : a < c) (hP : ∀ x ∈ Icc a c, P x ≠ 0)
    (t x : ℝ) (hx : x ∈ Icc a c) (y : UnitSphere) :
    acousticShellOperator (Icc a c) ε s B Rstar P b q
      (acousticShellPair (ε * ν) Y F) t x y = acousticShellPair (ε * ν) Y g t x y := by
  let S := Icc a c
  let w := ε * ν
  let T := acousticTimeCharacter w
  let eval (τ : ℝ) (z : ℂ) := Y y * (2 * (T τ * z).re)
  have hrad (τ r : ℝ) (hr : r ∈ S) :
      derivWithin (fun z => acousticShellPair w Y F τ z y) S r = eval τ (J r / (P r : ℂ)) := by
    have h := (hs.hasDerivWithinAt_position r hr).const_mul (T τ)
    have hd := ((Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt r h).const_mul 2).const_mul (Y y)
    exact hd.derivWithin (uniqueDiffOn_Icc hac r hr)
  have hflux : EqOn (fun r => P r * derivWithin (fun z => acousticShellPair w Y F t z y) S r)
      (fun r => eval t (J r)) S := by
    intro r hr
    change P r * derivWithin (fun z => acousticShellPair w Y F t z y) S r = eval t (J r)
    rw [hrad t r hr]
    have e : T t * J r = (P r : ℂ) * (T t * (J r / (P r : ℂ))) := by
      calc
        T t * J r = T t * ((J r / (P r : ℂ)) * (P r : ℂ)) := by
          rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hP r hr))]
        _ = _ := by ring
    unfold eval
    simp only [e, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hdJ := (hs.hasDerivWithinAt_flux x hx).const_mul (T t)
  have hdiv : HasDerivWithinAt
      (fun r => P r * derivWithin (fun z => acousticShellPair w Y F t z y) S r)
      (eval t (g x - shellFourierDrift ε ν s B * (J x / (P x : ℂ)) +
        shellFourierPotential l Rstar b q x * F x)) S x :=
    (((Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt x hdJ).const_mul 2).const_mul
      (Y y)).congr hflux (hflux hx)
  have htime : HasDerivAt (fun τ => eval τ (J x / (P x : ℂ)))
      (Y y * (2 * ((Complex.I * (w : ℂ) * T t) * (J x / (P x : ℂ))).re)) t :=
    ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_acousticTimeCharacter w t).mul_const (J x / (P x : ℂ)))).const_mul 2).const_mul (Y y)
  let C := 2 * (T t * F x).re
  have hYC : IsSolidHarmonic l (C • Y) := by
    refine ⟨hY.contDiff.const_smul C, ?_, ?_⟩
    · intro r z
      simp only [Pi.smul_apply, smul_eq_mul, hY.homogeneous]
      ring
    · intro z
      rw [InnerProductSpace.laplacian_smul C (hY.contDiff.contDiffAt.of_le (by simp)),
        hY.laplacian_eq_zero, smul_zero]
  have hang : sphereLaplacian (acousticShellPair w Y F t x) y =
      -(l : ℝ) * ((l : ℝ) + 1) * eval t (F x) := by
    have ef : acousticShellPair w Y F t x = fun z : UnitSphere => (C • Y) z := by
      funext z
      exact mul_comm _ _
    rw [ef, hYC.sphereLaplacian_eq]
    change -(l : ℝ) * ((l : ℝ) + 1) * (C * Y y) = _
    rw [mul_comm C]
  simp only [acousticShellOperator]
  rw [hdiv.derivWithin (uniqueDiffOn_Icc hac x hx),
    show (fun τ => derivWithin (fun z => acousticShellPair w Y F τ z y) S x) =
      fun τ => eval τ (J x / (P x : ℂ)) from funext fun τ => hrad τ x hx,
    htime.deriv, hrad t x hx, hang]
  simp only [acousticShellPair, eval, shellFourierDrift, shellFourierPotential, w, T,
    Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im,
    Complex.mul_im, div_eq_mul_inv]
  ring


/-- Phase translation multiplies a normalized two-circle character. -/
theorem ballTimeCharacter_phase_add (m : ℤ × ℤ) (θ ψ : OuterTorus) :
    ballTimeCharacter m (θ + ψ) = ballTimeCharacter m θ * ballTimeCharacter m ψ := by
  simp only [ballTimeCharacter_apply, Prod.fst_add, Prod.snd_add, AddCircle.fourier_apply,
    zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]
  ring

/-- The transition formula applies at every torus phase. In the common shell
chart the ball field is evaluated after the negative physical time shift. -/
theorem matchedTorusPair_ballToShell (m : ℤ × ℤ) (Ω : ℝ × ℝ) {ε : ℝ}
    (hε : ε ≠ 0) (θ : OuterTorus) (Y : ℝ) (d H : ℝ → ℝ) (ξ : ℝ) (z : ℂ) :
    matchedTorusPair m θ Y (ballToShellModeFactor (matchedBallFrequency m Ω ε) d H ξ * z) =
      d ξ * matchedTorusPair m
        (θ + outerPhaseShift (ballPhysicalTorusVelocity Ω ε) (-H ξ)) Y z := by
  have e : acousticTimeCharacter (matchedBallFrequency m Ω ε) (-H ξ) =
      Complex.exp (-(Complex.I * (matchedBallFrequency m Ω ε : ℂ)) * (H ξ : ℂ)) := by
    rw [acousticTimeCharacter, Complex.ofReal_neg, mul_neg, neg_mul]
  rw [matchedTorusPair, matchedTorusPair, ballTimeCharacter_phase_add,
    ballTimeCharacter_physicalFlow m Ω hε, e, ballToShellModeFactor]
  have e' : ballTimeCharacter m θ *
        ((d ξ : ℂ) *
          Complex.exp (-(Complex.I * (matchedBallFrequency m Ω ε : ℂ)) * (H ξ : ℂ)) * z) =
      (d ξ : ℂ) *
        (ballTimeCharacter m θ *
          Complex.exp (-(Complex.I * (matchedBallFrequency m Ω ε : ℂ)) * (H ξ : ℂ)) * z) := by
    ring
  rw [e', Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- The ball and shell time lines have the same torus phase when physical
time is ε times shell time. -/
theorem matchedTorusPair_shellFlow (m : ℤ × ℤ) (Ω : ℝ × ℝ) {ε : ℝ}
    (hε : ε ≠ 0) (Y : Space → ℝ) (F : ℝ → ℂ) (t x : ℝ) (y : UnitSphere) :
    matchedTorusPair m (outerPhaseShift (ballPhysicalTorusVelocity Ω ε) (ε * t)) (Y y) (F x) =
      acousticShellPair (ε * matchedBallFrequency m Ω ε) Y F t x y := by
  rw [matchedTorusPair, ballTimeCharacter_physicalFlow m Ω hε, acousticShellPair]
  have h : acousticTimeCharacter (matchedBallFrequency m Ω ε) (ε * t) =
      acousticTimeCharacter (ε * matchedBallFrequency m Ω ε) t := by
    simp only [acousticTimeCharacter, Complex.ofReal_mul]
    congr 1
    ring
  rw [h]


/-- Finite reconstructed pairs solve the exact real shell PDE with the sum
of the reconstructed shell sources. -/
theorem acousticShellPair_sum_equation {ι : Type*} (M : Finset ι)
    {a c ε s B Rstar : ℝ} {P b q : ℝ → ℝ} {ν : ι → ℝ} {l : ι → ℕ}
    {Y : ι → Space → ℝ} {g F J : ι → ℝ → ℂ}
    (hY : ∀ i ∈ M, IsSolidHarmonic (l i) (Y i))
    (hs : ∀ i ∈ M, IsComplexShellMode a c P (shellFourierDrift ε (ν i) s B)
      (shellFourierPotential (l i) Rstar b q) (g i) (F i) (J i))
    (hac : a < c) (hP : ∀ x ∈ Icc a c, P x ≠ 0)
    (t x : ℝ) (hx : x ∈ Icc a c) (y : UnitSphere) :
    acousticShellOperator (Icc a c) ε s B Rstar P b q
      (fun τ r z => ∑ i ∈ M, acousticShellPair (ε * ν i) (Y i) (F i) τ r z) t x y =
      ∑ i ∈ M, acousticShellPair (ε * ν i) (Y i) (g i) t x y := by
  let S := Icc a c
  let U := fun i => acousticShellPair (ε * ν i) (Y i) (F i)
  let C := fun i => 2 * (acousticTimeCharacter (ε * ν i) t * F i x).re
  let A := fun i (z : Space) => C i * Y i z
  have hA (i) (hi : i ∈ M) : ContDiff ℝ ∞ (A i) :=
    contDiff_const.mul (hY i hi).contDiff
  have eA (i) (z : UnitSphere) : U i t x z = A i z := mul_comm _ _
  have hang :
      sphereLaplacian (fun z => ∑ i ∈ M, U i t x z) y =
        ∑ i ∈ M, sphereLaplacian (U i t x) y := by
    simp_rw [show ∀ i, U i t x = fun z : UnitSphere => A i z from fun i => funext (eA i)]
    rw [sphereLaplacian_restrict (ContDiff.sum hA), sphericalLaplaceAt_finset_sum M
      (fun i hi => (hA i hi).contDiffAt.of_le (by simp))]
    exact Finset.sum_congr rfl fun i hi => (sphereLaplacian_restrict (hA i hi) y).symm
  let Q := fun i r => J i r / (P r : ℂ)
  let W := fun i => acousticShellPair (ε * ν i) (Y i) (Q i)
  have dr (i) (hi : i ∈ M) (τ r : ℝ) (hr : r ∈ S) :
      HasDerivWithinAt (fun z => U i τ z y) (W i τ r y) S r := by
    exact ((Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt r
      (((hs i hi).hasDerivWithinAt_position r hr).const_mul
        (acousticTimeCharacter (ε * ν i) τ))).const_mul 2).const_mul (Y i y)
  have eR (τ r : ℝ) (hr : r ∈ S) :
      derivWithin (fun z => ∑ i ∈ M, U i τ z y) S r = ∑ i ∈ M, W i τ r y :=
    (HasDerivWithinAt.fun_sum fun i hi => dr i hi τ r hr).derivWithin (uniqueDiffOn_Icc hac r hr)
  have eFlux (i) (hi : i ∈ M) :
      EqOn (fun r => P r * derivWithin (fun z => U i t z y) S r)
        (fun r => acousticShellPair (ε * ν i) (Y i) (J i) t r y) S := by
    intro r hr
    change P r * derivWithin (fun z => U i t z y) S r = _
    rw [(dr i hi t r hr).derivWithin (uniqueDiffOn_Icc hac r hr)]
    have e : acousticTimeCharacter (ε * ν i) t * J i r =
        (P r : ℂ) * (acousticTimeCharacter (ε * ν i) t * Q i r) := by
      dsimp only [Q]
      rw [mul_left_comm, mul_comm (P r : ℂ), div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hP r hr))]
    simp only [W, acousticShellPair, e, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    ring
  have dFlux (i) (hi : i ∈ M) :
      DifferentiableWithinAt ℝ (fun r => P r * derivWithin (fun z => U i t z y) S r) S x := by
    have hd := ((Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt x
      (((hs i hi).hasDerivWithinAt_flux x hx).const_mul
        (acousticTimeCharacter (ε * ν i) t))).const_mul 2).const_mul (Y i y)
    exact (hd.congr (eFlux i hi) (eFlux i hi hx)).differentiableWithinAt
  have ediv :
      derivWithin (fun r => P r * derivWithin (fun z => ∑ i ∈ M, U i t z y) S r) S x =
        ∑ i ∈ M, derivWithin (fun r => P r * derivWithin (fun z => U i t z y) S r) S x := by
    rw [← derivWithin_fun_sum (fun i hi => dFlux i hi)]
    apply derivWithin_congr
    · intro r hr
      change P r * derivWithin (fun z => ∑ i ∈ M, U i t z y) S r =
        ∑ i ∈ M, P r * derivWithin (fun z => U i t z y) S r
      rw [eR t r hr, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi => congrArg (P r * ·)
        ((dr i hi t r hr).derivWithin (uniqueDiffOn_Icc hac r hr)).symm
    · rw [eR t x hx, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi => congrArg (P x * ·)
        ((dr i hi t x hx).derivWithin (uniqueDiffOn_Icc hac x hx)).symm
  have etime (i) (hi : i ∈ M) :
      (fun τ => derivWithin (fun z => U i τ z y) S x) = fun τ => W i τ x y :=
    funext fun τ => (dr i hi τ x hx).derivWithin (uniqueDiffOn_Icc hac x hx)
  have htime (i : ι) : DifferentiableAt ℝ (fun τ => W i τ x y) t :=
    (((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_acousticTimeCharacter (ε * ν i) t).mul_const (Q i x))).const_mul 2).const_mul
      (Y i y)).differentiableAt
  have emix :
      deriv (fun τ => derivWithin (fun z => ∑ i ∈ M, U i τ z y) S x) t =
        ∑ i ∈ M, deriv (fun τ => derivWithin (fun z => U i τ z y) S x) t := by
    rw [show (fun τ => derivWithin (fun z => ∑ i ∈ M, U i τ z y) S x) =
      (fun τ => ∑ i ∈ M, W i τ x y) from funext fun τ => eR τ x hx,
      deriv_fun_sum (fun i _ => htime i)]
    exact Finset.sum_congr rfl fun i hi => congrArg (fun f => deriv f t) (etime i hi).symm
  have erad :
      derivWithin (fun z => ∑ i ∈ M, U i t z y) S x =
        ∑ i ∈ M, derivWithin (fun z => U i t z y) S x := by
    rw [eR t x hx]
    exact Finset.sum_congr rfl fun i hi => ((dr i hi t x hx).derivWithin (uniqueDiffOn_Icc hac x hx)).symm
  change acousticShellOperator S ε s B Rstar P b q (fun τ r z => ∑ i ∈ M, U i τ r z) t x y = _
  simp only [acousticShellOperator, ediv, emix, erad, hang, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i hi =>
    (hs i hi).acousticShellPair_equation (hY i hi) hac hP t x hx y


/-- Shell pairs have a jointly smooth ambient extension in the time,
shell radius and angular variables, up to the two radial endpoints. -/
theorem contDiffOn_acousticShellPair_ambient {S : Set ℝ} {w : ℝ}
    {Y : Space → ℝ} {F : ℝ → ℂ}
    (hY : ContDiff ℝ ∞ Y) (hF : ContDiffOn ℝ ∞ F S) :
    ContDiffOn ℝ ∞
      (fun z : (ℝ × ℝ) × Space => Y z.2 * (2 * (acousticTimeCharacter w z.1.1 * F z.1.2).re))
      ((univ ×ˢ S) ×ˢ univ) := by
  have ht : ContDiff ℝ ∞ (acousticTimeCharacter w) := by
    change ContDiff ℝ ∞ (fun t : ℝ => Complex.exp (Complex.I * (w : ℂ) * (t : ℂ)))
    exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  have ht' := (ht.comp (contDiff_fst.comp contDiff_fst)).contDiffOn
    (s := ((univ ×ˢ S) ×ˢ (univ : Set Space)))
  have hF' := hF.comp (contDiff_snd.comp contDiff_fst).contDiffOn
    (show MapsTo (fun z : (ℝ × ℝ) × Space => z.1.2) ((univ ×ˢ S) ×ˢ univ) S from
      fun _ hz => hz.1.2)
  exact (hY.comp contDiff_snd).contDiffOn.mul
    (contDiffOn_const.mul (Complex.reCLM.contDiff.comp_contDiffOn (ht'.mul hF')))

/-- The smooth shell extensions also sum jointly in all chart variables. -/
theorem contDiffOn_acousticShellPairs_ambient {ι : Type*} (M : Finset ι)
    {S : Set ℝ} {w : ι → ℝ} {Y : ι → Space → ℝ} {F : ι → ℝ → ℂ}
    (hY : ∀ i ∈ M, ContDiff ℝ ∞ (Y i)) (hF : ∀ i ∈ M, ContDiffOn ℝ ∞ (F i) S) :
    ContDiffOn ℝ ∞
      (fun z : (ℝ × ℝ) × Space =>
        ∑ i ∈ M, Y i z.2 * (2 * (acousticTimeCharacter (w i) z.1.1 * F i z.1.2).re))
      ((univ ×ˢ S) ×ˢ univ) :=
  ContDiffOn.sum fun i hi => contDiffOn_acousticShellPair_ambient (hY i hi) (hF i hi)


/-- On a physical ray the solid harmonic contributes exactly the degree
power used in the common chart. -/
theorem IsSolidHarmonic.matchedTorusPair_polar {l : ℕ} {Y : Space → ℝ}
    (hY : IsSolidHarmonic l Y) (m : ℤ × ℤ) (θ : OuterTorus) (u : ℝ → ℂ)
    {r : ℝ} (hr : 0 ≤ r) (y : UnitSphere) :
    matchedTorusPair m θ (Y (r • (y : Space))) (u ‖r • (y : Space)‖) =
      matchedTorusPair m θ (Y y) ((r : ℂ) ^ l * u r) := by
  have hy : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  rw [norm_smul, Real.norm_of_nonneg hr, hy, mul_one, hY.homogeneous, matchedTorusPair,
    matchedTorusPair, ← Complex.ofReal_pow]
  have h : ballTimeCharacter m θ * ((r ^ l : ℝ) * u r) =
      (r ^ l : ℝ) * (ballTimeCharacter m θ * u r) := by ring
  rw [h]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- In the physical overlap the source uses the same phase translation and
conjugation as the field, with the additional radial PDE multiplier. -/
theorem matchedTorusPair_ballToShellSource (m : ℤ × ℤ) (Ω : ℝ × ℝ) {ε : ℝ}
    (hε : ε ≠ 0) (θ : OuterTorus) (Y : ℝ)
    (κ d H : ℝ → ℝ) (f : ℝ → ℂ) (ξ : ℝ) :
    matchedTorusPair m θ Y (ballToShellModeSource ε (matchedBallFrequency m Ω ε) κ d H f ξ) =
      ε ^ 2 / (4 * κ ξ) * d ξ * matchedTorusPair m
        (θ + outerPhaseShift (ballPhysicalTorusVelocity Ω ε) (-H ξ)) Y (f ξ) := by
  rw [ballToShellModeSource, mul_assoc]
  have e (b : ℝ) (z : ℂ) :
      matchedTorusPair m θ Y ((b : ℂ) * z) = b * matchedTorusPair m θ Y z := by
    simp only [matchedTorusPair, mul_left_comm (ballTimeCharacter m θ), Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  rw [e, matchedTorusPair_ballToShell m Ω hε, mul_assoc]


/-- Cartesian ball smoothness extends up to the interface. At the center
the open-ball reconstruction supplies smoothness, and away from the center
the smooth radial quotient composes with the Cartesian norm. -/
theorem contDiffOn_acousticModePair_closedBall
    {R ν : ℝ} {Y : Space → ℝ} {u : ℝ → ℂ} (hR : 0 < R)
    (hY : ContDiff ℝ ∞ Y) (hu : ContDiffOn ℝ ∞ u (Icc (-R) R))
    (hint : ContDiffOn ℝ ∞ (fun z : ℝ × Space => acousticModePair ν Y u z.1 z.2)
      (univ ×ˢ Metric.ball 0 R)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Space => acousticModePair ν Y u z.1 z.2)
      (univ ×ˢ Metric.closedBall 0 R) := by
  let S : Set (ℝ × Space) := univ ×ˢ Metric.closedBall 0 R
  have hn : MapsTo (fun z : ℝ × Space => ‖z.2‖) S (Icc (-R) R) := by
    intro z hz
    exact ⟨(neg_nonpos.mpr hR.le).trans (norm_nonneg _),
      by simpa only [Metric.mem_closedBall, dist_zero_right] using hz.2⟩
  have ht : ContDiff ℝ ∞ (fun t : ℝ => acousticTimeCharacter ν t) := by
    simp only [acousticTimeCharacter]
    exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  intro z hz
  by_cases h : z.2 = 0
  · have hi : z ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : Space) R := by
      refine ⟨mem_univ _, ?_⟩
      simpa only [h, Metric.mem_ball, dist_self] using hR
    exact (hint.contDiffAt ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds hi)).contDiffWithinAt
  · have hnorm : ContDiffAt ℝ ∞ (fun z : ℝ × Space => ‖z.2‖) z :=
      (contDiffAt_norm ℝ h).comp z contDiffAt_snd
    have hn' := (hu _ (hn hz)).comp z hnorm.contDiffWithinAt hn
    have ht' := (ht.comp contDiff_fst).contDiffAt.contDiffWithinAt (s := S) (x := z)
    exact ((hY.comp contDiff_snd).contDiffAt.contDiffWithinAt).mul
      (contDiffWithinAt_const.mul
        (Complex.reCLM.contDiff.contDiffAt.comp_contDiffWithinAt z (ht'.mul hn')))

end NLW
