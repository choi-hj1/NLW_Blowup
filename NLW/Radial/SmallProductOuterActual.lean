module

public import NLW.Radial.SmallProductOuter
public import NLW.Radial.JoinedHighOrderActualSmall
public import NLW.Radial.JoinedHighOrderActualCutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The averaged small operator on the outer interval for the actual cutoff

Proposition 5.8, (5.43), and step 3 of the proof. For the actual cutoff `θ` and the average `Π_τ`,
the operator `Π E Π` and its commutator with `θ^l ∂_x^l Y^b`, `l + |b| ≤ m`, are bounded in the
weighted norm on `[a, b]` by the size of the coefficients and by the norm of order `m` of the field
on `[a, b + 2 δ]`. The constant depends only on `m`, the bound of the coefficients of `∂_Ω` and the
bound of the tangential average. In particular it does not depend on `τ`, on the radius `S` or on
`ε`. Here `0 < ε ≤ 1`, the tangential average is assumed to satisfy `SmallTangentialAverage`, and
the coefficients `SmallOuterCoefficient`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff

namespace NLW

local notation "Space₃" => EuclideanSpace ℝ (Fin 3)
local notation "Cell" => (ℝ × ℝ) × Space₃
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Letters" => Fin 2 ⊕ Fin 3
local notation "Frame" => Option (Option (Fin 3))

/-- A calculus on the outer interval whose radial derivative is `∂_x`, whose letters are
combinations of the torus derivatives and the scaled rotations and whose cutoff is the actual `θ`.
The coefficients of `∂_Ω` have sum at most `Ω₀`. This contains the calculus with all letters and the
calculus with the letters `∂_Ω` and the rotations only. -/
structure SmallOuterCalculus (S ε Ω₀ : ℝ) (d : JoinedOuterCalculus Letters Smooth) : Prop where
  dx : d.dx = joinedSmoothRadial
  letter : ∀ j, ∃ c : Letters → ℝ, ∀ u, d.Y j u = ∑ i, c i • joinedSmoothLetter S i u
  theta : d.θ = joinedSmoothRadialFunction (joinedOuterTheta ε) (contDiff_joinedOuterTheta ε)
  relations : d.LetterRelations
  time : ∑ j, |d.time j| ≤ Ω₀

/-- The coefficients of the outer part of the small operator for the interval
`[a, b]`: the product estimate of order `m` with the bound `η`, period one in the
torus variables and support in `x ≥ a + 2`. The product estimate holds with the
bound `C η` for coefficients of uniformly local `H^m` norm at most `η`
(`SmallLocalBound.productCoefficient`), and it holds for coefficients with derivatives along the
letters at most `η` (`smallOuterCoefficient_of_sup`). -/
structure SmallOuterCoefficient (d : JoinedOuterCalculus Letters Smooth) (S : ℝ) {ρ : Cell → ℝ}
    (hρ : Continuous ρ) (m : ℕ) (η a b : ℝ) (e : Smooth) : Prop where
  product : d.ProductCoefficient (smallSeminorm S (a + 2) b hρ) (smallSeminorm S (a + 1) b hρ) m η e
  periodic : e ∈ smallPeriodic
  support : e ∈ smallRadialIdeal (a + 2)

/-- The powers `θ ^ l`, `l ≤ m`, of the cutoff have three derivatives bounded uniformly in
`0 < ε ≤ 1`. -/
theorem exists_joinedOuterTheta_pow_deriv_le (m : ℕ) : ∃ B : ℝ, 1 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∀ l ≤ m, ∀ x, |deriv (fun x => joinedOuterTheta ε x ^ l) x| ≤ B ∧
      |deriv (deriv fun x => joinedOuterTheta ε x ^ l) x| ≤ B ∧
      |deriv (deriv (deriv fun x => joinedOuterTheta ε x ^ l)) x| ≤ B := by
  obtain ⟨D, hD₁, hD⟩ := exists_iteratedDeriv_joinedOuterTheta_le 3
  have hD₀ : 0 ≤ D := zero_le_one.trans hD₁
  -- the derivatives of the powers through order three
  have hpow (l : ℕ) : ∃ B : ℝ, 1 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ i ≤ 3, ∀ x,
      |iteratedDeriv i (fun x => joinedOuterTheta ε x ^ l) x| ≤ B := by
    induction l with
    | zero =>
      refine ⟨1, le_rfl, fun ε hε hε₁ i hi x => ?_⟩
      simp only [pow_zero]
      rw [iteratedDeriv_const]
      split_ifs <;> simp
    | succ l ih =>
      obtain ⟨B, hB₁, hB⟩ := ih
      have hB₀ : 0 ≤ B := zero_le_one.trans hB₁
      refine ⟨8 * (B * D), by nlinarith [mul_le_mul hB₁ hD₁ zero_le_one hB₀],
        fun ε hε hε₁ i hi x => ?_⟩
      have hK : 1 ≤ radialCut ε :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε₁ (by norm_num)
      have hK₀ : 0 < radialCut ε := zero_lt_one.trans_le hK
      have hr : ε / radialCut ε ≤ 1 := (div_le_one hK₀).2 (hε₁.trans hK)
      have hθ (j : ℕ) (hj : j ≤ 3) : |iteratedDeriv j (joinedOuterTheta ε) x| ≤ D :=
        (hD ε hε.le hK₀ x j hj).trans
          (mul_le_of_le_one_right hD₀ (pow_le_one₀ (by positivity) hr))
      have hc := contDiff_joinedOuterTheta ε
      have h : (fun x => joinedOuterTheta ε x ^ (l + 1)) =
          (fun x => joinedOuterTheta ε x ^ l) * joinedOuterTheta ε := by
        funext x
        exact pow_succ _ _
      rw [h, iteratedDeriv_mul ((hc.pow l).contDiffAt.of_le (by exact_mod_cast le_top))
        (hc.contDiffAt.of_le (by exact_mod_cast le_top))]
      calc
        _ ≤ ∑ j ∈ Finset.range (i + 1), |(i.choose j : ℝ) *
            iteratedDeriv j (fun x => joinedOuterTheta ε x ^ l) x *
              iteratedDeriv (i - j) (joinedOuterTheta ε) x| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (B * D) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          rw [abs_mul, abs_mul, Nat.abs_cast, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (hB ε hε hε₁ j (hj.trans hi) x)
            (hθ _ ((Nat.sub_le _ _).trans hi)) (abs_nonneg _) hB₀) (Nat.cast_nonneg _)
        _ = 2 ^ i * (B * D) := by
          rw [← Finset.sum_mul]
          congr 1
          exact_mod_cast Nat.sum_range_choose i
        _ ≤ _ := by
          have h₂ : (2 : ℝ) ^ i ≤ 8 :=
            (pow_le_pow_right₀ one_le_two hi).trans (by norm_num)
          exact mul_le_mul_of_nonneg_right h₂ (by positivity)
  choose B hB₁ hB using hpow
  have hB₀ (l : ℕ) : 0 ≤ B l := zero_le_one.trans (hB₁ l)
  refine ⟨1 + ∑ l ∈ Finset.range (m + 1), B l,
    le_add_of_nonneg_right (Finset.sum_nonneg fun l _ => hB₀ l), fun ε hε hε₁ l hl x => ?_⟩
  have hle : B l ≤ 1 + ∑ l ∈ Finset.range (m + 1), B l :=
    (Finset.single_le_sum (fun l _ => hB₀ l) (Finset.mem_range.2 (Nat.lt_succ_of_le hl))).trans
      (le_add_of_nonneg_left zero_le_one)
  have h (i : ℕ) (hi : i ≤ 3) := (hB l ε hε hε₁ i hi x).trans hle
  have h₁ := h 1 (by norm_num)
  have h₂ := h 2 (by norm_num)
  have h₃ := h 3 le_rfl
  simp only [iteratedDeriv_succ, iteratedDeriv_zero] at h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

/-- A tangential average with a larger constant. -/
theorem SmallTangentialAverage.mono {S : ℝ} {ρ : Cell → ℝ} {hρ : Continuous ρ}
    {T : Smooth →ₗ[ℝ] Smooth} {C C' : ℝ} (h : SmallTangentialAverage S hρ T C) (hC : C ≤ C') :
    SmallTangentialAverage S hρ T C' where
  radial := h.radial
  letter := h.letter
  mul := h.mul
  periodic := h.periodic
  support := h.support
  norm_le a b u hu := (h.norm_le a b u hu).trans (mul_le_mul_of_nonneg_right hC (apply_nonneg _ _))

private theorem radialFunction_pow (ε : ℝ) (l : ℕ) :
    joinedSmoothRadialFunction (joinedOuterTheta ε) (contDiff_joinedOuterTheta ε) ^ l =
      joinedSmoothRadialFunction (fun x => joinedOuterTheta ε x ^ l)
        ((contDiff_joinedOuterTheta ε).pow l) := by
  refine Subtype.ext <| funext fun z => ?_
  rw [Subalgebra.coe_pow]
  rfl

/-- The powers of the cutoff as radial functions with bounded derivatives. -/
private theorem exists_radialMultiplier (m : ℕ) : ∃ D : ℝ, 1 ≤ D ∧ ∀ {S ε Ω₀ : ℝ}
    {d : JoinedOuterCalculus Letters Smooth}, SmallOuterCalculus S ε Ω₀ d → 0 < ε → ε ≤ 1 →
      ∀ {ρ : Cell → ℝ} (hρ : Continuous ρ) (a b : ℝ), ∀ l ≤ m,
        d.RadialMultiplier (smallSeminorm S a b hρ) (m ^ 2 * D ^ 2) (d.θ ^ l) := by
  obtain ⟨D, hD₁, hD⟩ := exists_iteratedDeriv_joinedOuterTheta_le 2
  refine ⟨D, hD₁, fun {S ε Ω₀ d} hd hε hε₁ ρ hρ a b l hl => ?_⟩
  have hK : 1 ≤ radialCut ε := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε₁ (by norm_num)
  have hK₀ : 0 < radialCut ε := zero_lt_one.trans_le hK
  have hr : ε / radialCut ε ≤ 1 := (div_le_one hK₀).2 (hε₁.trans hK)
  have hder (i : ℕ) (hi : i ≤ 2) (u : Smooth) :
      smallSeminorm S a b hρ (derivationPower joinedSmoothRadial i
        (joinedSmoothRadialFunction (joinedOuterTheta ε) (contDiff_joinedOuterTheta ε)) * u) ≤
        D * smallSeminorm S a b hρ u :=
    joinedWeightedSeminorm_mul_le _ _ u (Eventually.of_forall fun z => by
      rw [derivationPower_radialFunction_apply]
      exact (hD ε hε.le hK₀ _ i hi).trans
        (mul_le_of_le_one_right (zero_le_one.trans hD₁) (pow_le_one₀ (by positivity) hr)))
  refine JoinedOuterCalculus.radialMultiplier_pow hD₁ (fun u => ?_) (fun u => ?_) (fun u => ?_) hl
  · have h := joinedWeightedSeminorm_mul_le (joinedOuterMeasure_memLp (a := a) (b := b)
      isCompact_smallCellSet (ae_smallCellMeasure S) (hρ.comp continuous_snd)) (c := 1)
      (joinedSmoothRadialFunction (joinedOuterTheta ε) (contDiff_joinedOuterTheta ε)) u
      (Eventually.of_forall fun z => by
        change |joinedOuterTheta ε z.1| ≤ 1
        rw [abs_of_nonneg (joinedOuterTheta_nonneg ε _)]
        exact joinedOuterTheta_le_one ε _)
    rw [one_mul] at h
    rw [hd.theta]
    exact h
  · rw [hd.theta, hd.dx]
    exact hder 1 one_le_two u
  · rw [hd.theta, hd.dx]
    exact hder 2 le_rfl u

/-- Proposition 5.8, (5.43), and step 3 of the proof: the averaged small operator `Π E Π` on the
outer interval, for coefficients satisfying the product estimate of order `m` with the bound `η`,
supported in `x ≥ a + 2`. The derivatives through order `m - 1` and the commutators with `θ^l ∂_x^l
Y^b`, `l + |b| ≤ m`, are bounded on `[a, b]` by `C η` times the norm of order `m` of the field on
`[a, b + 2 δ]`. No derivative of order `m + 2` of the field occurs, and the constant is uniform in
the width `τ`. -/
theorem exists_smallOuter_averaged_estimate (m : ℕ) {C_T Ω₀ : ℝ} (hC_T : 0 ≤ C_T) (hΩ₀ : 0 ≤ Ω₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S ε : ℝ} {d : JoinedOuterCalculus Letters Smooth},
      SmallOuterCalculus S ε Ω₀ d → 0 < ε → ε ≤ 1 → ∀ {ρ : Cell → ℝ} (hρ : Continuous ρ)
      {T : Smooth →ₗ[ℝ] Smooth}, SmallTangentialAverage S hρ T C_T →
      ∀ {δ τ : ℝ}, δ ≤ 1 → |τ| ≤ δ → ∀ {a b η : ℝ}, 0 ≤ η → ∀ {e₂ : Frame → Frame → Smooth}
      {e₁ : Frame → Smooth} {e₀ : Smooth},
      (∀ k n, SmallOuterCoefficient d S hρ m η a (b + δ) (e₂ k n)) →
      (∀ k, SmallOuterCoefficient d S hρ m η a (b + δ) (e₁ k)) →
      SmallOuterCoefficient d S hρ m η a (b + δ) e₀ → ∀ {F : Smooth}, F ∈ smallPeriodic →
      let Q := smallOuterAverage T τ
      let X := d.orderNorm (smallSeminorm S a (b + 2 * δ) hρ) m F
      (∀ i (w : List Letters), i + w.length < m → smallSeminorm S a b hρ
        (d.D i (d.W w (Q (d.smallOperator e₂ e₁ e₀ (Q F))))) ≤ C * (η * X)) ∧
      ∀ l (w : List Letters), l + w.length ≤ m → smallSeminorm S a b hρ
        (d.θ ^ l * d.D l (d.W w (Q (d.smallOperator e₂ e₁ e₀ (Q F)))) -
          Q (d.smallOperator e₂ e₁ e₀ (Q (d.θ ^ l * d.D l (d.W w F))))) ≤ C * (η * X) := by
  obtain ⟨B, hB₁, hB⟩ := exists_joinedOuterTheta_pow_deriv_le m
  obtain ⟨D, hD₁, hD⟩ := exists_radialMultiplier m
  have hB₀ : 0 ≤ B := zero_le_one.trans hB₁
  have hk := smallKernelConstant_nonneg
  set q := smallKernelConstant * (B * C_T) with hqdef
  have hq₀ : 0 ≤ q := by positivity
  -- the two constants, with `Ω₀` in place of the sum of the coefficients of `∂_Ω`
  set C₁ := q ^ 2 * (31 * 2 ^ m * (1 + Ω₀)) with hC₁
  set C₂ := JoinedOuterCalculus.averagedConstant m Ω₀ (m ^ 2 * D ^ 2) q with hC₂
  have hmono {T₀ : ℝ} (h : T₀ ≤ Ω₀) :
      JoinedOuterCalculus.averagedConstant m T₀ (m ^ 2 * D ^ 2) q ≤ C₂ := by
    rw [hC₂]
    unfold JoinedOuterCalculus.averagedConstant JoinedOuterCalculus.smallConstant
    gcongr
  have hC₂₀ : 0 ≤ C₂ := by
    rw [hC₂]
    unfold JoinedOuterCalculus.averagedConstant JoinedOuterCalculus.smallConstant
    positivity
  have hC₁₀ : 0 ≤ C₁ := by positivity
  refine ⟨C₁ + C₂, add_nonneg hC₁₀ hC₂₀, ?_⟩
  intro S ε d hd hε hε₁ ρ hρ T hT δ τ hδ hτ a b η hη e₂ e₁ e₀ h₂ h₁ h₀ F hF Q X
  have hT' : SmallTangentialAverage S hρ T (B * C_T) := hT.mono (le_mul_of_one_le_left hC_T hB₁)
  have hav : d.SmallAverage Q smallPeriodic (smallRadialIdeal (a + 2)) (smallSeminorm S a b hρ)
      (smallSeminorm S (a + 2) (b + δ) hρ) (smallSeminorm S (a + 1) (b + δ) hρ)
      (smallSeminorm S a (b + 2 * δ) hρ) q :=
    smallAverage_outer hT' (by positivity) hd.dx hd.letter hδ hτ
  have hX : 0 ≤ X := JoinedOuterCalculus.orderNorm_nonneg _ _ _ _
  have hηX : 0 ≤ η * X := by positivity
  have hsum := hd.time
  refine ⟨fun i w hi => ?_, fun l w hl => ?_⟩
  · refine (hav.averaged_le hd.relations hq₀ hη (fun k n => (h₂ k n).product)
      (fun k => (h₁ k).product) h₀.product (fun k n => (h₂ k n).periodic)
      (fun k => (h₁ k).periodic) h₀.periodic (fun k n => (h₂ k n).support)
      (fun k => (h₁ k).support) h₀.support hF hi).trans ?_
    calc
      _ ≤ C₁ * (η * X) := by
        rw [hC₁]
        gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₂₀) hηX
  · have hθl : d.θ ^ l = joinedSmoothRadialFunction (fun x => joinedOuterTheta ε x ^ l)
        ((contDiff_joinedOuterTheta ε).pow l) := by rw [hd.theta, radialFunction_pow]
    have hmul (a' b' : ℝ) : d.RadialMultiplier (smallSeminorm S a' b' hρ) (m ^ 2 * D ^ 2)
        (d.θ ^ l) := hD hd hε hε₁ hρ a' b' l (by omega)
    have hcomm : d.SmallAverageComm Q smallPeriodic (smallRadialIdeal (a + 2))
        (smallSeminorm S a b hρ) (smallSeminorm S (a + 2) (b + δ) hρ)
        (smallSeminorm S (a + 1) (b + δ) hρ) (smallSeminorm S a (b + 2 * δ) hρ) q (d.θ ^ l) := by
      have hB' := hB ε hε hε₁ l (by omega)
      have h := smallAverageComm_outer (d := d) (a := a) (b := b) hT hd.dx hδ hτ
        ((contDiff_joinedOuterTheta ε).pow l) hB₀ (fun x => (hB' x).1) (fun x => (hB' x).2.1)
        (fun x => (hB' x).2.2)
      rw [hθl]
      rwa [show B * (smallKernelConstant * C_T) = q by rw [hqdef]; ring] at h
    have hθP : d.θ ∈ smallPeriodic := by
      rw [hd.theta]
      exact radialFunction_mem_smallPeriodic (contDiff_joinedOuterTheta ε)
    refine (hav.averaged_comm_le hd.relations hq₀ hη (fun k n => (h₂ k n).product)
      (fun k => (h₁ k).product) h₀.product (fun k n => (h₂ k n).periodic)
      (fun k => (h₁ k).periodic) h₀.periodic (fun k n => (h₂ k n).support)
      (fun k => (h₁ k).support) h₀.support hθP hF (c := m ^ 2 * D ^ 2) (by positivity) hl
      (hmul _ _).le_one (hmul _ _) fun _ => hcomm).trans ?_
    exact (mul_le_mul_of_nonneg_right (hmono hsum) hηX).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁₀) hηX)

end NLW
