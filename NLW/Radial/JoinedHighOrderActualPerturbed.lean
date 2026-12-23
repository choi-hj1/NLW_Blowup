module

public import NLW.Radial.JoinedHighOrderActualFinal
public import NLW.Radial.JoinedHighOrderActualSmall
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The estimate of order `m` with a small perturbation on the outer interval

Section 5.4, (5.38) and (5.12). For the actual joined operator the small perturbation acts on the
outer representation, its component in the ball is taken to be zero, and it is not averaged. No
support condition on its coefficients is imposed. The large perturbation keeps its radial average
for positive widths. If the derivatives of its coefficients through order `m` are at most `ε^{B_m}`,
all the commutator bounds of the estimate of order `m` hold, and the basic estimate (5.40) for the
perturbed operator is the only analytic input for the bound on the outer interval.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Space₃" => EuclideanSpace ℝ (Fin 3)
local notation "Cell" => (ℝ × ℝ) × Space₃
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Frame" => Option (Option (Fin 3))

/-- The perturbation of order at most two on the outer interval in the fields `∂_x, ∂_Ω` and the
rotations divided by `S`, applied to the outer representation of a joined field. -/
@[expose] noncomputable def joinedSmallOuter (ε ℓ α : ℝ) (v : ℝ → ℝ)
    (hP : ContDiff ℝ ∞ (joinedOuterP ε ℓ α v)) (hb : ContDiff ℝ ∞ (joinedOuterB ε ℓ α))
    (hq : ContDiff ℝ ∞ (joinedOuterQ ε ℓ α v)) (S : ℝ) (Ω : ℝ × ℝ) (P₁ : Smooth) (τ : ℝ)
    (e₂ : Frame → Frame → Smooth) (e₁ : Frame → Smooth) (e₀ : Smooth) :
    Ball × Smooth →ₗ[ℝ] Smooth :=
  (joinedActualCalculus ε ℓ α v hP hb hq S Ω P₁ τ).smallOperator e₂ e₁ e₀ ∘ₗ
    LinearMap.snd ℝ Ball Smooth

/-- The derivatives of a coefficient through order `m` are at most `η` on the
support of the measure. -/
@[expose] def JoinedSmallCoefficient (m : ℕ) (η S : ℝ) (M : Measure Outer) (e : Smooth) : Prop :=
  ∀ (i : ℕ) (b : List (Fin 2 ⊕ Fin 3)), i + b.length ≤ m → ∀ᵐ z ∂M,
    |(derivationPower joinedSmoothRadial i (derivationWord (joinedSmoothLetter S) b e) :
      Outer → ℝ) z| ≤ η

section Actual

variable {ε ℓ α : ℝ} {v : ℝ → ℝ}
  {hP : ContDiff ℝ ∞ (joinedOuterP ε ℓ α v)} {hb : ContDiff ℝ ∞ (joinedOuterB ε ℓ α)}
  {hq : ContDiff ℝ ∞ (joinedOuterQ ε ℓ α v)} {S : ℝ} {Ω : ℝ × ℝ} {P₁ : Smooth} {τ : ℝ}

/-- The commutation relations hold for the actual letters when `S ≥ 1`. -/
theorem joinedActualCalculus_letterRelations (hS : 1 ≤ S) :
    (joinedActualCalculus ε ℓ α v hP hb hq S Ω P₁ τ).LetterRelations where
  torus i j a := joinedSmoothLetter_torus S i j a
  rotation i k := by
    have hS₀ : 0 < S := zero_lt_one.trans_le hS
    have hc : |S⁻¹| ≤ 1 := by
      rw [abs_of_pos (inv_pos.2 hS₀)]
      exact inv_le_one_of_one_le₀ hS
    have h : k = i ∨ k = i + 1 ∨ i = k + 1 := by
      revert i k
      decide
    rcases h with rfl | rfl | rfl
    · exact ⟨0, k, by simp, fun a => by rw [zero_smul, add_zero]⟩
    · refine ⟨-S⁻¹, i + 2, by rwa [abs_neg], fun a => ?_⟩
      exact sub_eq_iff_eq_add'.1 (joinedSmoothLetter_rotation_comm S i a)
    · refine ⟨S⁻¹, k + 2, hc, fun a => ?_⟩
      have h₁ := sub_eq_iff_eq_add'.1 (joinedSmoothLetter_rotation_comm S k a)
      change joinedSmoothLetter S (Sum.inr (k + 1)) (joinedSmoothLetter S (Sum.inr k) a) =
        joinedSmoothLetter S (Sum.inr k) (joinedSmoothLetter S (Sum.inr (k + 1)) a) +
          S⁻¹ • joinedSmoothLetter S (Sum.inr (k + 2)) a
      rw [h₁]
      module
  rot_eq_one _ := rfl

/-- The sum of the coefficients of `∂_Ω` is `|Ω₁| + |Ω₂|`. -/
theorem joinedActualCalculus_sum_time :
    ∑ j, |(joinedActualCalculus ε ℓ α v hP hb hq S Ω P₁ τ).time j| = |Ω.1| + |Ω.2| := by
  change ∑ j : Fin 2 ⊕ Fin 3, |(Sum.elim (fun i : Fin 2 => if i = 0 then Ω.1 else Ω.2)
    (fun _ => (0 : ℝ)) j)| = _
  simp [Fin.sum_univ_two]

variable {M : Measure Outer} (hμ : ∀ f : Smooth, MemLp (f : Outer → ℝ) 2 M)

/-- The powers of the actual cutoff have bounded derivatives. -/
theorem exists_joinedActual_radialMultiplier (m : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {ε ℓ α : ℝ} {v : ℝ → ℝ} {hP : ContDiff ℝ ∞ (joinedOuterP ε ℓ α v)}
      {hb : ContDiff ℝ ∞ (joinedOuterB ε ℓ α)} {hq : ContDiff ℝ ∞ (joinedOuterQ ε ℓ α v)} {S : ℝ}
      {Ω : ℝ × ℝ} {P₁ : Smooth} {τ : ℝ} {M : Measure Outer}
      (hμ : ∀ f : Smooth, MemLp (f : Outer → ℝ) 2 M), 0 < ε → ε ≤ 1 → ∀ l ≤ m,
      (joinedActualCalculus ε ℓ α v hP hb hq S Ω P₁ τ).RadialMultiplier
        (joinedWeightedSeminorm hμ) (m ^ 2 * D ^ 2)
        ((joinedActualCalculus ε ℓ α v hP hb hq S Ω P₁ τ).θ ^ l) := by
  obtain ⟨D, hD₁, hD⟩ := exists_iteratedDeriv_joinedOuterTheta_le 2
  refine ⟨D, hD₁, fun {ε ℓ α v hP hb hq S Ω P₁ τ M} hμ hε hε₁ l hl => ?_⟩
  have hK : 1 ≤ radialCut ε := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε₁ (by norm_num)
  have hK₀ : 0 < radialCut ε := zero_lt_one.trans_le hK
  have hr₀ : 0 ≤ ε / radialCut ε := by positivity
  have hr : ε / radialCut ε ≤ 1 := (div_le_one hK₀).2 (hε₁.trans hK)
  have hder (i : ℕ) (hi : i ≤ 2) (u : Smooth) :
      joinedWeightedSeminorm hμ (derivationPower joinedSmoothRadial i
        (joinedSmoothRadialFunction (joinedOuterTheta ε) (contDiff_joinedOuterTheta ε)) * u) ≤
        D * joinedWeightedSeminorm hμ u :=
    joinedWeightedSeminorm_mul_le hμ _ u (Eventually.of_forall fun z => by
      rw [derivationPower_radialFunction_apply]
      exact (hD ε hε.le hK₀ _ i hi).trans
        (mul_le_of_le_one_right (zero_le_one.trans hD₁) (pow_le_one₀ hr₀ hr)))
  refine JoinedOuterCalculus.radialMultiplier_pow hD₁ (fun u => ?_)
    (fun u => hder 1 one_le_two u) (fun u => hder 2 le_rfl u) hl
  have h := joinedWeightedSeminorm_mul_le hμ (c := 1)
    (joinedSmoothRadialFunction (joinedOuterTheta ε) (contDiff_joinedOuterTheta ε)) u
    (Eventually.of_forall fun z => by
      change |joinedOuterTheta ε z.1| ≤ 1
      rw [abs_of_nonneg (joinedOuterTheta_nonneg ε _)]
      exact joinedOuterTheta_le_one ε _)
  rwa [one_mul] at h

theorem JoinedSmallCoefficient.coefficientBound {m : ℕ} {η : ℝ} {e : Smooth}
    (h : JoinedSmallCoefficient m η S M e) :
    (joinedActualCalculus ε ℓ α v hP hb hq S Ω P₁ τ).CoefficientBound
      (joinedWeightedSeminorm hμ) m η e := fun i b hib u =>
  joinedWeightedSeminorm_mul_le hμ _ u (h i b hib)

end Actual

/-- Section 5.5, (5.12) at order `m` on the outer interval for the actual joined operator with a
small perturbation of second order on the outer interval, with zero ball component. The small term
is unaveraged and no support condition on it is assumed; the large term keeps the radial average of
width `τ`. The coefficients of the perturbation have derivatives through order `m` at most `ε^{B_m}`
with `B_m = orderExponent m a + 1`. The only analytic input is the basic estimate (5.40) for the
perturbed operator. -/
theorem exists_eventually_joinedActual_perturbed_order_estimate (m : ℕ) {a : ℕ} (ha : 3 ≤ a)
    {ℓ C₀ C₁ Ω₀ : ℝ} (hℓ : 0 < ℓ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hΩ₀ : 0 ≤ Ω₀) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ pexp : ℕ, Odd pexp → |(pexp : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      let α : ℝ := 2 / ((pexp : ℝ) - 1)
      ∀ v : ℝ → ℝ, IsActualRadialSlope α v →
      ∀ (hP : ContDiff ℝ ∞ (joinedOuterP ε ℓ α v)) (hb : ContDiff ℝ ∞ (joinedOuterB ε ℓ α))
        (hq : ContDiff ℝ ∞ (joinedOuterQ ε ℓ α v)) (S : ℝ) (Ω : ℝ × ℝ), 1 ≤ S →
        |Ω.1| + |Ω.2| ≤ Ω₀ →
      ∀ (ν : Measure Cell) [IsFiniteMeasure ν] (T : Set Cell) (hT : IsCompact T)
        (hν : ∀ᵐ y ∂ν, y ∈ T) (w : Cell → ℝ) (hw : Continuous w), (∀ y, 0 < w y) →
      ∀ P₁ : Smooth,
      let M := joinedOuterMeasure (-3 * radialCut ε / ε) ((radialCut ε - 1) / ε) ν
        (fun z => w z.2)
      let hμ : ∀ f : Smooth, MemLp (f : Outer → ℝ) 2 M :=
        joinedOuterMeasure_memLp hT hν (hw.comp continuous_snd)
      let N := joinedWeightedSeminorm hμ
      let N₂ := joinedWeightedSeminorm fun f => (hμ f).restrict (joinedThetaRegion ε)ᶜ
      JoinedLargeCoefficient m C₁ ε S M P₁ →
      ∃ δ > 0, ∀ τ : ℝ, |τ| ≤ δ →
      ∀ (Lb : Ball →ₗ[ℝ] Ball)
        (hLb : ∀ j f, joinedBallLetter S j (Lb f) = Lb (joinedBallLetter S j f))
        (e₂ : Frame → Frame → Smooth) (e₁ : Frame → Smooth) (e₀ : Smooth),
      (∀ k n, JoinedSmallCoefficient m (ε ^ (JoinedCommutedProblem.orderExponent m a + 1)) S M
        (e₂ k n)) →
      (∀ k, JoinedSmallCoefficient m (ε ^ (JoinedCommutedProblem.orderExponent m a + 1)) S M
        (e₁ k)) →
      JoinedSmallCoefficient m (ε ^ (JoinedCommutedProblem.orderExponent m a + 1)) S M e₀ →
      ∀ {d s r : ℝ → ℝ} (hd : ContDiff ℝ ∞ d) (hs : ContDiff ℝ ∞ s) (hr : ContDiff ℝ ∞ r)
        (Ib : Ball → ℝ), (∀ f, 0 ≤ Ib f) → ∀ (Nb : Seminorm ℝ Ball) (Cb : ℝ),
      0 ≤ Cb → Cb ≤ ε⁻¹ ^ a →
      let p := joinedActualProblem ε ℓ α v hP hb hq S Ω P₁ τ Lb hLb
        (joinedSmallOuter ε ℓ α v hP hb hq S Ω P₁ τ e₂ e₁ e₀) 0
      let 𝓑 := joinedActualEnergy p.toJoinedOuterCalculus N Ib ε
      let adm := joinedAdmissible (-3 * radialCut ε / ε) (joinedInterfaceSet ε)
        (joinedTransition hd hs hr Ω)
      p.BasicEstimate N Nb 𝓑 adm m ε C₀ Cb →
      ∀ {z h : Ball × Smooth} {H : ℝ}, z ∈ adm →
        p.L z.2 + p.T 0 z.2 + p.Ex z = h.2 → p.Lb z.1 = h.1 →
        p.SourceBound N Nb m h H →
        (∀ i b, i + b.length + 1 ≤ m → N₂ (p.D i (p.W b h.2)) ≤ H) →
        p.orderNorm N m z.2 ≤ ε⁻¹ ^ JoinedCommutedProblem.orderExponent m a * H := by
  obtain ⟨D, hD₁, hD⟩ := exists_joinedActual_radialMultiplier m
  set C := JoinedOuterCalculus.smallConstant m Ω₀ (m ^ 2 * D ^ 2) with hC
  have hC' : 0 ≤ C := by
    rw [hC, JoinedOuterCalculus.smallConstant]
    positivity
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min 1 (1 / (C + 1)) by positivity),
    exists_eventually_joinedActual_order_estimate m ha hℓ hC₀ hC₁ hΩ₀] with ε hε hmain
  have hε₀ : 0 < ε := hε.1
  have hε₁ : ε ≤ 1 := hε.2.le.trans (min_le_left _ _)
  have hCε : C * ε ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : 0 < C + 1)).1 (hε.2.le.trans (min_le_right _ _))
    linarith
  intro pexp hodd hp α v hv hP hb hq S Ω hS hΩ ν _ T hT hν w hw hw₀ P₁ M hμ N N₂ hP₁
  obtain ⟨δ, hδ, hmain⟩ := hmain pexp hodd hp v hv hP hb hq S Ω hΩ ν T hT hν w hw hw₀ P₁ hP₁
  refine ⟨δ, hδ, ?_⟩
  intro τ hτ Lb hLb e₂ e₁ e₀ he₂ he₁ he₀ d s r hd hs hr Ib hIb Nb Cb hCb₀ hCb p 𝓑 adm hbasic
    z h H hz hx hbe hH hH₂
  set c := JoinedCommutedProblem.orderExponent m a with hc
  have hrel : p.toJoinedOuterCalculus.LetterRelations := joinedActualCalculus_letterRelations hS
  have hη : 0 ≤ ε ^ (c + 1) := by positivity
  have hX₀ : 0 ≤ p.orderNorm N m z.2 := JoinedOuterCalculus.orderNorm_nonneg _ _ _ _
  have hH₀ : 0 ≤ H := (apply_nonneg N _).trans (hH.outer 0 [] (Nat.zero_le _))
  have hS₀ : 0 ≤ p.energySum 𝓑 m z :=
    joinedLowSum_nonneg (joinedWordSum_nonneg fun _ _ => Real.sqrt_nonneg _) _
  have htime : ∑ j, |p.time j| ≤ Ω₀ :=
    (joinedActualCalculus_sum_time (ε := ε) (ℓ := ℓ) (α := α) (v := v) (hP := hP) (hb := hb)
      (hq := hq) (S := S) (Ω := Ω) (P₁ := P₁) (τ := τ)).le.trans hΩ
  -- the size of the commutators
  have hsize {B : ℝ} (hB : B ≤ C) :
      B * (ε ^ (c + 1) * p.orderNorm N m z.2) ≤ ε ^ c * (p.orderNorm N m z.2 + 0) := by
    rw [add_zero]
    calc
      _ ≤ C * (ε ^ (c + 1) * p.orderNorm N m z.2) :=
        mul_le_mul_of_nonneg_right hB (mul_nonneg hη hX₀)
      _ = C * ε * (ε ^ c * p.orderNorm N m z.2) := by ring
      _ ≤ 1 * (ε ^ c * p.orderNorm N m z.2) := mul_le_mul_of_nonneg_right hCε (by positivity)
      _ = _ := one_mul _
  have hlow : ∀ i b, i + b.length < m →
      N (p.D i (p.W b (p.Ex z))) ≤ ε ^ c * (p.orderNorm N m z.2 + 0) := fun i b hib => by
    refine (hrel.smallOperator_le hη (fun k n => (he₂ k n).coefficientBound hμ)
      (fun k => (he₁ k).coefficientBound hμ) (he₀.coefficientBound hμ) hib).trans (hsize ?_)
    have h₁ : (2 : ℝ) ^ m * (1 + ∑ j, |p.time j|) ≤ 2 ^ m * (1 + Ω₀) := by gcongr
    have h₂ : (0 : ℝ) ≤ 2 * m + 3 * (m ^ 2 * D ^ 2) := by positivity
    rw [hC, JoinedOuterCalculus.smallConstant]
    linarith
  have hθ (l : ℕ) (hl : l ≤ m) : p.RadialMultiplier N (m ^ 2 * D ^ 2) (p.θ ^ l) :=
    hD hμ hε₀ hε₁ l hl
  have hN₂ (f : Smooth) : N₂ f ≤ N f := joinedWeightedSeminorm_restrict_le hμ _ f
  have hmain' := hmain τ hτ Lb hLb (joinedSmallOuter ε ℓ α v hP hb hq S Ω P₁ τ e₂ e₁ e₀) 0
    hd hs hr Ib hIb Nb Cb hCb₀ hCb hbasic (z := z) (h := h) (H := H) (Nball := 0) (e := ε ^ c) hz
    hx ((add_zero _).trans hbe) hH hH₂ le_rfl (by positivity) le_rfl
    { outer := fun i b hib => ((hθ i (by omega)).le_one _).trans (hlow i b (by omega))
      outer_comm := fun l b hlb => by
        refine (hrel.smallOperator_comm_le hη (by positivity)
          (fun k n => (he₂ k n).coefficientBound hμ) (fun k => (he₁ k).coefficientBound hμ)
          (he₀.coefficientBound hμ) hlb (hθ l (by omega))).trans (hsize ?_)
        have h₁ : (2 : ℝ) ^ m * (1 + ∑ j, |p.time j|) ≤ 2 ^ m * (1 + Ω₀) := by gcongr
        rw [hC, JoinedOuterCalculus.smallConstant, JoinedOuterCalculus.smallConstant]
        linarith
      ball_comm := fun l b _ => by
        have h₁ : p.ballPart l b (p.Eb z) - p.Eb (p.pair z l b) = 0 := by
          change p.ballPart l b 0 - 0 = 0
          rw [map_zero, sub_zero]
        rw [h₁, map_zero]
        positivity }
    (fun i b hib => (hN₂ _).trans (hlow i b (by omega)))
    (by
      have h₁ : 0 ≤ ε⁻¹ ^ a := by positivity
      have h₂ : 0 ≤ ε ^ c * (p.orderNorm N m z.2 + 0) := by positivity
      exact add_nonneg (mul_nonneg h₁ (add_nonneg (add_nonneg hS₀ hX₀) hH₀)) h₂)
  rwa [add_zero] at hmain'

end NLW
