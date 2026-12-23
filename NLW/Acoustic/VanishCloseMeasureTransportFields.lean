module

public import NLW.Acoustic.VanishCloseMeasureTransportSymbols

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The Hamiltonian symbols as derivatives along vector fields

(8.13). The symbols `𝒯 G + (δ - 2 c) G` and `H_{|ζ|²/2} G` of the limiting coefficients are
derivatives of the test along two continuous vector fields, plus a multiple of the test. They are
therefore defined for tests of class `C¹`, and continuous in the `C¹` norm. Here `H_F G` is the
bracket `{F, G}`.

* `measureTransportField`, `measureTransportHamilton`: the two vector fields.
* `measureTransportFirst`, `measureTransportSecond`: the two symbols.
* `measureTransportFirst_eq`, `measureTransportSecond_eq`: the symbols of the finite-scale identity.
* `exists_measureTransport_symbol_bound`: the dependence on the test.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "PS" => ℝ × WeylPhaseAmbient × Space
local notation "WS" => WeylPhaseAmbient × Space

variable {R : ℝ}

/-- The vector field of `𝒯 = ∂_t + H_{B·ζ}` in the scale, the phase, the scaled covector and the position. -/
@[expose] def measureTransportField (L : GraphJoinPlateauLimitSymbols R) (δ : ℝ) (x : PS × Space) :
    PS × Space :=
  ((-δ * x.1.1, slotCovPhaseField L.Ω x.1.2.1, (-δ) • x.1.2.2 -
      ∑ k, (∑ i, x.1.2.2 i * assembleGrad (measureTransportDrift L i) k (x.1.2.1, x.2)) •
        (EuclideanSpace.single k (1 : ℝ) : Space)),
    ∑ i, measureTransportDrift L i (x.1.2.1, x.2) • (EuclideanSpace.single i (1 : ℝ) : Space))

/-- The Hamilton vector field of `|ζ|² / 2` in the limiting metric. -/
@[expose] def measureTransportHamilton (L : GraphJoinPlateauLimitSymbols R) (x : PS × Space) : PS × Space :=
  ((0, 0, -∑ k, (1 / 2 * ∑ i, ∑ j, x.1.2.2 j * (x.1.2.2 i *
      assembleGrad (measureTransportMetric L i j) k (x.1.2.1, x.2))) • (EuclideanSpace.single k (1 : ℝ) : Space)),
    ∑ i, (x.1.2.2 i + ∑ j, x.1.2.2 j * measureTransportMetric L i j (x.1.2.1, x.2)) •
      (EuclideanSpace.single i (1 : ℝ) : Space))

/-- The symbol `𝒯 G + (δ - 2 c) G`. -/
@[expose] def measureTransportFirst (L : GraphJoinPlateauLimitSymbols R) (δ c : ℝ) (G : PS × Space → ℝ)
    (x : PS × Space) : ℝ := fderiv ℝ G x (measureTransportField L δ x) + (δ - 2 * c) * G x

/-- The symbol `H_{|ζ|²/2} G`. -/
@[expose] def measureTransportSecond (L : GraphJoinPlateauLimitSymbols R) (G : PS × Space → ℝ)
    (x : PS × Space) : ℝ := fderiv ℝ G x (measureTransportHamilton L x)

variable (L : GraphJoinPlateauLimitSymbols R) (G : PS × Space → ℝ) (x : PS × Space)

private theorem map_covector (D : PS × Space →L[ℝ] ℝ) (a : Fin 3 → ℝ) :
    D ((0, 0, ∑ k, a k • (EuclideanSpace.single k (1 : ℝ) : Space)), 0) =
      ∑ k, a k * D ((0, 0, EuclideanSpace.single k 1), 0) := by
  let T : Space →L[ℝ] PS × Space := (ContinuousLinearMap.inl ℝ PS Space).comp
    ((ContinuousLinearMap.inr ℝ ℝ (WeylPhaseAmbient × Space)).comp
      (ContinuousLinearMap.inr ℝ WeylPhaseAmbient Space))
  have h := map_sum (D.comp T) (fun k ↦ a k • (EuclideanSpace.single k (1 : ℝ) : Space)) Finset.univ
  refine Eq.trans h (Finset.sum_congr rfl fun k _ ↦ ?_)
  exact (D.comp T).map_smul (a k) _

private theorem map_position (D : PS × Space →L[ℝ] ℝ) (a : Fin 3 → ℝ) :
    D (0, ∑ k, a k • (EuclideanSpace.single k (1 : ℝ) : Space)) =
      ∑ k, a k * D (0, EuclideanSpace.single k 1) := by
  let T : Space →L[ℝ] PS × Space := ContinuousLinearMap.inr ℝ PS Space
  have h := map_sum (D.comp T) (fun k ↦ a k • (EuclideanSpace.single k (1 : ℝ) : Space)) Finset.univ
  refine Eq.trans h (Finset.sum_congr rfl fun k _ ↦ ?_)
  exact (D.comp T).map_smul (a k) _

/-- The first symbol is the one of the finite-scale identity, for the limiting drift. -/
theorem measureTransportFirst_eq (δ c : ℝ) : measureTransportFirst L δ c G x =
    assembleTimeSymbol δ L.Ω G x + assembleDriftSymbol (measureTransportDrift L) G x +
      (δ - 2 * c) * G x := by
  let D := fderiv ℝ G x
  have h : measureTransportField L δ x =
      ((-δ * x.1.1, slotCovPhaseField L.Ω x.1.2.1, (-δ) • x.1.2.2), 0) -
        ((0, 0, ∑ k, (∑ i, x.1.2.2 i * assembleGrad (measureTransportDrift L i) k (x.1.2.1, x.2)) •
          (EuclideanSpace.single k (1 : ℝ) : Space)), 0) +
        (0, ∑ i, measureTransportDrift L i (x.1.2.1, x.2) • (EuclideanSpace.single i (1 : ℝ) : Space)) := by
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
    · change _ = -δ * x.1.1 - 0 + 0
      rw [sub_zero, add_zero]
      rfl
    · change _ = slotCovPhaseField L.Ω x.1.2.1 - 0 + 0
      rw [sub_zero, add_zero]
      rfl
    · exact (add_zero _).symm
    · change _ = (0 : Space) - 0 + _
      rw [sub_zero, zero_add]
      rfl
  unfold measureTransportFirst
  rw [h, map_add, map_sub, map_covector, map_position]
  simp only [assembleTimeSymbol, assembleDriftSymbol, assembleProduct, assembleZeta, assemblePos,
    assembleCov, Fin.sum_univ_three]
  ring

/-- The second symbol is the one of the finite-scale identity, for the limiting metric. -/
theorem measureTransportSecond_eq : measureTransportSecond L G x =
    assembleMetricSymbol (measureTransportMetric L) G x := by
  have h : measureTransportHamilton L x =
      (0, ∑ i, (x.1.2.2 i + ∑ j, x.1.2.2 j * measureTransportMetric L i j (x.1.2.1, x.2)) •
        (EuclideanSpace.single i (1 : ℝ) : Space)) -
      ((0, 0, ∑ k, (1 / 2 * ∑ i, ∑ j, x.1.2.2 j * (x.1.2.2 i *
        assembleGrad (measureTransportMetric L i j) k (x.1.2.1, x.2))) •
          (EuclideanSpace.single k (1 : ℝ) : Space)), 0) := by
    refine Prod.ext (Prod.ext (sub_zero (0 : ℝ)).symm (Prod.ext (sub_zero (0 : WeylPhaseAmbient)).symm ?_))
      (sub_zero _).symm
    exact (zero_sub _).symm
  unfold measureTransportSecond
  rw [h, map_sub, map_covector, map_position]
  simp only [assembleMetricSymbol, assembleProduct, assembleZeta, assemblePos, assembleCov,
    Fin.sum_univ_three]
  ring

variable {L G x} {r : ℝ} (hL : VanishCloseMeasureTransportSymbols L r)

theorem continuous_assembleGrad {P : WS → ℝ} (hP : ContDiff ℝ 8 P) (k : Fin 3) :
    Continuous (assembleGrad P k) :=
  (hP.continuous_fderiv (by norm_num)).clm_apply continuous_const

include hL

/-- The vector field of the transport is continuous. -/
theorem continuous_measureTransportField (δ : ℝ) : Continuous (measureTransportField L δ) := by
  have hz : Continuous fun x : PS × Space ↦ (x.1.2.1, x.2) := continuous_fst.snd.fst.prodMk continuous_snd
  have hc (i : Fin 3) : Continuous fun x : PS × Space ↦ x.1.2.2 i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_fst.snd.snd
  refine ((continuous_const.mul continuous_fst.fst).prodMk (((contDiff_slotCovPhaseField L.Ω).continuous.comp
    continuous_fst.snd.fst).prodMk ((continuous_fst.snd.snd.const_smul (-δ)).sub
      (continuous_finsetSum _ fun k _ ↦ Continuous.smul (continuous_finsetSum _ fun i _ ↦ (hc i).mul
        ((continuous_assembleGrad (hL.drift i) k).comp hz)) continuous_const)))).prodMk
          (continuous_finsetSum _ fun i _ ↦ ((hL.drift i).continuous.comp hz).smul continuous_const)

/-- The Hamilton vector field is continuous. -/
theorem continuous_measureTransportHamilton : Continuous (measureTransportHamilton L) := by
  have hz : Continuous fun x : PS × Space ↦ (x.1.2.1, x.2) := continuous_fst.snd.fst.prodMk continuous_snd
  have hc (i : Fin 3) : Continuous fun x : PS × Space ↦ x.1.2.2 i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_fst.snd.snd
  refine (continuous_const.prodMk (continuous_const.prodMk (Continuous.neg (continuous_finsetSum _ fun k _ ↦
    (continuous_const.mul (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ (hc j).mul
      ((hc i).mul ((continuous_assembleGrad (hL.metric i j) k).comp hz)))).smul continuous_const)))).prodMk
        (continuous_finsetSum _ fun i _ ↦ ((hc i).add (continuous_finsetSum _ fun j _ ↦ (hc j).mul
          ((hL.metric i j).continuous.comp hz))).smul continuous_const)

/-- On a compact set the two symbols depend on the test through its `C¹` norm. -/
theorem exists_measureTransport_symbol_bound (δ c : ℝ) {K : Set (PS × Space)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (G G' : PS × Space → ℝ) (ε : ℝ), ∀ x ∈ K, |G' x - G x| ≤ ε →
      ‖fderiv ℝ G' x - fderiv ℝ G x‖ ≤ ε →
        |measureTransportFirst L δ c G' x - measureTransportFirst L δ c G x| ≤ C * ε ∧
          |measureTransportSecond L G' x - measureTransportSecond L G x| ≤ C * ε := by
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn (continuous_measureTransportField hL δ).continuousOn
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (continuous_measureTransportHamilton hL).continuousOn
  refine ⟨|A| + |B| + |δ - 2 * c|, by positivity, fun G G' ε x hx h₀ h₁ ↦ ?_⟩
  have hε : 0 ≤ ε := (abs_nonneg _).trans h₀
  have hop {v : PS × Space} {a : ℝ} (hv : ‖v‖ ≤ a) :
      |fderiv ℝ G' x v - fderiv ℝ G x v| ≤ ε * |a| := by
    have h := (fderiv ℝ G' x - fderiv ℝ G x).le_opNorm v
    exact h.trans (mul_le_mul h₁ (hv.trans (le_abs_self a)) (norm_nonneg _) hε)
  have e₁ := hop (hA x hx)
  have e₂ := hop (hB x hx)
  have p₁ := mul_nonneg hε (abs_nonneg A)
  have p₂ := mul_nonneg hε (abs_nonneg B)
  have p₃ := mul_nonneg hε (abs_nonneg (δ - 2 * c))
  constructor
  · have he : measureTransportFirst L δ c G' x - measureTransportFirst L δ c G x =
        (fderiv ℝ G' x (measureTransportField L δ x) - fderiv ℝ G x (measureTransportField L δ x)) +
          (δ - 2 * c) * (G' x - G x) := by
      unfold measureTransportFirst
      ring
    have e₃ : |(δ - 2 * c) * (G' x - G x)| ≤ |δ - 2 * c| * ε := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left h₀ (abs_nonneg _)
    rw [he]
    refine (abs_add_le _ _).trans ?_
    linarith only [e₁, e₃, p₂]
  · change |fderiv ℝ G' x _ - fderiv ℝ G x _| ≤ _
    linarith only [e₂, p₁, p₃]

end NLW
