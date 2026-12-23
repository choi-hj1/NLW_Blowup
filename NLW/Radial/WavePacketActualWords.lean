module

public import NLW.Radial.JoinedHighOrderCloseWords
public import NLW.Radial.WavePacketActualFrame
public import NLW.Radial.WavePacketActualGain

import all NLW.Angular.RotationJets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Extensions of smooth coefficients from the charts

Lemma 5.5, the bound of `[S₀, e] ∂ₓ` (`S₀` is `𝒬` in the lemma). A smooth function `e` of the outer
variables whose derivatives `∂ₓ^i Y^b e` with the three scaled rotations `Y` and `1 ≤ i + |b| ≤ 10`
are bounded by `δ` has, at each phase and in each chart, an extension to the whole space of the
chart with derivatives of order one to ten bounded by a numerical multiple of `δ`. The constant does
not depend on the chart, on the radius of the sphere or on the compact set.
-/

public section

open Set
open scoped ContDiff Topology

namespace NLW

local notation "Outer" => ℝ × (ℝ × ℝ) × Space
local notation "Smooth" => joinedSmoothAlgebra Outer

/-- The derivative `∂ₓ^i Y^b e` with letters among the three scaled rotations. -/
@[expose] noncomputable def wavePacketOuterWord (R : ℝ)
    (e : joinedSmoothAlgebra (ℝ × (ℝ × ℝ) × Space))
    (q : ℕ × List (Fin 3)) : joinedSmoothAlgebra (ℝ × (ℝ × ℝ) × Space) :=
  derivationPower joinedSmoothRadial q.1
    (derivationWord (joinedSmoothLetter R) (q.2.map Sum.inr) e)

/-- The derivatives of order one to `n` along `∂ₓ` and the scaled rotations are at most `δ` on
the sphere. -/
@[expose] def WavePacketWordBound (R : ℝ) (n : ℕ) (δ : ℝ)
    (e : joinedSmoothAlgebra (ℝ × (ℝ × ℝ) × Space)) : Prop :=
  ∀ q : ℕ × List (Fin 3), 1 ≤ q.1 + q.2.length → q.1 + q.2.length ≤ n →
    ∀ z : ℝ × (ℝ × ℝ) × Space, ‖z.2.2‖ = 1 → |(wavePacketOuterWord R e q : _ → ℝ) z| ≤ δ

private def nextWord : Option (Fin 3) → ℕ × List (Fin 3) → ℕ × List (Fin 3)
  | none, q => (q.1 + 1, q.2)
  | some k, q => (q.1, k :: q.2)

private theorem order_nextWord (j : Option (Fin 3)) (q : ℕ × List (Fin 3)) :
    (nextWord j q).1 + (nextWord j q).2.length = q.1 + q.2.length + 1 := by
  cases j with
  | none => exact Nat.add_right_comm _ _ _
  | some k => exact (Nat.add_assoc _ _ _).symm

private theorem letter_word (R : ℝ) (e : Smooth) (j : Option (Fin 3)) (q : ℕ × List (Fin 3)) :
    wavePacketLetter R j (wavePacketOuterWord R e q) = wavePacketOuterWord R e (nextWord j q) := by
  cases j with
  | none => rfl
  | some k =>
    exact (derivationPower_comm (f := (joinedSmoothLetter R (Sum.inr k)).toLinearMap)
      (joinedSmoothRadial_letter R (Sum.inr k)) q.1 _).symm

variable {p : UnitSphere} {R M : ℝ} {Θ : ℝ × ℝ}

private theorem contDiff_comp_cutPoint (f : Smooth) :
    ContDiff ℝ ∞ fun y => (f : Outer → ℝ) (wavePacketCutPoint p R M Θ y) := by
  refine (joinedSmoothAlgebra_contDiff f).comp (ContDiff.prodMk ?_ (contDiff_const.prodMk ?_))
  · exact contDiff_const.mul (contDiff_wavePacketLineCut.comp
      (contDiff_const.mul (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).contDiff))
  · exact (sphereFrame p).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
      (contDiff_wavePacketCutGraph.comp
        (R⁻¹ • wavePacketAngular : Space →L[ℝ] EuclideanSpace ℝ (Fin 2)).contDiff)

/-- The word of a smooth function at a point of a chart; the function itself is replaced by its
difference from the value `c`. -/
private noncomputable def chartWord (p : UnitSphere) (R M : ℝ) (Θ : ℝ × ℝ) (e : Smooth) (c : ℝ)
    (q : ℕ × List (Fin 3)) (y : Space) : ℝ :=
  (wavePacketOuterWord R e q : Outer → ℝ) (wavePacketCutPoint p R M Θ y) -
    if q.1 + q.2.length = 0 then c else 0

private theorem hasFDerivAt_chartWord (hM : 0 < M) (e : Smooth) (c : ℝ) (q : ℕ × List (Fin 3))
    (y : Space) : HasFDerivAt (chartWord p R M Θ e c q)
      (∑ j, chartWord p R M Θ e c (nextWord j q) y •
        ((1 : ℝ) • wavePacketFrameCoefficient p R M j y)) y := by
  refine ((hasFDerivAt_wavePacketCutPoint hM (wavePacketOuterWord R e q) y).sub_const
    _).congr_fderiv ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [one_smul, letter_word, chartWord, ite_eq_right (by rw [order_nextWord]; exact Nat.succ_ne_zero _),
    sub_zero]

/-- The derivatives of a smooth function in a chart are bounded by its derivatives along `∂ₓ` and
the scaled rotations at the same point. -/
private theorem exists_chart_jets (n : ℕ) : ∃ A ≥ (0 : ℝ), ∀ {p : UnitSphere} {R M : ℝ}
    {Θ : ℝ × ℝ}, 1 ≤ R → 1 ≤ M → ∀ (e : Smooth) (c : ℝ) (y : Space) {B : ℝ}, 0 ≤ B →
      (∀ q : ℕ × List (Fin 3), q.1 + q.2.length ≤ n → |chartWord p R M Θ e c q y| ≤ B) →
      ‖iteratedFDeriv ℝ n (fun y => (e : Outer → ℝ) (wavePacketCutPoint p R M Θ y) - c) y‖ ≤
        A * B := by
  choose D hD hb using exists_wavePacketFrameCoefficient_jets
  obtain ⟨A, hA, h⟩ := exists_norm_iteratedFDerivWithin_of_word_system Space D hD nextWord
    (fun q => q.1 + q.2.length) (fun j q => (order_nextWord j q).le) n
  refine ⟨A, hA, fun {p R M Θ} hR hM e c y B hB hq => ?_⟩
  have hM' : 0 < M := one_pos.trans_le hM
  have h₁ := h (wavePacketFrameCoefficient p R M) (s := univ) (K := univ) uniqueDiffOn_univ
    subset_rfl (fun j => (contDiff_wavePacketFrameCoefficient j).contDiffOn)
    (fun n j y _ => by
      rw [iteratedFDerivWithin_univ]
      exact hb n hR hM j y) (chartWord p R M Θ e c) 1 le_rfl
    (fun q => ((contDiff_comp_cutPoint (wavePacketOuterWord R e q)).sub contDiff_const).contDiffOn)
    (fun q y _ => by
      rw [fderivWithin_univ]
      exact (hasFDerivAt_chartWord hM' e c q y).fderiv) y (mem_univ y) (0, []) B hB
    (fun q hq' => hq q (hq'.trans_eq (Nat.zero_add n)))
  rw [iteratedFDerivWithin_univ, one_pow, mul_one] at h₁
  exact h₁

private theorem abs_cutPoint_le (hM : 0 ≤ M) {B : ℝ} (hB : ∀ t, |wavePacketLineCut t| ≤ B)
    (y : Space) : |wavePacketCutRadial M y| ≤ M * B := by
  rw [wavePacketCutRadial, abs_mul, abs_of_nonneg hM]
  exact mul_le_mul_of_nonneg_left (hB _) hM

/-- The values of a smooth function in a chart are bounded. -/
private theorem exists_comp_cutPoint_le (hM : 0 ≤ M) (f : Smooth) :
    ∃ B : ℝ, ∀ y, |(f : Outer → ℝ) (wavePacketCutPoint p R M Θ y)| ≤ B := by
  obtain ⟨B, hB⟩ := hasCompactSupport_wavePacketLineCut.exists_bound_of_continuous
    contDiff_wavePacketLineCut.continuous
  have hK : IsCompact (Icc (-(M * B)) (M * B) ×ˢ (({Θ} : Set (ℝ × ℝ)) ×ˢ
      Metric.sphere (0 : Space) 1)) :=
    isCompact_Icc.prod (isCompact_singleton.prod (isCompact_sphere 0 1))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (joinedSmoothAlgebra_contDiff f).continuous.continuousOn
  refine ⟨C, fun y => hC _ ⟨abs_le.1 (abs_cutPoint_le hM hB y), rfl, ?_⟩⟩
  rw [mem_sphere_zero_iff_norm]
  exact norm_wavePacketCutDirection p R y

private theorem exists_words_le (hM : 0 ≤ M) (e : Smooth) (n : ℕ) : ∃ B ≥ (0 : ℝ),
    ∀ q : ℕ × List (Fin 3), q.1 + q.2.length ≤ n → ∀ y, |chartWord p R M Θ e 0 q y| ≤ B := by
  choose B hB using fun q => exists_comp_cutPoint_le (p := p) (R := R) (Θ := Θ) hM
    (wavePacketOuterWord R e q)
  let C (i k : ℕ) : ℝ := ∑ f : Fin k → Fin 3, |B (i, List.ofFn f)|
  have hC (i k : ℕ) : 0 ≤ C i k := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨∑ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1), C i k,
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => hC i k, fun q hq y => ?_⟩
  have h₁ : |B q| ≤ C q.1 q.2.length := by
    have h := Finset.single_le_sum (f := fun f : Fin q.2.length → Fin 3 => |B (q.1, List.ofFn f)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ q.2.get)
    rwa [List.ofFn_get] at h
  have h₂ : C q.1 q.2.length ≤ ∑ k ∈ Finset.range (n + 1), C q.1 k :=
    Finset.single_le_sum (f := C q.1) (fun k _ => hC _ k)
      (Finset.mem_range.2 (Nat.lt_succ_of_le ((Nat.le_add_left _ _).trans hq)))
  have h₃ := Finset.single_le_sum (f := fun i => ∑ k ∈ Finset.range (n + 1), C i k)
    (fun i _ => Finset.sum_nonneg fun k _ => hC i k)
      (Finset.mem_range.2 (Nat.lt_succ_of_le ((Nat.le_add_right _ _).trans hq)))
  rw [chartWord, ite_self, sub_zero]
  exact (hB q y).trans ((le_abs_self _).trans (h₁.trans (h₂.trans h₃)))

private theorem norm_iteratedFDeriv_ofReal {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ)
    (y : Space) : ‖iteratedFDeriv ℝ n (fun y => (f y : ℂ)) y‖ = ‖iteratedFDeriv ℝ n f y‖ :=
  Complex.ofRealLI.norm_iteratedFDeriv_comp_left (hf.contDiffAt) (by exact_mod_cast le_top)

/-- Lemma 5.5, the bound of `[S₀, e] ∂ₓ`: the derivatives of order one to ten in a chart of a smooth
function of the outer variables are at most a numerical multiple of its derivatives along `∂ₓ` and
the scaled rotations. The function agrees with its extension on a compact set in the central part of
the chart. -/
theorem exists_wavePacketExtension : ∃ A ≥ (1 : ℝ), ∀ {p : UnitSphere} {R δ : ℝ} {K : Set Space}
    {Θ : ℝ × ℝ} {e : joinedSmoothAlgebra (ℝ × (ℝ × ℝ) × Space)} {E : UnitSphere × ℝ → ℝ},
    1 ≤ R → 0 ≤ δ → IsCompact K → (∀ y ∈ K, 2 * ‖wavePacketAngular y‖ ≤ R) →
    WavePacketWordBound R 10 δ e → (∀ z, E z = (e : _ → ℝ) (z.2, Θ, (z.1 : Space))) →
      ∃ g, IsWavePacketExtension p R (A * δ) K E g := by
  choose A hA hj using exists_chart_jets
  refine ⟨1 + ∑ i ∈ Finset.range 11, A i, le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _ => hA i), fun {p R δ K Θ e E} hR hδ hK hKR he hE => ?_⟩
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn
    (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).continuous.continuousOn
  let M := max 1 M₀
  have hM : 1 ≤ M := le_max_left _ _
  have hM' : 0 < M := one_pos.trans_le hM
  let g : Space → ℝ := fun y => (e : Outer → ℝ) (wavePacketCutPoint p R M Θ y)
  have hg : ContDiff ℝ ∞ g := contDiff_comp_cutPoint e
  refine ⟨g, hg, ⟨Complex.ofRealCLM.contDiff.comp hg, fun n => ?_⟩,
    exists_comp_cutPoint_le hM'.le e, fun i hi₁ hi₂ y => ?_, fun y hy => ?_⟩
  · obtain ⟨B, hB, hb⟩ := exists_words_le (p := p) (R := R) (Θ := Θ) hM'.le e n
    refine ⟨0, A n * B, fun y => ?_⟩
    rw [pow_zero, mul_one, norm_iteratedFDeriv_ofReal hg]
    have h := hj n (p := p) (Θ := Θ) hR hM e 0 y hB fun q hq => hb q hq y
    simpa only [sub_zero] using h
  · rw [norm_iteratedFDeriv_ofReal hg]
    have h := hj i (p := p) (Θ := Θ) hR hM e (g y) y hδ fun q hq => by
      by_cases h₀ : q.1 + q.2.length = 0
      · have h₁ : q = (0, []) := Prod.ext (Nat.eq_zero_of_add_eq_zero_right h₀)
          (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_add_eq_zero_left h₀))
        subst h₁
        rw [chartWord, ite_eq_left h₀]
        change |g y - g y| ≤ δ
        rwa [sub_self, abs_zero]
      · rw [chartWord, ite_eq_right h₀, sub_zero]
        exact he q (Nat.one_le_iff_ne_zero.2 h₀) (hq.trans hi₂) _
          (norm_wavePacketCutDirection p R y)
    have h₂ : iteratedFDeriv ℝ i (fun y => g y - g y) y = 0 := by
      simp only [sub_self, iteratedFDeriv_fun_zero]
    have h₃ (c : ℝ) : iteratedFDeriv ℝ i (fun y => g y - c) y = iteratedFDeriv ℝ i g y := by
      have h₄ := iteratedFDeriv_sub_apply (i := i) (x := y)
        (hg.contDiffAt.of_le (by exact_mod_cast le_top))
        (contDiff_const (c := c) : ContDiff ℝ i fun _ : Space => c).contDiffAt
      refine h₄.trans ?_
      rw [iteratedFDeriv_const_of_ne (Nat.one_le_iff_ne_zero.1 hi₁), Pi.zero_apply, sub_zero]
    rw [← h₃ (g y)]
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hδ)
    exact (Finset.single_le_sum (f := A) (fun i _ => hA i)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi₂))).trans (le_add_of_nonneg_left zero_le_one)
  · have h₀ : |y 0| ≤ M := (hM₀ y hy).trans (le_max_right _ _)
    have hR' : 0 < R := one_pos.trans_le hR
    rw [hE]
    change _ = (e : Outer → ℝ) (wavePacketCutRadial M y, Θ, wavePacketCutDirection p R y)
    have h₁ : ‖wavePacketAngular y‖ < R := by linarith only [hKR y hy, hR']
    rw [wavePacketCutRadial_eq hM' h₀, wavePacketCutDirection_eq hR' (hKR y hy),
      ← coe_frameChartDirection h₁]
    rfl

end NLW
