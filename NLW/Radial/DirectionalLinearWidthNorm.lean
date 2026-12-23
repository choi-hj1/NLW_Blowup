module

public import NLW.Radial.DirectionalLinearWidth

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Averages of small width in `L²`

Section 5.6 (`τ → 0`). For a family of averages with variable width, for which the integrals over
the parameters are bounded uniformly in the width, all derivatives of the averages are bounded in
`L²` by the derivatives of the function, uniformly in the width `0 ≤ s ≤ s₀`. The difference of the
averages of widths `τ` and zero is of size `τ` in `L²`, with a loss of one derivative. The bounds of
the derivatives are under the hypotheses of `exists_lineWidth_jet_le` and
`exists_lineWidth_sub_jet_le`.
-/

public section

open Filter Finset MeasureTheory
open scoped ContDiff ENNReal Topology

namespace NLW

variable {E P J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P] [Fintype J] (T : Set E) (π : Measure P)
  [IsFiniteMeasureOnCompacts π] [SFinite π] {Ψ : P × (ℝ × E) → E} (hΨ : ContDiff ℝ ∞ Ψ) {K : Set P}
  (hK : IsCompact K) {μ ν : Measure E}

/-- The functions with the periods `T`. -/
@[expose] def LinePeriods (u : joinedSmoothAlgebra E) : Prop :=
  ∀ e ∈ T, ∀ z, (u : E → ℝ) (z + e) = (u : E → ℝ) z

/-- The property `LineKernelWindow` of the averages, uniformly for the widths `0 ≤ s ≤ s₀`. -/
@[expose] def LineWidthWindow (Ψ : P × (ℝ × E) → E) (K : Set P) (μ ν : Measure E) (s₀ C₀ : ℝ) : Prop :=
  ∀ s ∈ Set.Icc 0 s₀, LineKernelWindow T π K (fun q : P × E => Ψ (q.1, (s, q.2))) μ ν C₀

variable {T π}

omit [NormedSpace ℝ E] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [IsFiniteMeasureOnCompacts π] in
/-- The window property for the parameters `(s, p)`, `0 ≤ s ≤ τ`, with the additional factor `τ`. -/
private theorem LineWidthWindow.integrate [SFinite μ] {s₀ C₀ : ℝ} (hΨ : Continuous Ψ)
    (hW : LineWidthWindow T π Ψ K μ ν s₀ C₀) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 s₀) :
    LineKernelWindow T ((volume : Measure ℝ).prod π) (Set.Icc 0 τ ×ˢ K)
      (fun q : (ℝ × P) × E => Ψ (q.1.2, (q.1.1, q.2))) μ ν (τ * C₀) := by
  intro H hH hT
  have hm : Measurable fun x : E × (ℝ × P) => H (Ψ (x.2.2, (x.2.1, x.1))) :=
    hH.comp (hΨ.comp (continuous_snd.snd.prodMk (continuous_snd.fst.prodMk continuous_fst))).measurable
  have hm' : Measurable fun x : E × ℝ => ∫⁻ p in K, H (Ψ (p, (x.2, x.1))) ∂π :=
    Measurable.lintegral_prod_right' (f := fun x : (E × ℝ) × P => H (Ψ (x.2, (x.1.2, x.1.1))))
      (hH.comp (hΨ.comp (continuous_snd.prodMk (continuous_fst.snd.prodMk
        continuous_fst.fst))).measurable)
  calc
    _ = ∫⁻ w, (∫⁻ s in Set.Icc 0 τ, ∫⁻ p in K, H (Ψ (p, (s, w))) ∂π) ∂μ := by
      refine lintegral_congr fun w => ?_
      rw [← Measure.prod_restrict]
      exact lintegral_prod _ (hm.comp measurable_prodMk_left).aemeasurable
    _ = ∫⁻ s in Set.Icc 0 τ, ∫⁻ w, ∫⁻ p in K, H (Ψ (p, (s, w))) ∂π ∂μ :=
      lintegral_lintegral_swap hm'.aemeasurable
    _ ≤ ∫⁻ _s in Set.Icc 0 τ, ENNReal.ofReal C₀ * ∫⁻ z, H z ∂ν :=
      setLIntegral_mono' measurableSet_Icc fun s hs => hW s ⟨hs.1, hs.2.trans hτ.2⟩ H hH hT
    _ = _ := by
      rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_mul hτ.1]
      ring

variable (hμ : ∀ f : joinedSmoothAlgebra E, MemLp (f : E → ℝ) 2 μ)
  (hν : ∀ f : joinedSmoothAlgebra E, MemLp (f : E → ℝ) 2 ν) {Q : Set E} (hQ : IsCompact Q)
  (hμQ : ∀ᵐ w ∂μ, w ∈ Q) {s₀ C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hW : LineWidthWindow T π Ψ K μ ν s₀ C₀)
  {X : J → Derivation ℝ (joinedSmoothAlgebra E) (joinedSmoothAlgebra E)}

include hQ hμQ hC₀ hW in
omit [Fintype J] [SFinite π] in
/-- The averages with a smooth kernel are bounded in `L²`, uniformly for the widths `0 ≤ s ≤ s₀`. -/
theorem exists_lineWidth_norm_le {n : P × (ℝ × E) → ℝ} (hn : ContDiff ℝ ∞ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc 0 s₀, ∀ u : joinedSmoothAlgebra E, LinePeriods T u →
      joinedWeightedSeminorm hμ (lineWidthOp π hΨ hK hn s u) ≤ C * joinedWeightedSeminorm hν u := by
  obtain ⟨M, hM⟩ := (hK.prod ((isCompact_Icc (a := (0 : ℝ)) (b := s₀)).prod
    hQ)).exists_bound_of_continuousOn hn.continuous.continuousOn
  refine ⟨max M 0 * √(Fintype.card Unit * (π K).toReal * C₀), by positivity, fun s hs u hu => ?_⟩
  have hin : ContDiff ℝ ∞ fun q : P × E => ((q.1, (s, q.2)) : P × (ℝ × E)) :=
    contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
  have h := lineKernel_norm_le (J := Unit) (T := T) hμ hν hC₀ (le_max_right M 0)
    (hΨ.comp hin).continuous hK.measure_lt_top.ne (hW s hs) (F := lineWidthOp π hΨ hK hn s u)
    (u := fun _ => u) (fun _ => hu) (hμQ.mono fun w hw => by
      rw [Finset.univ_unique, Finset.sum_singleton]
      exact lineKernel_enorm_le (hΨ.comp hin) hK (hn.comp hin) (Q := Q) (fun p hp w hw =>
        (hM (p, (s, w)) ⟨hp, hs, hw⟩).trans (le_max_left _ _)) u hw)
  rwa [Finset.univ_unique, Finset.sum_singleton] at h

include hQ hμQ hC₀ hW in
/-- Section 5.6, `τ → 0`: the difference of the averages of widths `τ` and zero with a smooth kernel
is bounded in `L²` by `C τ` times the norm of the function and of its first derivatives. -/
theorem exists_lineWidth_sub_norm_le [SFinite μ] (hr : LineWidthField Ψ X fun _ => (1, 0))
    (hX : ∀ j u, LinePeriods T u → LinePeriods T (X j u)) {n : P × (ℝ × E) → ℝ} (hn : ContDiff ℝ ∞ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Set.Icc 0 s₀, ∀ u : joinedSmoothAlgebra E, LinePeriods T u →
      joinedWeightedSeminorm hμ (lineWidthOp π hΨ hK hn τ u - lineWidthOp π hΨ hK hn 0 u) ≤
        C * τ * smallJet (joinedWeightedSeminorm hν) X 1 u := by
  obtain ⟨M, hM, h⟩ := exists_lineWidth_sub_le π hΨ hK hn hr hQ s₀
  refine ⟨M * √(Fintype.card (Option J) * (π K).toReal * C₀), by positivity, fun τ hτ u hu => ?_⟩
  have hfin : ((volume : Measure ℝ).prod π) (Set.Icc 0 τ ×ˢ K) = ENNReal.ofReal τ * π K := by
    rw [Measure.prod_prod, Real.volume_Icc, sub_zero]
  have hc : Continuous fun q : (ℝ × P) × E => Ψ (q.1.2, (q.1.1, q.2)) :=
    hΨ.continuous.comp (continuous_fst.snd.prodMk (continuous_fst.fst.prodMk continuous_snd))
  have h₁ := lineKernel_norm_le (J := Option J) (T := T) hμ hν (mul_nonneg hτ.1 hC₀) hM hc
    (by
      rw [hfin]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK.measure_lt_top.ne)
    (hW.integrate hΨ.continuous hτ)
    (F := lineWidthOp π hΨ hK hn τ u - lineWidthOp π hΨ hK hn 0 u)
    (u := fun j => j.elim u fun j => X j u) (fun j => by
      rcases j with - | j
      · exact hu
      · exact hX j u hu) (hμQ.mono fun w hw => h u τ hτ w hw)
  refine h₁.trans (le_of_eq ?_)
  rw [hfin, ENNReal.toReal_mul, ENNReal.toReal_ofReal hτ.1,
    show (Fintype.card (Option J) : ℝ) * (τ * (π K).toReal) * (τ * C₀) =
      τ ^ 2 * (Fintype.card (Option J) * (π K).toReal * C₀) by ring, Real.sqrt_mul (sq_nonneg τ),
    Real.sqrt_sq hτ.1, Fintype.sum_option]
  change M * (τ * _) * (joinedWeightedSeminorm hν u + ∑ j, joinedWeightedSeminorm hν (X j u)) =
    M * _ * τ * (joinedWeightedSeminorm hν u + ∑ j, joinedWeightedSeminorm hν (X j u))
  ring

section Jets

variable (hX : ∀ j u, LinePeriods T u → LinePeriods T (X j u))
  (hfield : ∀ i, ∃ R : E → E, LineWidthField Ψ X (fun x => (0, R x.2)) ∧
    ∀ (u : joinedSmoothAlgebra E) (w : E), (X i u : E → ℝ) w = fderiv ℝ (u : E → ℝ) w (R w))

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [FiniteDimensional ℝ P]
  [SFinite π] in
include hfield in
/-- A derivative of an average is a sum of averages of the function and of its derivatives. -/
theorem exists_lineWidth_letter {n : P × (ℝ × E) → ℝ} (hn : ContDiff ℝ ∞ n) (i : J) :
    ∃ n' : Option J → P × (ℝ × E) → ℝ, ∃ hn' : ∀ j, ContDiff ℝ ∞ (n' j),
      ∀ (u : joinedSmoothAlgebra E) (s : ℝ), X i (lineWidthOp π hΨ hK hn s u) =
        ∑ j : Option J, lineWidthOp π hΨ hK (hn' j) s (j.elim u fun j => X j u) := by
  obtain ⟨R, hR, hXR⟩ := hfield i
  obtain ⟨n', hn', h⟩ := exists_lineWidth_fderiv π hΨ hK hn hR
  refine ⟨n', hn', fun u s => Subtype.ext <| funext fun w => ?_⟩
  obtain ⟨h₁, h₂⟩ := h u (s, w)
  have h₃ := congrArg (fun L => L (R w)) (h₁.hasFDerivAt.comp w (hasFDerivAt_prodMk_right s w)).fderiv
  rw [hXR]
  refine Eq.trans h₃ (h₂.trans ?_)
  rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]

include hQ hμQ hC₀ hW hX hfield in
omit [SFinite π] in
/-- The derivatives of order at most `k` of the averages are bounded in `L²` by those of the function,
uniformly for the widths `0 ≤ s ≤ s₀`. -/
theorem exists_lineWidth_jet_le (k : ℕ) {n : P × (ℝ × E) → ℝ} (hn : ContDiff ℝ ∞ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc 0 s₀, ∀ u : joinedSmoothAlgebra E, LinePeriods T u →
      smallJet (joinedWeightedSeminorm hμ) X k (lineWidthOp π hΨ hK hn s u) ≤
        C * smallJet (joinedWeightedSeminorm hν) X k u := by
  induction k generalizing n with
  | zero => exact exists_lineWidth_norm_le hΨ hK hμ hν hQ hμQ hC₀ hW hn
  | succ k ih =>
    obtain ⟨C₁, hC₁, h₁⟩ := exists_lineWidth_norm_le hΨ hK hμ hν hQ hμQ hC₀ hW hn
    choose n' hn' hl using exists_lineWidth_letter (π := π) hΨ hK hfield hn
    choose C hC h using fun i j => ih (hn' i j)
    refine ⟨C₁ + ∑ i, ∑ j, C i j, add_nonneg hC₁ (sum_nonneg fun i _ => sum_nonneg fun j _ => hC i j),
      fun s hs u hu => ?_⟩
    have hN := smallJet_nonneg (joinedWeightedSeminorm hν) X (k + 1) u
    rw [add_mul, sum_mul]
    refine add_le_add ((h₁ s hs u hu).trans (mul_le_mul_of_nonneg_left (le_smallJet _ X (k + 1) u) hC₁))
      (sum_le_sum fun i _ => ?_)
    rw [hl, sum_mul]
    refine (smallJet_sum_le _ _ _ _ _).trans (sum_le_sum fun j _ => ?_)
    rcases j with - | j
    · exact (h i none s hs u hu).trans (mul_le_mul_of_nonneg_left (smallJet_le_succ _ _ _ _) (hC i none))
    · exact (h i (some j) s hs _ (hX j u hu)).trans
        (mul_le_mul_of_nonneg_left (smallJet_field_le _ X k j u) (hC i (some j)))

include hQ hμQ hC₀ hW hX hfield in
/-- Section 5.6, `τ → 0`: the derivatives of order at most `k` of the difference of the averages of
widths `τ` and zero are bounded in `L²` by `C τ` times the derivatives of order at most `k + 1` of
the function. -/
theorem exists_lineWidth_sub_jet_le [SFinite μ] (hr : LineWidthField Ψ X fun _ => (1, 0)) (k : ℕ)
    {n : P × (ℝ × E) → ℝ} (hn : ContDiff ℝ ∞ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Set.Icc 0 s₀, ∀ u : joinedSmoothAlgebra E, LinePeriods T u →
      smallJet (joinedWeightedSeminorm hμ) X k (lineWidthOp π hΨ hK hn τ u - lineWidthOp π hΨ hK hn 0 u) ≤
        C * τ * smallJet (joinedWeightedSeminorm hν) X (k + 1) u := by
  induction k generalizing n with
  | zero => exact exists_lineWidth_sub_norm_le hΨ hK hμ hν hQ hμQ hC₀ hW hr hX hn
  | succ k ih =>
    obtain ⟨C₁, hC₁, h₁⟩ := exists_lineWidth_sub_norm_le hΨ hK hμ hν hQ hμQ hC₀ hW hr hX hn
    choose n' hn' hl using exists_lineWidth_letter (π := π) hΨ hK hfield hn
    choose C hC h using fun i j => ih (hn' i j)
    refine ⟨C₁ + ∑ i, ∑ j, C i j, add_nonneg hC₁ (sum_nonneg fun i _ => sum_nonneg fun j _ => hC i j),
      fun τ hτ u hu => ?_⟩
    rw [add_mul, add_mul, sum_mul, sum_mul]
    refine add_le_add ((h₁ τ hτ u hu).trans (mul_le_mul_of_nonneg_left (smallJet_mono _ _ (by omega) u)
      (mul_nonneg hC₁ hτ.1))) (sum_le_sum fun i _ => ?_)
    rw [map_sub, hl, hl, ← sum_sub_distrib, sum_mul, sum_mul]
    refine (smallJet_sum_le _ _ _ _ _).trans (sum_le_sum fun j _ => ?_)
    rcases j with - | j
    · exact (h i none τ hτ u hu).trans (mul_le_mul_of_nonneg_left (smallJet_le_succ _ _ _ _)
        (mul_nonneg (hC i none) hτ.1))
    · exact (h i (some j) τ hτ _ (hX j u hu)).trans (mul_le_mul_of_nonneg_left
        (smallJet_field_le _ X (k + 1) j u) (mul_nonneg (hC i (some j)) hτ.1))

end Jets

end NLW
