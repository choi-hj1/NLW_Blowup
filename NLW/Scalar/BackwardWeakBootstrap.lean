module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Time regularity from a weak primitive on a Banach scale -/

public section

namespace NLW

open Filter MeasureTheory Set

variable {E F G H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace F] in
private theorem intervalIntegrable_clm_apply_of_locallyIntegrable
    {A : ℝ → E →L[ℝ] F} {z : ℝ → E} (hA : Continuous A) (hz : LocallyIntegrable z)
    (a b : ℝ) : IntervalIntegrable (fun t => A t (z t)) volume a b := by
  have hzI := (hz.integrableOn_isCompact (k := uIcc a b) isCompact_uIcc).mono_set uIoc_subset_uIcc
  obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn hA.continuousOn
  rw [intervalIntegrable_iff]
  refine (hzI.norm.const_mul M).mono' ?_ ?_
  · exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hA.aestronglyMeasurable.prodMk hzI.aestronglyMeasurable)
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_uIoc] with t ht
    exact ((A t).le_opNorm (z t)).trans
      (mul_le_mul_of_nonneg_right (hM t (uIoc_subset_uIcc ht)) (norm_nonneg _))

omit [CompleteSpace F] in
private theorem integral_eq_zero_of_ae_past {f : ℝ → F} {a t : ℝ}
    (hf : ∀ᵐ s ∂volume, s < a → f s = 0) (ht : t ≤ a) :
    (∫ s in a..t, f s) = 0 := by
  apply intervalIntegral.integral_zero_ae
  filter_upwards [hf, volume.ae_ne a] with s hs hne hmem
  rw [uIoc_of_ge ht] at hmem
  exact hs (lt_of_le_of_ne hmem.2 hne)

private theorem hasDerivAt_embed_primitive {z : ℝ → F} {g : ℝ → G}
    (j : F →L[ℝ] G) {a : ℝ}
    (hz : ∀ t, IntervalIntegrable z volume a t) (hg : Continuous g)
    (h : (fun t => j (z t)) =ᵐ[volume] g) (t : ℝ) :
    HasDerivAt (fun u => j (∫ s in a..u, z s)) (g t) t := by
  have heq : (fun u => j (∫ s in a..u, z s)) = fun u => ∫ s in a..u, g s := by
    funext u
    rw [← j.intervalIntegral_comp_comm (hz u)]
    exact intervalIntegral.integral_congr_ae (h.mono fun _ hs _ => hs)
  rw [heq]
  exact (hg.integral_hasStrictDerivAt a t).hasDerivAt

omit [CompleteSpace G] in
private theorem contDiff_one_of_hasDerivAt_continuous {f g : ℝ → G}
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g) : ContDiff ℝ 1 f := by
  refine contDiff_one_iff_deriv.mpr ⟨fun t => (hf t).differentiableAt, ?_⟩
  simpa only [funext fun t => (hf t).deriv] using hg

variable {a : ℝ} {z : ℝ → E} {B C : ℝ → E →L[ℝ] F} {B_low : ℝ → F →L[ℝ] G}

/-- An almost-everywhere Volterra identity gives a continuous representative at the
first lower spatial level. At the next level this representative is continuously
differentiable, with derivative given by the lowered operator and the inner primitive. -/
theorem exists_continuous_and_contDiff_one_of_ae_volterra
    (i : E →L[ℝ] F) (j : F →L[ℝ] G)
    (hz : LocallyIntegrable z) (hB : Continuous B) (hC : Continuous C)
    (hB_low : Continuous B_low) (hB_compat : ∀ t x, j (B t x) = B_low t (i x))
    (hpast : ∀ᵐ t ∂volume, t < a → z t = 0)
    (hprimitive : ∀ᵐ t ∂volume, i (z t) =
      ∫ s in a..t, B s (z s) + ∫ r in a..s, C r (z r)) :
    ∃ (Z : ℝ → F) (Y : ℝ → G),
      Continuous Z ∧ (Z =ᵐ[volume] fun t => i (z t)) ∧
      Continuous Y ∧ (∀ t, Y t = j (∫ r in a..t, C r (z r))) ∧
      ContDiff ℝ 1 (fun t => j (Z t)) ∧
      (∀ t, HasDerivAt (fun s => j (Z s)) (B_low t (Z t) + Y t) t) ∧
      (∀ t ≤ a, Z t = 0 ∧ Y t = 0) := by
  let P (t : ℝ) : F := ∫ r in a..t, C r (z r)
  let Z (t : ℝ) : F := ∫ s in a..t, B s (z s) + P s
  let Y (t : ℝ) : G := j (P t)
  have hP : Continuous P :=
    intervalIntegral.continuous_primitive (intervalIntegrable_clm_apply_of_locallyIntegrable hC hz) a
  have hInt (s t : ℝ) : IntervalIntegrable (fun r => B r (z r) + P r) volume s t :=
    (intervalIntegrable_clm_apply_of_locallyIntegrable hB hz s t).add (hP.intervalIntegrable s t)
  have hZ : Continuous Z := intervalIntegral.continuous_primitive hInt a
  have hrep : Z =ᵐ[volume] fun t => i (z t) :=
    hprimitive.mono fun _ ht => ht.symm
  have hY : Continuous Y := j.continuous.comp hP
  have hRhs : Continuous (fun t => B_low t (Z t) + Y t) := (hB_low.clm_apply hZ).add hY
  have hEq : (fun t => j (B t (z t) + P t)) =ᵐ[volume] fun t => B_low t (Z t) + Y t := by
    filter_upwards [hrep] with t ht
    change j (B t (z t) + P t) = B_low t (Z t) + j (P t)
    rw [map_add, hB_compat, ht]
  have hD : ∀ t, HasDerivAt (fun s => j (Z s)) (B_low t (Z t) + Y t) t :=
    hasDerivAt_embed_primitive j (hInt a) hRhs hEq
  have hPzero : ∀ t ≤ a, P t = 0 := by
    intro t ht
    apply integral_eq_zero_of_ae_past _ ht
    exact hpast.mono fun s hs hsa => by rw [hs hsa, map_zero]
  refine ⟨Z, Y, hZ, hrep, hY, fun _ => rfl, contDiff_one_of_hasDerivAt_continuous hD hRhs, hD, ?_⟩
  intro t ht
  refine ⟨integral_eq_zero_of_ae_past ?_ ht, ?_⟩
  · filter_upwards [hpast] with s hs hsa
    rw [hs hsa, map_zero, hPzero s hsa.le, add_zero]
  · change j (P t) = 0
    rw [hPzero t ht, map_zero]

/-- A compatible lower realization of the inner operator gives a reduced first-order
system. The first derivative is taken in `G` and the second in `H`. Both representatives
vanish on the closed past half-line. -/
theorem exists_first_order_system_of_ae_volterra
    (i : E →L[ℝ] F) (j : F →L[ℝ] G) (k : G →L[ℝ] H)
    {C_low : ℝ → F →L[ℝ] H}
    (hz : LocallyIntegrable z) (hB : Continuous B) (hC : Continuous C)
    (hB_low : Continuous B_low) (hC_low : Continuous C_low)
    (hB_compat : ∀ t x, j (B t x) = B_low t (i x))
    (hC_compat : ∀ t x, k (j (C t x)) = C_low t (i x))
    (hpast : ∀ᵐ t ∂volume, t < a → z t = 0)
    (hprimitive : ∀ᵐ t ∂volume, i (z t) =
      ∫ s in a..t, B s (z s) + ∫ r in a..s, C r (z r)) :
    ∃ (Z : ℝ → F) (Y : ℝ → G),
      Continuous Z ∧ (Z =ᵐ[volume] fun t => i (z t)) ∧
      Continuous Y ∧ (∀ t, Y t = j (∫ r in a..t, C r (z r))) ∧
      ContDiff ℝ 1 (fun t => j (Z t)) ∧ ContDiff ℝ 1 (fun t => k (Y t)) ∧
      (∀ t, HasDerivAt (fun s => j (Z s)) (B_low t (Z t) + Y t) t) ∧
      (∀ t, HasDerivAt (fun s => k (Y s)) (C_low t (Z t)) t) ∧
      (∀ t ≤ a, Z t = 0 ∧ Y t = 0) := by
  obtain ⟨Z, Y, hZ, hrep, hY, hY_eq, hZ_diff, hZ_deriv, hzero⟩ :=
    exists_continuous_and_contDiff_one_of_ae_volterra i j hz hB hC hB_low hB_compat hpast hprimitive
  have hRhs : Continuous (fun t => C_low t (Z t)) := hC_low.clm_apply hZ
  have hEq : (fun t => (k.comp j) (C t (z t))) =ᵐ[volume] fun t => C_low t (Z t) := by
    filter_upwards [hrep] with t ht
    exact (hC_compat t (z t)).trans (congrArg (C_low t) ht.symm)
  have hY_deriv (t : ℝ) : HasDerivAt (fun s => k (Y s)) (C_low t (Z t)) t := by
    simp only [hY_eq]
    exact hasDerivAt_embed_primitive (k.comp j)
      (intervalIntegrable_clm_apply_of_locallyIntegrable hC hz a) hRhs hEq t
  exact ⟨Z, Y, hZ, hrep, hY, hY_eq, hZ_diff,
    contDiff_one_of_hasDerivAt_continuous hY_deriv hRhs, hZ_deriv, hY_deriv, hzero⟩

end NLW
