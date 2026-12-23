module

public import NLW.Scalar.TemporalWeakHalf
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import NLW.Scalar.TemporalAffine
import NLW.Scalar.TemporalPrimitive
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Hilbert-valued temporal interpolation on a cell -/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped ContDiff Topology ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private theorem intervalIntegrable_of_memLp_cell {a b : ℝ} (hab : a ≤ b) {f : ℝ → E}
    (hf : MemLp f 2 (volume.restrict (Ioc a b))) : IntervalIntegrable f volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 (hf.integrable (by norm_num))

/-- Subtracting two Bochner primitives leaves an affine function. The resulting slope estimate
controls the velocity in the integral increment formula. -/
theorem memLp_and_sub_mul_lpNorm_le_of_time_increment {a b : ℝ} (hab : a ≤ b)
    {g v h₁ h₂ : ℝ → E} {B : E}
    (hg : MemLp g 2 (volume.restrict (Ioc a b)))
    (hh₁ : MemLp h₁ 2 (volume.restrict (Ioc a b)))
    (hh₂ : MemLp h₂ 2 (volume.restrict (Ioc a b)))
    (hv : v =ᵐ[volume.restrict (Ioc a b)] fun t ↦ h₁ t + (∫ x in a..t, h₂ x) + B)
    (hinc : ∀ t ∈ Icc a b, g t - g a = ∫ x in a..t, v x) :
    let μ := volume.restrict (Ioc a b)
    MemLp v 2 μ ∧ (b - a) * lpNorm v 2 μ ≤
      6 * (lpNorm g 2 μ + (b - a) * lpNorm h₁ 2 μ + (b - a) ^ 2 * lpNorm h₂ 2 μ) := by
  let μ := volume.restrict (Ioc a b)
  let V : ℝ → E := fun t ↦ h₁ t + ∫ x in a..t, h₂ x
  let R : ℝ → E := fun t ↦ ∫ x in a..t, V x
  let K : ℝ → E := fun _ ↦ B
  have hK : MemLp K 2 μ := memLp_const B
  have htwo : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  obtain ⟨hq, hqnorm⟩ := memLp_intervalIntegral_and_lpNorm_le hab hh₂
  have hV : MemLp V 2 μ := hh₁.add hq
  obtain ⟨_, hRnorm⟩ := memLp_intervalIntegral_and_lpNorm_le hab hV
  have hv' : v =ᵐ[μ] V + K := hv
  have hdiff : g - R =ᵐ[μ] fun t ↦ g a + (t - a) • B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hsub : volume.restrict (Ioc a t) ≤ μ :=
      Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl
    have heq : (∫ x in a..t, v x) = ∫ x in a..t, (V + K) x := by
      rw [intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.1.le]
      exact integral_congr_ae (ae_mono hsub hv')
    have hi := hinc t (Ioc_subset_Icc_self ht)
    rw [heq] at hi
    change g t - g a = ∫ x in a..t, V x + K x at hi
    rw [intervalIntegral.integral_add
      (intervalIntegrable_of_memLp_cell ht.1.le (hV.mono_measure hsub))
      (intervalIntegrable_const (c := B)), intervalIntegral.integral_const] at hi
    change g t - R t = g a + (t - a) • B
    exact (sub_eq_iff_eq_add).2 (by
      rw [(sub_eq_iff_eq_add).1 hi]
      abel)
  have hVnorm : lpNorm V 2 μ ≤ lpNorm h₁ 2 μ + (b - a) * lpNorm h₂ 2 μ :=
    (lpNorm_add_le hh₁ htwo).trans (add_le_add le_rfl hqnorm)
  have hslope : (b - a) * lpNorm K 2 μ ≤ 4 * lpNorm (g - R) 2 μ := by
    rw [← toReal_eLpNorm (f := g - R), eLpNorm_congr_ae hdiff, toReal_eLpNorm]
    exact sub_mul_lpNorm_const_le_four_mul_lpNorm_affine hab (g a) B a
  have hvnorm : lpNorm v 2 μ ≤ lpNorm V 2 μ + lpNorm K 2 μ := by
    rw [← toReal_eLpNorm (f := v), eLpNorm_congr_ae hv', toReal_eLpNorm]
    exact lpNorm_add_le hV htwo
  refine ⟨(memLp_congr_ae hv').2 (hV.add hK), ?_⟩
  change (b - a) * lpNorm v 2 μ ≤ _
  have hlength := sub_nonneg.mpr hab
  have hRbound := (lpNorm_sub_le hg (g := R) htwo).trans (add_le_add le_rfl hRnorm)
  calc
    (b - a) * lpNorm v 2 μ ≤ (b - a) * (lpNorm V 2 μ + lpNorm K 2 μ) :=
      mul_le_mul_of_nonneg_left hvnorm hlength
    _ ≤ 4 * lpNorm g 2 μ + 5 * ((b - a) * lpNorm V 2 μ) := by
      rw [mul_add]
      linarith only [hslope, hRbound]
    _ ≤ 4 * lpNorm g 2 μ + 5 * ((b - a) * lpNorm h₁ 2 μ + (b - a) ^ 2 * lpNorm h₂ 2 μ) := by
      have hscaled := mul_le_mul_of_nonneg_left hVnorm hlength
      rw [mul_add, ← mul_assoc, ← pow_two] at hscaled
      linarith only [hscaled]
    _ ≤ _ := by
      linarith only [(lpNorm_nonneg (f := g) (p := 2) (μ := μ)),
        mul_nonneg hlength (lpNorm_nonneg (f := h₁) (p := 2) (μ := μ)),
        mul_nonneg (sq_nonneg (b - a)) (lpNorm_nonneg (f := h₂) (p := 2) (μ := μ))]

/-- A cell estimate for an absolutely continuous Hilbert-valued function whose almost-everywhere
derivative is h₁ plus the primitive of h₂ with initial value B. -/
theorem memLp_and_sub_mul_lpNorm_le_of_absolutelyContinuousOnInterval {a b : ℝ} (hab : a ≤ b)
    {g v h₁ h₂ : ℝ → E} {B : E}
    (hg : MemLp g 2 (volume.restrict (Ioc a b)))
    (hh₁ : MemLp h₁ 2 (volume.restrict (Ioc a b)))
    (hh₂ : MemLp h₂ 2 (volume.restrict (Ioc a b)))
    (hac : AbsolutelyContinuousOnInterval g a b)
    (hv : v =ᵐ[volume.restrict (Ioc a b)] fun t ↦ h₁ t + (∫ x in a..t, h₂ x) + B)
    (hd : ∀ᵐ t ∂volume.restrict (Ioc a b), HasDerivAt g (v t) t) :
    let μ := volume.restrict (Ioc a b)
    MemLp v 2 μ ∧ (b - a) * lpNorm v 2 μ ≤
      6 * (lpNorm g 2 μ + (b - a) * lpNorm h₁ 2 μ + (b - a) ^ 2 * lpNorm h₂ 2 μ) := by
  apply memLp_and_sub_mul_lpNorm_le_of_time_increment hab hg hh₁ hh₂ hv
  intro t ht
  have hsub : volume.restrict (Ioc a t) ≤ volume.restrict (Ioc a b) :=
    Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl
  have hvi := (memLp_congr_ae hv).2
    ((hh₁.add (memLp_intervalIntegral_and_lpNorm_le hab hh₂).1).add (memLp_const B))
  have hint := intervalIntegrable_of_memLp_cell ht.1 (hvi.mono_measure hsub)
  let z := g t - g a - ∫ x in a..t, v x
  let L := innerSL ℝ z
  have hac' : AbsolutelyContinuousOnInterval (L ∘ g) a t :=
    L.lipschitzWith.comp_absolutelyContinuousOnInterval
      (hac.mono (uIcc_subset_uIcc_left (uIcc_of_le hab ▸ ht)))
  have hae : deriv (L ∘ g) =ᵐ[volume.restrict (uIoc a t)] fun x ↦ L (v x) := by
    rw [uIoc_of_le ht.1]
    filter_upwards [ae_mono hsub hd] with x hx
    exact (HasFDerivAt.comp_hasDerivAt x L.hasFDerivAt hx).deriv
  have heq := hac'.integral_deriv_eq_sub
  rw [intervalIntegral.integral_congr_ae_restrict hae, L.intervalIntegral_comp_comm hint] at heq
  have hz : L z = 0 := by
    change L (g t - g a - (∫ x in a..t, v x)) = 0
    rw [L.map_sub, L.map_sub, heq]
    exact sub_self _
  exact sub_eq_zero.mp ((@inner_self_eq_zero ℝ E _ _ _ z).mp hz)

/-- A half-line weak second equation supplies one absolutely continuous representative and its
almost-everywhere derivative. The derivative obeys the factor-six estimate on every closed cell
of the tail, with the norms taken using the restriction of volume to the half-open cell. -/
theorem exists_time_primitive_with_cell_estimate_of_weak_second_Ici {g h₁ h₂ : ℝ → E} {a : ℝ}
    (hg : ∀ b, a < b → MemLp g 2 (volume.restrict (Ioo a b)))
    (hh₁ : ∀ b, a < b → MemLp h₁ 2 (volume.restrict (Ioo a b)))
    (hh₂ : ∀ b, a < b → MemLp h₂ 2 (volume.restrict (Ioo a b)))
    (hsecond : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
      (∫ x, deriv (deriv φ) x • g x) + (∫ x, deriv φ x • h₁ x) = ∫ x, φ x • h₂ x) :
    ∃ C : E, ∃ G : ℝ → E,
      let v : ℝ → E := fun t ↦ h₁ t + (∫ x in a..t, h₂ x) + C
      G =ᵐ[volume.restrict (Ioi a)] g ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
        (∫ x, deriv φ x • g x) = -(∫ x, φ x • v x)) ∧
      (∀ l r, a ≤ l → a ≤ r → AbsolutelyContinuousOnInterval G l r) ∧
      (∀ᵐ t ∂volume.restrict (Ioi a), HasDerivAt G (v t) t) ∧
      ∀ l r, a ≤ l → l ≤ r →
        let μ := volume.restrict (Ioc l r)
        MemLp v 2 μ ∧ (r - l) * lpNorm v 2 μ ≤
          6 * (lpNorm g 2 μ + (r - l) * lpNorm h₁ 2 μ + (r - l) ^ 2 * lpNorm h₂ 2 μ) := by
  obtain ⟨C, G, _, hweak, hrep, hinc, hac, hd⟩ :=
    exists_time_primitive_of_weak_second_Ici hg hh₁ hh₂ hsecond
  refine ⟨C, G, hrep, hweak, hac, hd, ?_⟩
  intro l r hal hlr
  let μ := volume.restrict (Ioc l r)
  let v : ℝ → E := fun t ↦ h₁ t + (∫ x in a..t, h₂ x) + C
  have hlarge : a < r + 1 := (hal.trans hlr).trans_lt (lt_add_one r)
  have hlocal {f : ℝ → E} (hf : MemLp f 2 (volume.restrict (Ioo a (r + 1)))) {s t : ℝ}
      (has : a ≤ s) (htr : t ≤ r) : MemLp f 2 (volume.restrict (Ioc s t)) :=
    hf.mono_measure (Measure.restrict_mono
      (show Ioc s t ⊆ Ioo a (r + 1) from
        fun _ hx ↦ ⟨has.trans_lt hx.1, hx.2.trans_lt (htr.trans_lt (lt_add_one r))⟩) le_rfl)
  have hrestrict : μ ≤ volume.restrict (Ioi a) :=
    Measure.restrict_mono (show Ioc l r ⊆ Ioi a from fun _ hx ↦ hal.trans_lt hx.1) le_rfl
  have hrep' := ae_mono hrestrict hrep
  have hg' := (memLp_congr_ae hrep').2 (hlocal (hg _ hlarge) hal le_rfl)
  have hv : v =ᵐ[μ] fun t ↦ h₁ t + (∫ x in l..t, h₂ x) + ((∫ x in a..l, h₂ x) + C) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume)] with t ht
    have hi₁ := intervalIntegrable_of_memLp_cell hal (hlocal (hh₂ _ hlarge) le_rfl hlr)
    have hi₂ := intervalIntegrable_of_memLp_cell ht.1.le (hlocal (hh₂ _ hlarge) hal ht.2)
    change h₁ t + (∫ x in a..t, h₂ x) + C = _
    rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
    abel
  have hG := memLp_and_sub_mul_lpNorm_le_of_time_increment hlr hg'
    (hlocal (hh₁ _ hlarge) hal le_rfl) (hlocal (hh₂ _ hlarge) hal le_rfl) hv
    (fun t ht ↦ hinc l t hal (hal.trans ht.1))
  change MemLp v 2 μ ∧ _
  rw [← toReal_eLpNorm (f := g), ← eLpNorm_congr_ae hrep', toReal_eLpNorm]
  exact hG

end NLW
