module

public import NLW.Scalar.JoinCycleData
public import NLW.Scalar.TemporalEquationProducts
public import NLW.Scalar.TemporalPhysicalProducts

import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Physical coefficient moments for the temporal equation

Spatial frequency is measured in cycles. A differential term absorbs the factor
`(2 * π)^m` into both parts of its coefficient and leaves a normalized symbol.
The compact remainders supply moments and stage delays at separation `c / H`.
-/

public section

namespace NLW

open Filter FourierTransform MeasureTheory Set
open scoped ContDiff SchwartzMap

/-- A smooth spatial coefficient constant outside a fixed compact set, with
uniform low spatial jets and scale-dependent jets of all orders. -/
structure TemporalPhysicalCoefficient (H : ℝ → ℝ) (T : Set ℝ) where
  value : ℝ → Space → ℂ
  exterior : ℝ → ℂ
  measurable_value : Measurable (Function.uncurry value)
  measurable_exterior : Measurable exterior
  supportSet : Set Space
  compact_supportSet : IsCompact supportSet
  smooth : ∀ a ∈ T, ContDiff ℝ ∞ (value a)
  eq_exterior : ∀ a ∈ T, ∀ x ∉ supportSet, value a x = exterior a
  lowBound : ℝ
  lowBound_nonneg : 0 ≤ lowBound
  lowJets : ∀ a ∈ T, ∀ n ≤ 20, ∀ x, ‖iteratedFDeriv ℝ n (value a) x‖ ≤ lowBound
  jetBound : ℕ → ℝ
  jetBound_nonneg : ∀ n, 0 ≤ jetBound n
  jets : ∀ a ∈ T, ∀ n : ℕ, ∀ x,
    ‖iteratedFDeriv ℝ n (value a) x‖ ≤ jetBound n * H a ^ (-((n : ℝ) / 2))

variable {H : ℝ → ℝ} {T : Set ℝ}

local notation "lam" => japaneseBracket

/-- Complexification of a real physical coefficient preserves its jet bounds
and its exterior values. -/
@[expose] def TemporalPhysicalCoefficient.ofReal
    (U : ℝ → Space → ℝ) (b : ℝ → ℝ)
    (hU : Measurable (Function.uncurry U)) (hb : Measurable b)
    {K : Set Space} (hK : IsCompact K)
    (hs : ∀ a ∈ T, ContDiff ℝ ∞ (U a)) (hout : ∀ a ∈ T, ∀ x ∉ K, U a x = b a)
    {B : ℝ} (hB : 0 ≤ B)
    (hlow : ∀ a ∈ T, ∀ n ≤ 20, ∀ x, ‖iteratedFDeriv ℝ n (U a) x‖ ≤ B)
    (J : ℕ → ℝ) (hJ : ∀ n, 0 ≤ J n)
    (hjets : ∀ a ∈ T, ∀ n : ℕ, ∀ x,
      ‖iteratedFDeriv ℝ n (U a) x‖ ≤ J n * H a ^ (-((n : ℝ) / 2))) :
    TemporalPhysicalCoefficient H T where
  value a x := (U a x : ℂ)
  exterior a := (b a : ℂ)
  measurable_value := Complex.continuous_ofReal.measurable.comp hU
  measurable_exterior := Complex.continuous_ofReal.measurable.comp hb
  supportSet := K
  compact_supportSet := hK
  smooth a ha := Complex.ofRealCLM.contDiff.comp (hs a ha)
  eq_exterior a ha x hx := congrArg Complex.ofReal (hout a ha x hx)
  lowBound := B
  lowBound_nonneg := hB
  lowJets a ha n hn x :=
    (norm_iteratedFDeriv_complex_ofReal (hs a ha) (by simp) x).trans_le (hlow a ha n hn x)
  jetBound := J
  jetBound_nonneg := hJ
  jets a ha n x :=
    (norm_iteratedFDeriv_complex_ofReal (hs a ha) (by simp) x).trans_le (hjets a ha n x)

/-- A fixed smooth compactly supported real cutoff gives physical coefficient
data with zero exterior value. -/
@[expose] noncomputable def TemporalPhysicalCoefficient.ofCutoff
    (χ : Space → ℝ) (hχ : ContDiff ℝ ∞ χ) (hcomp : HasCompactSupport χ)
    (hH : ∀ a ∈ T, H a ∈ Ioc (0 : ℝ) 1) :
    TemporalPhysicalCoefficient H T := by
  let g : Space → ℂ := fun x ↦ (χ x : ℂ)
  have hg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp hχ
  have hs : tsupport g ⊆ tsupport χ := by
    apply closure_mono
    intro x hx
    exact fun h ↦ hx (by simp only [g, h, Complex.ofReal_zero])
  have hc : HasCompactSupport g := hcomp.of_isClosed_subset isClosed_closure hs
  let G := hc.toSchwartzMap hg
  let J (n : ℕ) := SchwartzMap.seminorm ℝ 0 n G
  have hj (n : ℕ) (x : Space) : ‖iteratedFDeriv ℝ n g x‖ ≤ J n :=
    SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ G n x
  have hJ (n : ℕ) : 0 ≤ J n := (norm_nonneg _).trans (hj n 0)
  refine ⟨fun _ ↦ g, fun _ ↦ 0, hg.continuous.measurable.comp measurable_snd,
    measurable_const, tsupport χ, hcomp, fun _ _ ↦ hg, ?_, ∑ n ∈ Finset.range 21, J n,
    Finset.sum_nonneg (fun n _ ↦ hJ n), ?_, J, hJ, ?_⟩
  · intro a ha x hx
    by_contra hx'
    exact hx (hs (subset_closure hx'))
  · intro a ha n hn x
    exact (hj n x).trans (Finset.single_le_sum (fun j _ ↦ hJ j)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
  · intro a ha n x
    exact (hj n x).trans (le_mul_of_one_le_right (hJ n)
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hH a ha).1 (hH a ha).2
        (neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg n) (by norm_num)))))

/-- The constant and remainder density use the same cycles normalization. -/
@[expose] noncomputable def TemporalPhysicalCoefficient.toFourier
    (u : TemporalPhysicalCoefficient H T) (m : ℕ) : TemporalFourierCoefficient where
  constant a := (2 * Real.pi : ℝ) ^ m • u.exterior a
  kernel z := joinCycleDensity m u.value u.exterior z.1 z.2
  measurable_constant := u.measurable_exterior.const_smul ((2 * Real.pi : ℝ) ^ m)
  measurable_kernel := measurable_joinCycleDensity m u.measurable_value u.measurable_exterior

/-- The Fourier coefficient of the physical cutoff has no diagonal part and
its kernel is the cycles transform of the cutoff itself. -/
theorem TemporalPhysicalCoefficient.ofCutoff_toFourier
    (χ : Space → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hH : ∀ a ∈ T, H a ∈ Ioc (0 : ℝ) 1) (a : ℝ) (z : Space) :
    let c := (TemporalPhysicalCoefficient.ofCutoff χ hχ hχc hH).toFourier 0
    c.constant a = 0 ∧ c.kernel (a, z) = 𝓕 (fun x ↦ (χ x : ℂ)) z := by
  simp only [TemporalPhysicalCoefficient.ofCutoff, TemporalPhysicalCoefficient.toFourier,
    joinCycleDensity, pow_zero, one_smul, sub_zero, and_self]

/-- The cycles Fourier density and diagonal constant reconstruct the physical
coefficient at order zero. -/
theorem TemporalPhysicalCoefficient.fourierInv_add_constant
    (u : TemporalPhysicalCoefficient H T) {a : ℝ} (ha : a ∈ T) (x : Space) :
    𝓕⁻ (fun z ↦ (u.toFourier 0).kernel (a, z)) x + (u.toFourier 0).constant a = u.value a x := by
  simpa only [TemporalPhysicalCoefficient.toFourier, pow_zero, one_smul] using
    joinCycleDensity_zero_fourierInv_add_const u.compact_supportSet
      (u.smooth a ha) (u.eq_exterior a ha) x

/-- A physical coefficient on an ordered coordinate derivative, with its
symbol normalized to the unit Bessel-weight bound. -/
@[expose] noncomputable def TemporalPhysicalCoefficient.toTerm
    (u : TemporalPhysicalCoefficient H T) (is : List (Fin 3)) : TemporalFourierTerm where
  toTemporalFourierCoefficient := u.toFourier is.length
  order := is.length
  symbol z := temporalSpatialDerivativeSymbol is z.2 / (((2 * Real.pi) ^ is.length : ℝ) : ℂ)
  measurable_symbol :=
    ((hasTemperateGrowth_temporalSpatialDerivativeSymbol is).1.continuous.measurable.comp
      measurable_snd).div_const _
  norm_symbol_le z := norm_temporalSpatialDerivativeSymbol_div_le is z.2

/-- The normalization cancels in both parts of the Fourier product. -/
theorem TemporalPhysicalCoefficient.toTerm_mul_symbol
    (u : TemporalPhysicalCoefficient H T) (is : List (Fin 3)) (a : ℝ) (x z : Space) :
    (u.toTerm is).constant a * (u.toTerm is).symbol (a, x) =
      u.exterior a * temporalSpatialDerivativeSymbol is x ∧
    (u.toTerm is).kernel (a, z) * (u.toTerm is).symbol (a, x) =
      joinCycleDensity 0 u.value u.exterior a z * temporalSpatialDerivativeSymbol is x := by
  have hp : (0 : ℝ) < (2 * Real.pi) ^ is.length :=
    pow_pos (mul_pos zero_lt_two Real.pi_pos) _
  have hne : (((2 * Real.pi) ^ is.length : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hp.ne'
  constructor <;>
    simp only [TemporalPhysicalCoefficient.toTerm, TemporalPhysicalCoefficient.toFourier,
      joinCycleDensity, pow_zero, one_smul, Complex.real_smul] <;>
    field_simp

/-- A higher full moment bounds the tail at separation `c / H`. -/
theorem temporal_cycle_tail_le {h c : ℝ} (hh : 0 < h) (hc : 0 < c)
    {p : Space → ℂ} {k n : ℕ}
    (hk : Integrable (fun z ↦ lam z ^ k * ‖p z‖))
    (hkn : Integrable (fun z ↦ lam z ^ (k + n) * ‖p z‖)) :
    (∫ z in {z : Space | c / h ≤ ‖z‖}, lam z ^ k * ‖p z‖) ≤
      (c⁻¹ * h) ^ n * ∫ z, lam z ^ (k + n) * ‖p z‖ := by
  let r := h ^ (1 / 4 : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos hh _
  have hr4 : r ^ (4 : ℕ) = h := by
    rw [← Real.rpow_natCast]
    change (h ^ (1 / 4 : ℝ)) ^ ((4 : ℕ) : ℝ) = h
    rw [← Real.rpow_mul hh.le]
    norm_num
  simpa only [hr4, div_eq_mul_inv] using join_cycle_tail_le hr hc hk hkn

/-- At each active count the lower separated tail absorbs the schedule weight
and still gains the prescribed power of the scale. -/
theorem TemporalPhysicalCoefficient.exists_tail_budget
    (u : TemporalPhysicalCoefficient H T) (hH : ∀ a ∈ T, H a ∈ Ioc (0 : ℝ) 1)
    (d k R : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ ε : ℕ → ℝ, (∀ i, ε i ∈ Ioc (0 : ℝ) 1) ∧
      ∀ a ∈ T, ∀ i, H a ≤ ε i →
        H a ^ (-((i : ℝ) / 32)) *
          (∫ z in {z : Space | c / H a ≤ ‖z‖},
            lam z ^ k * ‖joinCycleDensity d u.value u.exterior a z‖) ≤ H a ^ R := by
  obtain ⟨C, hC, hm⟩ := exists_joinCycleDensity_growing_moments
    u.compact_supportSet d u.smooth u.eq_exterior hH u.jetBound_nonneg u.jets
  let n (i : ℕ) := k + 2 * R + i + 6
  let D (i : ℕ) := c⁻¹ ^ n i * C (k + n i)
  let ε (i : ℕ) := (max 1 (D i))⁻¹
  have hmax (i : ℕ) : 0 < max 1 (D i) := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨ε, fun i ↦ ⟨inv_pos.mpr (hmax i), (inv_le_one₀ (hmax i)).2 (le_max_left _ _)⟩, ?_⟩
  intro a ha i hsmall
  have hp := (hH a ha).1
  let E : ℝ := -((i : ℝ) / 32) + (n i : ℝ) - ((k + n i + 4 : ℕ) : ℝ) / 2
  have hE : (R : ℝ) + 1 ≤ E := by
    dsimp [E, n]
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) i]
  have hD : 0 ≤ D i := mul_nonneg (pow_nonneg (inv_nonneg.mpr hc.le) _) (hC _)
  have hpay : D i * H a ≤ 1 := by
    calc
      _ ≤ max 1 (D i) * H a := mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le
      _ ≤ max 1 (D i) * ε i := mul_le_mul_of_nonneg_left hsmall (hmax i).le
      _ = 1 := mul_inv_cancel₀ (hmax i).ne'
  have ht := temporal_cycle_tail_le (n := n i) hp hc (hm k a ha).1 (hm (k + n i) a ha).1
  calc
    _ ≤ H a ^ (-((i : ℝ) / 32)) *
        ((c⁻¹ * H a) ^ n i *
          (C (k + n i) * H a ^ (-(((k + n i + 4 : ℕ) : ℝ) / 2)))) :=
      mul_le_mul_of_nonneg_left
        (ht.trans (mul_le_mul_of_nonneg_left (hm _ a ha).2 (by positivity)))
        (Real.rpow_nonneg hp.le _)
    _ = D i * H a ^ E := by
      dsimp only [D, E]
      rw [mul_pow, ← Real.rpow_natCast (H a) (n i)]
      rw [sub_eq_add_neg, Real.rpow_add hp, Real.rpow_add hp]
      ring
    _ ≤ D i * H a ^ ((R : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hp (hH a ha).2 hE) hD
    _ = (D i * H a) * H a ^ R := by
      rw [Real.rpow_add hp, Real.rpow_natCast, Real.rpow_one]
      ring
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hpay (pow_nonneg hp.le R)

/-- The physical jets give the diagonal bound, the full moment of order
`8 + m`, and the weighted separated tail of the very same moment order. -/
theorem TemporalPhysicalCoefficient.exists_moment_budget
    (u : TemporalPhysicalCoefficient H T) (hH : ∀ a ∈ T, H a ∈ Ioc (0 : ℝ) 1)
    {m : ℕ} (hm : m ≤ 2) (gain : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ (B M : ℝ) (ε : ℕ → ℝ), 0 ≤ B ∧ 0 ≤ M ∧ (∀ i, ε i ∈ Ioc (0 : ℝ) 1) ∧
      ∀ a ∈ T, ∀ i, H a ≤ ε i →
        ‖(u.toFourier m).constant a‖ ≤ B ∧
        let Q := fun z : Space ↦ lam z ^ (8 + m) * ‖(u.toFourier m).kernel (a, z)‖
        Integrable Q ∧ (∫ z, Q z) ≤ M ∧
          H a ^ (-((i : ℝ) / 32)) * (∫ z in {z : Space | c / H a ≤ ‖z‖}, Q z) ≤ H a ^ gain := by
  obtain ⟨C, hC, hmoment⟩ := exists_joinCycleDensity_uniform_moments u.compact_supportSet m
  obtain ⟨ε, hε, htail⟩ := u.exists_tail_budget hH m (8 + m) gain hc
  have hs : ∃ x, x ∉ u.supportSet := by
    by_contra! hall
    exact u.compact_supportSet.ne_univ (eq_univ_of_forall hall)
  obtain ⟨x, hx⟩ := hs
  refine ⟨(2 * Real.pi) ^ m * u.lowBound, C * u.lowBound, ε,
    mul_nonneg (by positivity) u.lowBound_nonneg, mul_nonneg hC u.lowBound_nonneg, hε, ?_⟩
  intro a ha i hi
  have h₀ : ‖u.exterior a‖ ≤ u.lowBound := by
    simpa only [norm_iteratedFDeriv_zero, u.eq_exterior a ha x hx] using
      u.lowJets a ha 0 (by decide) x
  refine ⟨?_, ?_⟩
  · change ‖((2 * Real.pi) ^ m : ℝ) • u.exterior a‖ ≤ _
    have hS : 0 ≤ (2 * Real.pi) ^ m := by positivity
    rw [norm_smul ((2 * Real.pi) ^ m : ℝ) (u.exterior a), Real.norm_of_nonneg hS]
    exact mul_le_mul_of_nonneg_left h₀ hS
  · obtain ⟨⟨hI, hM⟩, _⟩ := hmoment u.lowBound_nonneg
      ((u.smooth a ha).of_le (by simp)) (u.eq_exterior a ha) (u.lowJets a ha) (8 + m) (by omega)
    exact ⟨hI, hM, htail a ha i hi⟩

/-- A finite list of physical coefficients and threshold gaps shares one
moment bound and one sequence of stage scale budgets. The prescribed caps
may include the bounds needed by other parts of the schedule. -/
theorem exists_temporalPhysical_momentBounds_family
    {ι : Type*} [Fintype ι] (u : ι → TemporalPhysicalCoefficient H T)
    (m : ι → ℕ) (c : ι → ℝ) (hm : ∀ j, m j ≤ 2) (hc : ∀ j, 0 < c j)
    (hH : ∀ a ∈ T, H a ∈ Ioc (0 : ℝ) 1)
    (gain : ℕ) (cap : ℕ → ℝ) (hcap : ∀ i, cap i ∈ Ioc (0 : ℝ) 1) :
    ∃ (B M : ℝ) (ε : ℕ → ℝ),
      0 ≤ B ∧ 0 ≤ M ∧ (∀ i, ε i ∈ Ioc (0 : ℝ) 1) ∧ (∀ i, ε i ≤ cap i) ∧
      ∀ (ν : Measure ℝ) (levels : ℝ → Finset ℕ) {R : ℝ},
        (∀ᵐ a ∂ν, a ∈ T ∧ H a ≤ ε (levels a).card ∧ H a ^ gain ≤ R) →
        ∀ j, ((u j).toFourier (m j)).MomentBounds ν H levels (m j) (c j) B M R := by
  classical
  choose B M budget hB hM hb ht using
    fun j ↦ (u j).exists_moment_budget hH (hm j) gain (hc j)
  let ε (i : ℕ) := min (cap i) (∏ j, budget j i)
  refine ⟨∑ j, B j, ∑ j, M j, ε, Finset.sum_nonneg (fun j _ ↦ hB j),
    Finset.sum_nonneg (fun j _ ↦ hM j), ?_, fun i ↦ min_le_left _ _, ?_⟩
  · intro i
    exact ⟨lt_min (hcap i).1 (Finset.prod_pos fun j _ ↦ (hb j i).1),
      (min_le_left _ _).trans (hcap i).2⟩
  · intro ν levels R hae j
    have hε (i : ℕ) : ε i ≤ budget j i := by
      apply (min_le_right _ _).trans
      simpa only [Finset.prod_singleton] using
        Finset.prod_le_prod_of_subset_of_le_one₀ (f := fun l ↦ budget l i)
          (Finset.subset_univ {j}) (fun l _ ↦ (hb l i).1.le) (fun l _ _ ↦ (hb l i).2)
    filter_upwards [hae] with a ha
    obtain ⟨hb₀, hi, hm₀, htail⟩ := ht j a ha.1 _ (ha.2.1.trans (hε _))
    exact ⟨hb₀.trans (Finset.single_le_sum (fun l _ ↦ hB l) (Finset.mem_univ j)), hi,
      hm₀.trans (Finset.single_le_sum (fun l _ ↦ hM l) (Finset.mem_univ j)),
      by simpa only [neg_div] using htail.trans ha.2.2⟩

/-- The physical coefficients of `T₁`, `∂ₐT₁`, and `T₂` use the gap from
`C_b` to `sMid`. The spatial cutoff uses the gap from `sMid` to `sOut`.
The resulting four moment hypotheses match the temporal equation product
estimate with one sequence of stage budgets and common constants. -/
theorem exists_temporalPhysicalEquation_momentBounds {ι₁ ιd ι₂ : Type*}
    (J₁ : Finset ι₁) (Jd : Finset ιd) (J₂ : Finset ι₂)
    (u₁ : ι₁ → TemporalPhysicalCoefficient H T) (ud : ιd → TemporalPhysicalCoefficient H T)
    (u₂ : ι₂ → TemporalPhysicalCoefficient H T)
    (is₁ : ι₁ → List (Fin 3)) (isd : ιd → List (Fin 3)) (is₂ : ι₂ → List (Fin 3))
    (hm₁ : ∀ j ∈ J₁, (is₁ j).length ≤ 1) (hmd : ∀ j ∈ Jd, (isd j).length ≤ 1)
    (hm₂ : ∀ j ∈ J₂, (is₂ j).length ≤ 2)
    (χ : Space → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hH : ∀ a ∈ T, H a ∈ Ioc (0 : ℝ) 1)
    {C_b sMid sOut κ : ℝ} (hmid : C_b < sMid) (hout : sMid < sOut) (hκ : 0 < κ)
    (gain : ℕ) (cap : ℕ → ℝ) (hcap : ∀ i, cap i ∈ Ioc (0 : ℝ) 1) :
    ∃ (B M : ℝ) (ε : ℕ → ℝ),
      0 ≤ B ∧ 0 ≤ M ∧ (∀ i, ε i ∈ Ioc (0 : ℝ) 1) ∧ (∀ i, ε i ≤ cap i) ∧
      ∀ (ν : Measure ℝ) (levels : ℝ → Finset ℕ) {R : ℝ},
        (∀ᵐ a ∂ν, a ∈ T ∧ H a ≤ ε (levels a).card ∧ H a ^ gain ≤ R) →
        (∀ j ∈ J₁, ((u₁ j).toTerm (is₁ j)).toTemporalFourierCoefficient.MomentBounds
          ν H levels ((u₁ j).toTerm (is₁ j)).order ((sMid - C_b) * κ) B M R) ∧
        (∀ j ∈ Jd, ((ud j).toTerm (isd j)).toTemporalFourierCoefficient.MomentBounds
          ν H levels ((ud j).toTerm (isd j)).order ((sMid - C_b) * κ) B M R) ∧
        (∀ j ∈ J₂, ((u₂ j).toTerm (is₂ j)).toTemporalFourierCoefficient.MomentBounds
          ν H levels ((u₂ j).toTerm (is₂ j)).order ((sMid - C_b) * κ) B M R) ∧
        ((TemporalPhysicalCoefficient.ofCutoff χ hχ hχc hH).toFourier 0).MomentBounds
          ν H levels 0 ((sOut - sMid) * κ) B M R := by
  classical
  let ι := J₁ ⊕ (Jd ⊕ J₂)
  let u : Option ι → TemporalPhysicalCoefficient H T
    | none => TemporalPhysicalCoefficient.ofCutoff χ hχ hχc hH
    | some (.inl j) => u₁ j
    | some (.inr (.inl j)) => ud j
    | some (.inr (.inr j)) => u₂ j
  let m : Option ι → ℕ
    | none => 0
    | some (.inl j) => (is₁ j).length
    | some (.inr (.inl j)) => (isd j).length
    | some (.inr (.inr j)) => (is₂ j).length
  let c : Option ι → ℝ
    | none => (sOut - sMid) * κ
    | some _ => (sMid - C_b) * κ
  have hm (j : Option ι) : m j ≤ 2 := by
    rcases j with _ | (j | (j | j))
    · exact Nat.zero_le _
    · exact (hm₁ j j.property).trans (by decide)
    · exact (hmd j j.property).trans (by decide)
    · exact hm₂ j j.property
  have hc (j : Option ι) : 0 < c j := by
    cases j with
    | none => exact mul_pos (sub_pos.mpr hout) hκ
    | some _ => exact mul_pos (sub_pos.mpr hmid) hκ
  obtain ⟨B, M, ε, hB, hM, hε, hεcap, hmoment⟩ :=
    exists_temporalPhysical_momentBounds_family u m c hm hc hH gain cap hcap
  refine ⟨B, M, ε, hB, hM, hε, hεcap, ?_⟩
  intro ν levels R hae
  have hb := hmoment ν levels hae
  exact ⟨fun j hj ↦ hb (some (.inl ⟨j, hj⟩)),
    fun j hj ↦ hb (some (.inr (.inl ⟨j, hj⟩))),
    fun j hj ↦ hb (some (.inr (.inr ⟨j, hj⟩))), hb none⟩

end NLW
