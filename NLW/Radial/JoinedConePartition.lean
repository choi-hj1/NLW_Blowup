module

public import NLW.Angular.Directions
public import NLW.Angular.ConeDerivatives
public import NLW.Angular.CommutatorEstimate
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Cone partitions and chart packets

The separated wave cones of Section 5.3 leave a gap on every positive-radius frequency sphere. A
covering family of smooth cutoffs can be normalized in squares. Its real Fourier multipliers give a
square resolution on the chart, and the symmetric packet sum for coefficient multiplication has a
defect gaining one derivative.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal FourierTransform InnerProductSpace

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²
local notation "𝓕₂" => Lp.fourierTransformₗᵢ Space ℂ

/-- Section 5.3. The separated double cones about the wave-shift axes leave a gap on every
positive-radius frequency sphere. -/
theorem not_subset_iUnion_joinedSeparatedCones {N : ℕ} (hN : 0 < N)
    (b : AngularIndex N → EuclideanSpace ℝ (Fin 2)) {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r)
    (hsep : Pairwise fun i j ↦
      Disjoint (axisCone (coneUnitAxis (b i)) a) (axisCone (coneUnitAxis (b j)) a)) :
    ¬ Metric.sphere (0 : Space) r ⊆ ⋃ k, axisCone (coneUnitAxis (b k)) a := by
  let i : AngularIndex N := Sum.inl ⟨0, hN⟩
  let j : AngularIndex N := Sum.inr (Sum.inl ⟨0, hN⟩)
  have hij : i ≠ j := by simp [i, j]
  let u : AngularIndex N → Space := fun k ↦ coneUnitAxis (b k)
  let C : AngularIndex N → Set Space := fun k ↦ axisCone (u k) a
  let H : Set Space := {x | 0 < x 0}
  let U : Set Space := ⋃ k : {k : AngularIndex N // k ≠ i}, C k.1
  have hH : Convex ℝ H := by
    intro x hx y hy s t hs ht hst
    change 0 < x 0 at hx
    change 0 < y 0 at hy
    change 0 < s * x 0 + t * y 0
    rcases hs.eq_or_lt with hs₀ | hs₀
    · have ht₁ : t = 1 := by simpa only [← hs₀, zero_add] using hst
      simpa only [← hs₀, ht₁, zero_mul, one_mul, zero_add] using hy
    · exact add_pos_of_pos_of_nonneg (mul_pos hs₀ hx) (mul_nonneg ht hy.le)
  have haxis (k : AngularIndex N) : u k ∈ H ∧ u k ∈ C k := by
    constructor
    · have hz : coneAxisVector (b k) ≠ 0 := by
        intro he
        exact (one_ne_zero : (1 : ℝ) ≠ 0) (congrArg (fun x : Space ↦ x 0) he)
      change 0 < ‖coneAxisVector (b k)‖⁻¹ * 1
      rw [mul_one]
      exact inv_pos.mpr (norm_pos_iff.mpr hz)
    · simpa only [C, u, one_smul] using
        (smul_mem_axisCone (norm_coneUnitAxis (b k)) ha (t := (1 : ℝ)) one_ne_zero)
  have hU : IsOpen U := isOpen_iUnion fun k ↦ isOpen_axisCone (u k.1) a
  have hdisj : Disjoint (C i) U := by
    apply Set.disjoint_left.mpr
    intro x hxi hxU
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hxU
    exact (Set.disjoint_left.mp (hsep (Ne.symm k.2))) hxi hxk
  intro hcover
  have hcoverH : H ⊆ C i ∪ U := by
    intro x hx
    have hx₀ : x ≠ 0 := by
      intro he
      have hp : 0 < x 0 := hx
      rw [he] at hp
      exact (lt_irrefl (0 : ℝ)) hp
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx₀
    let t : ℝ := r / ‖x‖
    have ht : 0 < t := div_pos hr hn
    have htx : t • x ∈ Metric.sphere (0 : Space) r := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul_of_nonneg ht.le]
      exact div_mul_cancel₀ r hn.ne'
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hcover htx)
    have hxk : x ∈ C k := (smul_mem_axisCone_iff ht).mp hk
    by_cases hki : k = i
    · subst k
      exact Or.inl hxk
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨k, hki⟩, hxk⟩)
  have hi : (H ∩ C i).Nonempty := ⟨u i, (haxis i).1, (haxis i).2⟩
  have hj : (H ∩ U).Nonempty :=
    ⟨u j, (haxis j).1, Set.mem_iUnion.mpr ⟨⟨j, hij.symm⟩, (haxis j).2⟩⟩
  obtain ⟨x, hx⟩ := hH.isPreconnected (C i) U (isOpen_axisCone (u i) a) hU hcoverH hi hj
  exact (Set.disjoint_left.mp hdisj) hx.2.1 hx.2.2

/-- Section 5.3. Even exterior subordination to the separated cones is incompatible with a smooth
square partition almost everywhere. -/
theorem not_exists_joinedSeparatedCone_squarePartition {N : ℕ} (hN : 0 < N)
    (b : AngularIndex N → EuclideanSpace ℝ (Fin 2)) {a R : ℝ} (ha : 0 < a)
    (hsep : Pairwise fun i j ↦
      Disjoint (axisCone (coneUnitAxis (b i)) a) (axisCone (coneUnitAxis (b j)) a)) :
    ¬ ∃ φ : AngularIndex N → Space → ℝ,
      (∀ k, Continuous (φ k)) ∧
      (∀ k ξ, R ≤ ‖ξ‖ → φ k ξ ≠ 0 → ξ ∈ axisCone (coneUnitAxis (b k)) a) ∧
      (∀ᵐ ξ ∂(volume : Measure Space), ∑ k, φ k ξ ^ 2 = 1) := by
  rintro ⟨φ, hφ, hsub, hsq⟩
  have hc : Continuous (fun ξ : Space ↦ ∑ k, φ k ξ ^ 2) :=
    continuous_finsetSum Finset.univ fun k _ ↦ (hφ k).pow 2
  have he : (fun ξ : Space ↦ ∑ k, φ k ξ ^ 2) = fun _ ↦ (1 : ℝ) :=
    Measure.eq_of_ae_eq hsq hc continuous_const
  apply not_subset_iUnion_joinedSeparatedCones hN b ha
    (r := max 1 R) (zero_lt_one.trans_le (le_max_left _ _)) hsep
  intro ξ hξ
  have hn : ‖ξ‖ = max 1 R := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hξ
  have hR : R ≤ ‖ξ‖ := hn.symm ▸ le_max_right 1 R
  by_contra hξ'
  have hz (k : AngularIndex N) : φ k ξ = 0 := by
    by_contra hk
    exact hξ' (Set.mem_iUnion.mpr ⟨k, hsub k ξ hR hk⟩)
  have hzero : (∑ k, φ k ξ ^ 2) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [hz k, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  exact zero_ne_one (hzero.symm.trans (congrFun he ξ))

/-- Section 5.3. Normalizing a finite smooth family with no common zero gives a square partition
while preserving its zero sets. -/
theorem exists_joinedCone_squareNormalization {ι : Type*} [Fintype ι]
    (ψ : ι → Space → ℝ) (hψ : ∀ k, ContDiff ℝ ∞ (ψ k))
    (hcover : ∀ ξ, ∃ k, ψ k ξ ≠ 0) :
    ∃ φ : ι → Space → ℝ, (∀ k, ContDiff ℝ ∞ (φ k)) ∧
      (∀ k ξ, |φ k ξ| ≤ 1) ∧ (∀ ξ, ∑ k, φ k ξ ^ 2 = 1) ∧
      (∀ k ξ, ψ k ξ = 0 → φ k ξ = 0) := by
  let S (ξ : Space) : ℝ := ∑ k, ψ k ξ ^ 2
  have hle (k : ι) (ξ : Space) : ψ k ξ ^ 2 ≤ S ξ :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (ψ j ξ)) (Finset.mem_univ k)
  have hS (ξ : Space) : 0 < S ξ := by
    obtain ⟨k, hk⟩ := hcover ξ
    exact (sq_pos_of_ne_zero hk).trans_le (hle k ξ)
  have hsmooth : ContDiff ℝ ∞ S :=
    ContDiff.sum (s := Finset.univ) fun k _ ↦ (hψ k).pow 2
  let φ (k : ι) (ξ : Space) : ℝ := ψ k ξ / Real.sqrt (S ξ)
  have hsq (ξ : Space) : ∑ k, φ k ξ ^ 2 = 1 := by
    change (∑ k, (ψ k ξ / Real.sqrt (S ξ)) ^ 2) = 1
    simp_rw [div_pow, Real.sq_sqrt (hS ξ).le]
    rw [← Finset.sum_div]
    exact div_self (hS ξ).ne'
  refine ⟨φ, ?_, ?_, hsq, ?_⟩
  · intro k
    exact (hψ k).div (hsmooth.sqrt fun ξ ↦ (hS ξ).ne')
      (fun ξ ↦ (Real.sqrt_pos.mpr (hS ξ)).ne')
  · intro k ξ
    have hk : φ k ξ ^ 2 ≤ ∑ j, φ j ξ ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (φ j ξ)) (Finset.mem_univ k)
    rw [hsq ξ] at hk
    exact abs_le_of_sq_le_sq (by simpa only [one_pow] using hk) zero_le_one
  · intro k ξ hk
    change ψ k ξ / Real.sqrt (S ξ) = 0
    rw [hk, zero_div]

/-- A bounded real chart cutoff gives a self-adjoint contraction. -/
theorem isSelfAdjoint_norm_l2FourierCutoffCLM_le (φ : Space → ℝ)
    (hφ : Measurable φ) (hb : ∀ ξ, |φ ξ| ≤ 1) :
    IsSelfAdjoint (l2FourierCutoffCLM φ hφ hb : Op) ∧
      ‖(l2FourierCutoffCLM φ hφ hb : Op)‖ ≤ 1 := by
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr ?_,
    norm_l2FourierCutoffCLM_le φ hφ hb⟩
  intro v w
  change ⟪l2FourierCutoffCLM φ hφ hb v, w⟫_ℂ =
    ⟪v, l2FourierCutoffCLM φ hφ hb w⟫_ℂ
  simpa only [l2FourierCutoffCLM_apply] using inner_l2FourierCutoff_left φ hφ hb v w

private theorem fourier_joinedConeCutoff_ae (φ : Space → ℝ) (hφ : Measurable φ)
    (hb : ∀ ξ, |φ ξ| ≤ 1) (v : L²) :
    (𝓕₂ (l2FourierCutoffCLM φ hφ hb v) : Space → ℂ) =ᵐ[volume]
      fun ξ ↦ (φ ξ : ℂ) * 𝓕₂ v ξ := by
  rw [l2FourierCutoffCLM_apply]
  simpa only [smul_eq_mul] using fourierTransform_l2FourierCutoff_ae φ hφ hb v

/-- Section 5.3. A square partition of symbols gives a square resolution of the identity on the
chart. -/
theorem sum_mul_joinedConeCutoff_eq_one {ι : Type*} [Fintype ι]
    (φ : ι → Space → ℝ) (hφ : ∀ k, Measurable (φ k))
    (hb : ∀ k ξ, |φ k ξ| ≤ 1)
    (hsq : ∀ᵐ ξ ∂(volume : Measure Space), ∑ k, φ k ξ ^ 2 = 1) :
    let Q : ι → Op := fun k ↦ l2FourierCutoffCLM (φ k) (hφ k) (hb k)
    ∑ k, Q k * Q k = 1 := by
  let Q : ι → Op := fun k ↦ l2FourierCutoffCLM (φ k) (hφ k) (hb k)
  change (∑ k, Q k * Q k) = 1
  apply ContinuousLinearMap.ext
  intro v
  rw [_root_.sum_apply]
  change (∑ k, Q k (Q k v)) = v
  apply (𝓕₂).injective
  rw [map_sum]
  apply Lp.ext
  have htwice (k : ι) :
      (𝓕₂ (Q k (Q k v)) : Space → ℂ) =ᵐ[volume]
        fun ξ ↦ (φ k ξ : ℂ) ^ 2 * 𝓕₂ v ξ := by
    filter_upwards [fourier_joinedConeCutoff_ae (φ k) (hφ k) (hb k) (Q k v),
      fourier_joinedConeCutoff_ae (φ k) (hφ k) (hb k) v] with ξ h₁ h₂
    change 𝓕₂ (Q k (Q k v)) ξ = (φ k ξ : ℂ) * 𝓕₂ (Q k v) ξ at h₁
    change 𝓕₂ (Q k v) ξ = (φ k ξ : ℂ) * 𝓕₂ v ξ at h₂
    rw [h₁, h₂, pow_two, mul_assoc]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun k ↦ 𝓕₂ (Q k (Q k v))),
    eventually_all.mpr htwice, hsq] with ξ hsum hterms hξ
  have hcast : (∑ k, (φ k ξ : ℂ) ^ 2) = 1 := by
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_sum, hξ, Complex.ofReal_one]
  rw [hsum]
  calc
    (∑ k, 𝓕₂ (Q k (Q k v)) ξ) = ∑ k, (φ k ξ : ℂ) ^ 2 * 𝓕₂ v ξ :=
      Finset.sum_congr rfl fun k _ ↦ hterms k
    _ = 𝓕₂ v ξ := by rw [← Finset.sum_mul, hcast, one_mul]

/-- Section 5.3. The sum of symmetric packets equals the chart operator plus a sum of commutators.
-/
theorem sum_joinedCone_sandwich {ι : Type*} [Fintype ι] (W : Op) (Q : ι → Op)
    (hQ : ∑ k, Q k * Q k = 1) :
    ∑ k, Q k * W * Q k = W + ∑ k, (Q k * W - W * Q k) * Q k := by
  calc
    _ = ∑ k, ((Q k * W - W * Q k) * Q k + W * (Q k * Q k)) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [sub_mul, ← mul_assoc W, sub_add_cancel]
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hQ, mul_one, add_comm]

private theorem joinedCone_eLpNorm_fourier (v : L²) :
    eLpNorm (𝓕₂ v : Space → ℂ) 2 volume = ENNReal.ofReal ‖v‖ := by
  calc
    _ = ‖𝓕₂ v‖ₑ := (Lp.eNorm_def _).symm
    _ = ENNReal.ofReal ‖𝓕₂ v‖ := (ofReal_norm _).symm
    _ = _ := congrArg ENNReal.ofReal ((𝓕₂).norm_map v)

/-- Section 5.3, (B.5). The symmetric packet defect for planar coefficient multiplication gains one
derivative from `L²` to `H¹`. The constant is uniform in `ε` and the bound uses the first ten
positive coefficient derivative orders. -/
theorem exists_eLpNorm_joinedCone_sandwich_sub_le {ι : Type*} [Fintype ι] :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (φ : ι → Space → ℝ) (hφ : ∀ k, ContDiff ℝ ∞ (φ k))
        (hb : ∀ k ξ, |φ k ξ| ≤ 1)
        (hsq : ∀ᵐ ξ ∂(volume : Measure Space), ∑ k, φ k ξ ^ 2 = 1)
        {C : ℝ} (hC : 0 ≤ C)
        (horder : ∀ k (j : ℕ), j ≤ 3 → ∀ ξ : Space,
          ‖iteratedFDeriv ℝ j (Complex.ofReal ∘ φ k) ξ‖ ≤
            C * Real.sqrt (1 + ‖ξ‖ ^ 2) ^ (-(j : ℝ)))
        (a : ℝ → Space → ℂ) (b D : ℝ → ℝ) {ε₀ : ℝ}
        (ha : ∀ ε ∈ Ioo (0 : ℝ) ε₀, ContDiff ℝ ∞ (a ε))
        (hab : ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ x, ‖a ε x‖ ≤ b ε)
        (hD : ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ j : ℕ, 1 ≤ j → j ≤ 10 → ∀ x : Space,
          ‖iteratedFDeriv ℝ j (a ε) x‖ ≤ D ε)
        (ε : ℝ) (hε : ε ∈ Ioo (0 : ℝ) ε₀) (v : L²),
        let Q : ι → Op := fun k ↦ l2FourierCutoffCLM (φ k) (hφ k).continuous.measurable (hb k)
        let W := mulCoefficientL2CLM (a ε) (ha ε hε).continuous.measurable (hab ε hε)
        let R := (∑ k, Q k * W * Q k) - W
        eLpNorm (fun ξ : Space ↦ Real.sqrt (1 + ‖ξ‖ ^ 2) • 𝓕₂ (R v) ξ) 2 volume ≤
          ∑ _k : ι, ENNReal.ofReal (K * C * D ε) * ENNReal.ofReal ‖v‖ := by
  obtain ⟨K, hK₀, hK⟩ := exists_weighted_fourier_eLpNorm_coefficientCommutatorL2_le_of_order
    (u := 0) (d := 0) (by decide) (Or.inr rfl)
  refine ⟨K, hK₀, ?_⟩
  intro φ hφ hb hsq C hC horder a b D ε₀ ha hab hD ε hε v
  let Q : ι → Op := fun k ↦ l2FourierCutoffCLM (φ k) (hφ k).continuous.measurable (hb k)
  let W := mulCoefficientL2CLM (a ε) (ha ε hε).continuous.measurable (hab ε hε)
  let R (k : ι) : Op := (Q k * W - W * Q k) * Q k
  let f (k : ι) (ξ : Space) : ℂ := Real.sqrt (1 + ‖ξ‖ ^ 2) • 𝓕₂ (R k v) ξ
  have hterm (k : ι) :
      eLpNorm (f k) 2 volume ≤ ENNReal.ofReal (K * C * D ε) * ENNReal.ofReal ‖v‖ := by
    let A : Space → ℂ := Complex.ofReal ∘ φ k
    have hA : ContDiff ℝ ∞ A := Complex.ofRealCLM.contDiff.comp (hφ k)
    have hAorder : ∀ j : ℕ, j ≤ 3 → ∀ ξ : Space,
        ‖iteratedFDeriv ℝ j A ξ‖ ≤
          C * Real.sqrt (1 + ‖ξ‖ ^ 2) ^ (0 - (j : ℝ)) := by
      simpa only [zero_sub] using horder k
    let B := boundedFourierMultiplierL2 A hA.continuous.measurable
      (norm_symbol_le_of_order le_rfl hC hAorder)
    have hB : Q k = B := by
      apply ContinuousLinearMap.ext
      intro w
      apply (𝓕₂).injective
      apply Lp.ext
      exact (fourier_joinedConeCutoff_ae (φ k) (hφ k).continuous.measurable (hb k) w).trans
        (coeFn_fourier_boundedFourierMultiplierL2 A _ _ w).symm
    have hR : R k v =
        coefficientCommutatorL2 B (a ε) (ha ε hε).continuous.measurable (hab ε hε) (Q k v) := by
      change (Q k * W - W * Q k) (Q k v) = _
      rw [← hB]; rfl
    have hbound := hK hA (ha ε hε) (hab ε hε) hC
      (by simpa only [Int.cast_zero] using hAorder) (hD ε hε) (Q k v)
    dsimp only at hbound
    have hbound' : eLpNorm (fun ξ : Space ↦ Real.sqrt (1 + ‖ξ‖ ^ 2) •
        (𝓕 (coefficientCommutatorL2 B (a ε) (ha ε hε).continuous.measurable
          (hab ε hε) (Q k v))) ξ) 2 volume ≤
        ENNReal.ofReal (K * C * D ε) * eLpNorm (fun ξ : Space ↦ (𝓕 (Q k v)) ξ) 2 volume := by
      simpa only [sub_zero, zero_add, zpow_one, zpow_zero, Real.sqrt_one, one_smul]
        using hbound
    have hcontract : ‖Q k v‖ ≤ ‖v‖ := by
      change ‖l2FourierCutoffCLM (φ k) (hφ k).continuous.measurable (hb k) v‖ ≤ ‖v‖
      rw [l2FourierCutoffCLM_apply]
      exact norm_l2FourierCutoff_le (φ k) (hφ k).continuous.measurable (hb k) v
    show eLpNorm (fun ξ : Space ↦ Real.sqrt (1 + ‖ξ‖ ^ 2) • 𝓕₂ (R k v) ξ) 2 volume ≤ _
    rw [hR]
    calc
      _ ≤ ENNReal.ofReal (K * C * D ε) * eLpNorm (fun ξ : Space ↦ (𝓕 (Q k v)) ξ) 2 volume :=
        hbound'
      _ = ENNReal.ofReal (K * C * D ε) * ENNReal.ofReal ‖Q k v‖ :=
        congrArg (ENNReal.ofReal (K * C * D ε) * ·) (joinedCone_eLpNorm_fourier (Q k v))
      _ ≤ _ := mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hcontract)
  have hQ : ∑ k, Q k * Q k = 1 :=
    sum_mul_joinedConeCutoff_eq_one φ (fun k ↦ (hφ k).continuous.measurable) hb hsq
  have hdefect : (∑ k, Q k * W * Q k) - W = ∑ k, R k := by
    rw [sum_joinedCone_sandwich W Q hQ, add_sub_cancel_left]
  change eLpNorm
    (fun ξ : Space ↦ Real.sqrt (1 + ‖ξ‖ ^ 2) • 𝓕₂ (((∑ k, Q k * W * Q k) - W) v) ξ)
    2 volume ≤ _
  rw [hdefect, _root_.sum_apply, map_sum]
  have hsum :
      (fun ξ : Space ↦ Real.sqrt (1 + ‖ξ‖ ^ 2) • (∑ k, 𝓕₂ (R k v)) ξ)
        =ᵐ[volume] ∑ k, f k := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun k ↦ 𝓕₂ (R k v))] with ξ hξ
    simp only [hξ, Finset.sum_apply, f, Finset.smul_sum]
  rw [eLpNorm_congr_ae hsum]
  exact (eLpNorm_sum_le one_le_two).trans (Finset.sum_le_sum fun k _ ↦ hterm k)

end NLW
