module

public import NLW.Acoustic.VanishCloseBasicNullExpand
public import NLW.Acoustic.VanishCloseBasicNullDensity

import all NLW.Scalar.AdjointPair
import all NLW.Scalar.AdjointLowSpacetime
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The equation for the cut test on the Fourier side

Lemma 8.8: `𝓛_c^* (P v) = P (𝓛_c^* v) + [𝓛_c^*, P] v`. The rapid potential depends only on time and
commutes with `P`. The other terms are sums over the derivatives of `v`, and their commutators are
bounded by `B` times the density `Q` and its convolution.

* `basicNull_fourier_operator`: the transform of `P_c u`.
* `BasicNullPair.norm_operator_sub_le`: the bound of the commutator, up to the slow potential.
-/

public section

noncomputable section

open Function MeasureTheory Metric Set
open scoped ContDiff FourierTransform

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "Fo" => scalarSpatialFourier

theorem basicNullDerivative_test {u : CT → ℂ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (α : BasicNullIndex) : ContDiff ℝ ∞ (basicNullDerivative α u) ∧ HasCompactSupport (basicNullDerivative α u) :=
  match α with
  | .inl none => ⟨hu, hc⟩
  | .inl (some none) => ⟨basicNull_smooth_time hu, basicNull_compact_time hc⟩
  | .inl (some (some j)) => ⟨basicNull_smooth_spatial hu j, basicNull_compact_spatial hc j⟩
  | .inr (i, none) => ⟨basicNull_smooth_spatial (basicNull_smooth_time hu) i,
      basicNull_compact_spatial (basicNull_compact_time hc) i⟩
  | .inr (i, some j) => ⟨basicNull_smooth_spatial (basicNull_smooth_spatial hu j) i,
      basicNull_compact_spatial (basicNull_compact_spatial hc j) i⟩

/-- All the derivatives satisfy the two bounds. -/
theorem BasicNullPair.word {m : Space → ℂ} {B h δ : ℝ} {v v' : CT → ℂ} (S : BasicNullPair m B h δ v v')
    (α : BasicNullIndex) : BasicNullWord m (carrierScale h δ) (basicNullDensity (carrierScale h δ) v) B (8 + δ)
      (basicNullDerivative α v) (basicNullDerivative α v') :=
  match α with
  | .inl none => S.word_self
  | .inl (some none) => S.word_time
  | .inl (some (some j)) => S.word_spatial j
  | .inr (i, none) => S.word_spatial_time i
  | .inr (i, some j) => S.word_spatial_spatial i j

private theorem fourier_const_mul (k : ℂ) (f : CT → ℂ) (p : ST) : Fo (fun x ↦ k * f x) p = k * Fo f p := by
  simp only [scalarSpatialFourier, Real.fourier_eq', comp_apply, smul_eq_mul, mul_left_comm _ k, integral_const_mul]

private theorem fourier_time_mul (k : ℝ → ℝ) (f : CT → ℂ) (p : ST) :
    Fo (fun x ↦ (k x.1 : ℂ) * f x) p = (k p.1 : ℂ) * Fo f p := by
  simp only [scalarSpatialFourier, Real.fourier_eq', comp_apply, scalarSliceMap, smul_eq_mul,
    mul_left_comm _ ((k p.1 : ℝ) : ℂ), integral_const_mul]

private theorem fourier_sum {ι : Type*} (s : Finset ι) {f : ι → CT → ℂ} (hf : ∀ i, Continuous (f i))
    (hc : ∀ i, HasCompactSupport (f i)) (p : ST) : Fo (fun x ↦ ∑ i ∈ s, f i x) p = ∑ i ∈ s, Fo (f i) p := by
  simp only [scalarSpatialFourier, Real.fourier_eq', comp_apply, Finset.smul_sum]
  exact integral_finsetSum _ fun i _ ↦ integrable_spatial_fourier_kernel (hf i) (hc i) p

private theorem fourier_add {f g : CT → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f) (hg : Continuous g)
    (hgc : HasCompactSupport g) (p : ST) : Fo (fun x ↦ f x + g x) p = Fo f p + Fo g p :=
  congrFun (spatial_fourier_add hf hfc hg hgc) p

variable {B : Fin 3 → CT → ℝ} {g γ : Fin 3 → Fin 3 → CT → ℝ} {r : ℝ → ℝ} {W : CT → ℝ} {c : ℝ}

/-- The spatial Fourier transform of the adjoint operator, with the potential `r(t) + W`. -/
theorem basicNull_fourier_operator (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hγ : ∀ i j, ContDiff ℝ ∞ (γ i j))
    (hg : ∀ i j x, g i j x = (if i = j then 1 else 0) + γ i j x)
    (ha : ∀ α, ContDiff ℝ ∞ (basicNullCoefficient B γ c α)) (hr : Continuous r) (hW : Continuous W)
    {u : CT → ℂ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (p : ST) :
    Fo (scalarShiftedOperator B g (fun x ↦ r x.1 + W x) c u) p = Fo (scalarTimeDeriv (scalarTimeDeriv u)) p +
      ∑ α, ((basicNullConstant c α : ℂ) * Fo (basicNullDerivative α u) p +
        Fo (fun x ↦ (basicNullCoefficient B γ c α x : ℂ) * basicNullDerivative α u x) p) +
          ((r p.1 : ℂ) * Fo u p + Fo (fun x ↦ (W x : ℂ) * u x) p) := by
  have hd (α : BasicNullIndex) := basicNullDerivative_test hu hc α
  have hof {a : CT → ℝ} (ha : Continuous a) : Continuous fun x ↦ (a x : ℂ) := Complex.continuous_ofReal.comp ha
  have h₀ : Continuous (scalarTimeDeriv (scalarTimeDeriv u)) :=
    (basicNull_smooth_time (basicNull_smooth_time hu)).continuous
  have h₀c : HasCompactSupport (scalarTimeDeriv (scalarTimeDeriv u)) :=
    basicNull_compact_time (basicNull_compact_time hc)
  have h₁ (α : BasicNullIndex) :
      Continuous fun x ↦ (basicNullConstant c α : ℂ) * basicNullDerivative α u x :=
    continuous_const.mul (hd α).1.continuous
  have h₁c (α : BasicNullIndex) :
      HasCompactSupport fun x ↦ (basicNullConstant c α : ℂ) * basicNullDerivative α u x := (hd α).2.mul_left
  have h₂ (α : BasicNullIndex) :
      Continuous fun x ↦ (basicNullCoefficient B γ c α x : ℂ) * basicNullDerivative α u x :=
    (hof (ha α).continuous).mul (hd α).1.continuous
  have h₂c (α : BasicNullIndex) :
      HasCompactSupport fun x ↦ (basicNullCoefficient B γ c α x : ℂ) * basicNullDerivative α u x :=
    (hd α).2.mul_left
  have h₃ : Continuous fun x : CT ↦ (r x.1 : ℂ) * u x := (hof (hr.comp continuous_fst)).mul hu.continuous
  have h₃c : HasCompactSupport fun x : CT ↦ (r x.1 : ℂ) * u x := hc.mul_left
  have h₄ : Continuous fun x : CT ↦ (W x : ℂ) * u x := (hof hW).mul hu.continuous
  have h₄c : HasCompactSupport fun x : CT ↦ (W x : ℂ) * u x := hc.mul_left
  have h₅ (α : BasicNullIndex) : Continuous fun x ↦ (basicNullConstant c α : ℂ) * basicNullDerivative α u x +
      (basicNullCoefficient B γ c α x : ℂ) * basicNullDerivative α u x := (h₁ α).add (h₂ α)
  have h₅c (α : BasicNullIndex) : HasCompactSupport fun x ↦ (basicNullConstant c α : ℂ) *
      basicNullDerivative α u x + (basicNullCoefficient B γ c α x : ℂ) * basicNullDerivative α u x :=
    (h₁c α).add (h₂c α)
  have hsc : HasCompactSupport fun x ↦ ∑ α, ((basicNullConstant c α : ℂ) * basicNullDerivative α u x +
      (basicNullCoefficient B γ c α x : ℂ) * basicNullDerivative α u x) := by
    refine HasCompactSupport.intro (isCompact_iUnion fun α ↦ (h₅c α)) fun x hx ↦ ?_
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    by_contra h
    exact hx (mem_iUnion.mpr ⟨α, subset_tsupport _ h⟩)
  have hs : Continuous fun x ↦ ∑ α, ((basicNullConstant c α : ℂ) * basicNullDerivative α u x +
      (basicNullCoefficient B γ c α x : ℂ) * basicNullDerivative α u x) :=
    continuous_finsetSum Finset.univ fun α _ ↦ h₅ α
  have h₆ : Continuous fun x : CT ↦ (r x.1 : ℂ) * u x + (W x : ℂ) * u x := h₃.add h₄
  have h₆c : HasCompactSupport fun x : CT ↦ (r x.1 : ℂ) * u x + (W x : ℂ) * u x := h₃c.add h₄c
  have h₇ : Continuous fun x ↦ scalarTimeDeriv (scalarTimeDeriv u) x +
      ∑ α, ((basicNullConstant c α : ℂ) * basicNullDerivative α u x +
        (basicNullCoefficient B γ c α x : ℂ) * basicNullDerivative α u x) := h₀.add hs
  have h₇c : HasCompactSupport fun x ↦ scalarTimeDeriv (scalarTimeDeriv u) x +
      ∑ α, ((basicNullConstant c α : ℂ) * basicNullDerivative α u x +
        (basicNullCoefficient B γ c α x : ℂ) * basicNullDerivative α u x) := h₀c.add hsc
  have he : scalarShiftedOperator B g (fun x ↦ r x.1 + W x) c u = fun x ↦
      (scalarTimeDeriv (scalarTimeDeriv u) x + ∑ α, ((basicNullConstant c α : ℂ) * basicNullDerivative α u x +
        (basicNullCoefficient B γ c α x : ℂ) * basicNullDerivative α u x)) +
          ((r x.1 : ℂ) * u x + (W x : ℂ) * u x) := by
    funext x
    rw [scalarShiftedOperator_eq_sum hB hγ hg _ c hu]
    push_cast
    simp only [add_mul]
  rw [he, fourier_add h₇ h₇c h₆ h₆c, fourier_add h₀ h₀c hs hsc,
    fourier_sum _ h₅ h₅c, fourier_add h₃ h₃c h₄ h₄c, fourier_time_mul]
  congr 2
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [fourier_add (h₁ α) (h₁c α) (h₂ α) (h₂c α), fourier_const_mul]

namespace BasicNullPair

variable {m : Space → ℂ} {ε h δ : ℝ} {v v' : CT → ℂ}

/-- The constant of the commutator bound. -/
@[expose] def _root_.NLW.basicNullCommutatorConstant (δ c A : ℝ) : ℝ :=
  2 * δ + δ ^ 2 + (∑ α, |basicNullConstant c α|) * (8 + δ) + 3 * (A * (8 + δ)) * Fintype.card BasicNullIndex

/-- Lemma 8.8: the commutator of `𝓛_c^*` and the cutoff, without the slow potential.
-/
theorem norm_operator_sub_le (S : BasicNullPair m ε h δ v v') (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hγ : ∀ i j, ContDiff ℝ ∞ (γ i j)) (hg : ∀ i j x, g i j x = (if i = j then 1 else 0) + γ i j x)
    (ha : ∀ α, ContDiff ℝ ∞ (basicNullCoefficient B γ c α)) (hr : Continuous r) (hW : Continuous W)
    {K : Set Space} (hK : IsCompact K)
    (haK : ∀ α t, ∀ y ∉ K, basicNullCoefficient B γ c α (scalarSliceMap t y) = 0) {A : ℝ} (hA : 0 ≤ A)
    (haA : ∀ α t ξ, ‖𝓕 (fun y : Space ↦ ((basicNullCoefficient B γ c α (scalarSliceMap t y) : ℝ) : ℂ)) ξ‖ ≤
      A * japaneseBracket ξ ^ (-12 : ℤ)) (t : ℝ) (ξ : Space) :
    ‖(Fo (scalarShiftedOperator B g (fun x ↦ r x.1 + W x) c v') (t, ξ) - Fo (fun x ↦ (W x : ℂ) * v' x) (t, ξ)) -
        m (carrierScale h δ t • ξ) * (Fo (scalarShiftedOperator B g (fun x ↦ r x.1 + W x) c v) (t, ξ) -
          Fo (fun x ↦ (W x : ℂ) * v x) (t, ξ))‖ ≤
      basicNullCommutatorConstant δ c A * (ε * (basicNullDensity (carrierScale h δ) v (t, ξ) +
        basicNullConvolution (basicNullDensity (carrierScale h δ) v) (t, ξ))) := by
  have hδ := S.damping
  have hε := S.const_nonneg
  have hH (s : ℝ) : 0 < carrierScale h δ s := S.carrier_pos s
  have hHc : Continuous (carrierScale h δ) := by unfold carrierScale; fun_prop
  let Q := basicNullDensity (carrierScale h δ) v
  have hQ₀ : ∀ p, 0 ≤ Q p := S.density_nonneg
  let q := Q (t, ξ)
  let z := basicNullConvolution Q (t, ξ)
  have hq : 0 ≤ q := hQ₀ _
  have hz : 0 ≤ z := integral_nonneg fun ζ ↦ mul_nonneg (zpow_nonneg (japaneseBracket_pos ζ).le _) (hQ₀ _)
  let μ := m (carrierScale h δ t • ξ)
  let T (α : BasicNullIndex) : ℂ := (basicNullConstant c α : ℂ) *
      (Fo (basicNullDerivative α v') (t, ξ) - μ * Fo (basicNullDerivative α v) (t, ξ)) +
    (Fo (fun x ↦ (basicNullCoefficient B γ c α x : ℂ) * basicNullDerivative α v' x) (t, ξ) -
      μ * Fo (fun x ↦ (basicNullCoefficient B γ c α x : ℂ) * basicNullDerivative α v x) (t, ξ))
  have hT (α : BasicNullIndex) : ‖T α‖ ≤ |basicNullConstant c α| * ((8 + δ) * (ε * q)) +
      3 * (A * (8 + δ)) * (ε * z) := by
    have hw := S.word α
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hw.near t ξ) (abs_nonneg _)
    · exact hw.norm_coefficient_sub_le S.symbol hε (by positivity) hH hQ₀
        (integrable_basicNullConvolution hHc (fun s ↦ (hH s).le) S.smooth S.compact) (ha α) hK (haK α) hA
          (haA α) t ξ
  have he : (Fo (scalarShiftedOperator B g (fun x ↦ r x.1 + W x) c v') (t, ξ) -
        Fo (fun x ↦ (W x : ℂ) * v' x) (t, ξ)) -
      μ * (Fo (scalarShiftedOperator B g (fun x ↦ r x.1 + W x) c v) (t, ξ) -
        Fo (fun x ↦ (W x : ℂ) * v x) (t, ξ)) =
      (Fo (scalarTimeDeriv (scalarTimeDeriv v')) (t, ξ) -
        μ * Fo (scalarTimeDeriv (scalarTimeDeriv v)) (t, ξ)) + ∑ α, T α := by
    rw [basicNull_fourier_operator hB hγ hg ha hr hW S.smooth' S.compact',
      basicNull_fourier_operator hB hγ hg ha hr hW S.smooth S.compact, S.fourier]
    have hs : ∑ α, T α = ∑ α, ((basicNullConstant c α : ℂ) * Fo (basicNullDerivative α v') (t, ξ) +
          Fo (fun x ↦ (basicNullCoefficient B γ c α x : ℂ) * basicNullDerivative α v' x) (t, ξ)) -
        μ * ∑ α, ((basicNullConstant c α : ℂ) * Fo (basicNullDerivative α v) (t, ξ) +
          Fo (fun x ↦ (basicNullCoefficient B γ c α x : ℂ) * basicNullDerivative α v x) (t, ξ)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun α _ ↦ by simp only [T]; ring
    rw [hs]
    simp only [μ]
    ring
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add (S.time_time t ξ)
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ ↦ hT α))).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change (2 * δ + δ ^ 2) * (ε * q) + _ ≤ basicNullCommutatorConstant δ c A * (ε * (q + z))
  have hs : 0 ≤ ∑ α, |basicNullConstant c α| := Finset.sum_nonneg fun α _ ↦ abs_nonneg _
  have hn : (0 : ℝ) ≤ Fintype.card BasicNullIndex := Nat.cast_nonneg _
  have h₁ : 0 ≤ (2 * δ + δ ^ 2 + (∑ α, |basicNullConstant c α|) * (8 + δ)) * (ε * z) := by positivity
  have h₂ : 0 ≤ 3 * (A * (8 + δ)) * Fintype.card BasicNullIndex * (ε * q) := by positivity
  rw [basicNullCommutatorConstant]
  linarith only [h₁, h₂]

end BasicNullPair

end NLW
