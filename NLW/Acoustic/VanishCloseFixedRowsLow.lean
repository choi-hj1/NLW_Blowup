module

public import NLW.Acoustic.VanishCloseFixedRowsLowBound
public import NLW.Acoustic.VanishCloseFixedRowsLimit
public import NLW.Acoustic.GraphRebasedTestCoercivity

import all NLW.Acoustic.VanishCloseRowsEvolution
import all NLW.Scalar.AdjointCoercivity
import all NLW.Scalar.AdjointEnergy
import all NLW.Scalar.AdjointPair
import NLW.Acoustic.VanishCloseFixedRowsMetric
import NLW.Scalar.PositiveVelocityTightness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The velocity vanishes at low frequencies when `H⁻¹ w` does

Lemmas 8.2 and 8.8. For one test, the velocity `(D w)^` behind a cutoff supported in `H Λ ≤ 2` is
bounded by the scale, by the field and by `H⁻¹ ŵ` there. This uses the adjoint equation. It is
needed to compare the low cutoffs of the two pairs.

* `exists_fixedRows_low_velocity`: the estimate for one test.

The limit along a sequence is in `VanishCloseFixedRowsLowLimit`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Λ" => (scalarBracketFrequency : Space → ℝ)

/-- The derivative of a cutoff supported in a bounded interval of positive numbers. -/
theorem exists_fixedRows_profile_bounds {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ₁ : ∀ s, |ψ s| ≤ 1)
    (hz : ∀ s, 2 < s → ψ s = 0) (hz₀ : ∀ s ≤ 0, ψ s = 0) :
    ∃ ℓ : ℝ, 1 ≤ ℓ ∧ (∀ s, |ψ s| ≤ ℓ ∧ |deriv ψ s * s| ≤ ℓ) ∧ ∀ s t, |ψ s - ψ t| ≤ ℓ * |s - t| := by
  have hs : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := (0 : ℝ)) (b := 2)) fun s hs ↦
      ⟨not_lt.mp fun h ↦ hs (hz₀ s h.le), not_lt.mp fun h ↦ hs (hz s h)⟩
  have hd : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
  obtain ⟨A, hA⟩ := hs.deriv.exists_bound_of_continuous hd
  obtain ⟨B, hB⟩ := (hs.deriv.mul_right (f' := fun s ↦ s)).exists_bound_of_continuous
    (hd.mul continuous_id)
  refine ⟨max 1 (max A B), le_max_left _ _, fun s ↦ ⟨(hψ₁ s).trans (le_max_left _ _),
    (hB s).trans ((le_max_right _ _).trans (le_max_right _ _))⟩, fun s t ↦ ?_⟩
  exact Convex.norm_image_sub_le_of_norm_deriv_le (f := ψ) (s := univ)
    (fun x _ ↦ hψ.differentiable (by simp) x)
    (fun x _ ↦ (hA x).trans ((le_max_left _ _).trans (le_max_right _ _))) convex_univ (mem_univ t)
    (mem_univ s)

/-- Local fields of a test vanish on a time slice which does not meet its support. -/
theorem fixedRows_slice_eq_zero {D : Fin 3 → CT → ℝ} {v : CT → ℂ} {t : ℝ}
    (hout : ∀ y : Fin 3 → ℝ, (t, y) ∉ tsupport v) (x : Space) :
    scalarSpatialFourier (rowsDrift D v) (t, x) = 0 ∧
      scalarSpatialFourier (scalarTimeDeriv (scalarTransport D v)) (t, x) = 0 := by
  have h₁ {u : CT → ℂ} (hu : tsupport u ⊆ tsupport v) (y : Fin 3 → ℝ) :
      scalarTimeDeriv u (t, y) = 0 := by
    have h := image_eq_zero_of_notMem_tsupport (f := fderiv ℝ u) (x := (t, y))
      fun hy ↦ hout y (hu (tsupport_fderiv_subset ℝ hy))
    change fderiv ℝ u (t, y) (1, 0) = 0
    rw [h]
    rfl
  have h₂ := tsupport_scalarTransport_subset D v
  refine ⟨scalarSpatialFourier_eq_zero_of_slice (fun y ↦ ?_) x,
    scalarSpatialFourier_eq_zero_of_slice (h₁ h₂) x⟩
  have h₃ := congrFun (scalarTransport_eq_rowsDrift D v) (t, y)
  rw [Pi.add_apply, h₁ subset_rfl y, zero_add] at h₃
  rw [← h₃]
  exact image_eq_zero_of_notMem_tsupport fun hy ↦ hout y (h₂ hy)

/-- Lemma 8.2: equipartition at low frequencies for one test. The velocity on the support of the
cutoff is controlled by the scale, by the field and by `H⁻¹ ŵ` on `H Λ ≤ 2`. The constant depends on
the cutoff `ψ`, on `δ` and `c`, and on bounds of the coefficients, of the bracket norm, of the
velocity and of the residual. -/
theorem exists_fixedRows_low_velocity {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ₁ : ∀ s, |ψ s| ≤ 1)
    (hz : ∀ s, 2 < s → ψ s = 0) (hz₀ : ∀ s ≤ 0, ψ s = 0) {δ : ℝ} (hδ : 0 ≤ δ) (c : ℝ)
    {K C V₁ Wb K₀ : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C) (hV₁ : 0 ≤ V₁) (hWb : 0 ≤ Wb) (hK₀ : 0 ≤ K₀) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {h : ℝ}, 0 < h → h ≤ 1 → ∀ {D : Fin 3 → CT → ℝ} {g : Fin 3 → Fin 3 → CT → ℝ}
      {V₀ : ℝ → ℝ} {W₀ : CT → ℝ} {v : CT → ℂ}, (∀ i, ContDiff ℝ ∞ (D i)) →
      (∀ i a, HasCompactSupport (D i ∘ scalarSliceMap a)) → (∀ i j, ContDiff ℝ ∞ (g i j)) →
      (∀ i j a, HasCompactSupport ((fun x ↦ g i j x - if i = j then 1 else 0) ∘ scalarSliceMap a)) →
      Continuous V₀ → (∀ t, |V₀ t| ≤ V₁) → Continuous W₀ → (∀ x, v x ≠ 0 → |W₀ x| ≤ Wb) →
      ContDiff ℝ ∞ v → HasCompactSupport v →
      (∀ t, (∀ y : Fin 3 → ℝ, (t, y) ∉ tsupport v) ∨ (0 ≤ t ∧
        FixedRowsDrift K (fixedRowsSliceDrift D t) ∧
          ∀ i j, FixedRowsAmp C fun z _ ↦ fixedRowsSlicePotential g t i j z)) →
      adjointBracketNorm v ≤ K₀ → scalarL2Norm (scalarTransport D v) ≤ K₀ →
      scalarL2Norm (scalarShiftedOperator D g
        (fun x ↦ (carrierScale h δ x.1)⁻¹ ^ 2 * V₀ x.1 + W₀ x) c v) ≤ K₀ →
      adjointLowNorm (carrierScale h δ) v ≤ K₀ →
      ∫ z, ψ (carrierScale h δ z.1 * Λ z.2) *
          ‖scalarSpatialFourier (scalarTransport D v) z‖ ^ 2 ∂MST ≤
        M * (h + scalarL2Norm v + adjointLowNorm (carrierScale h δ) v) := by
  obtain ⟨ℓ, hℓ₁, hℓ, hlip⟩ := exists_fixedRows_profile_bounds hψ hψ₁ hz hz₀
  have hℓ₀ : 0 ≤ ℓ := zero_le_one.trans hℓ₁
  have hMs := fixedRowsMass_nonneg
  have hπ := Real.pi_pos
  let A₁ := fixedRowsMass * (4 * Real.pi * K * ℓ)
  let A₂ := fixedRowsMass * (2 * K) * 2
  let B₁ := 6 * (1 + 3 * (fixedRowsMass * C))
  let B₂ := fixedRowsMass * (2 * K * 2) + 2 * |c|
  let B₃ := B₁ * K₀ + B₂ * K₀ + V₁ * K₀ + (K₀ + (Wb + c ^ 2) * K₀)
  have hA₁ : 0 ≤ A₁ := by positivity
  have hA₂ : 0 ≤ A₂ := by positivity
  have hB₁ : 0 ≤ B₁ := by positivity
  have hB₂ : 0 ≤ B₂ := by positivity
  have hB₃ : 0 ≤ B₃ := by positivity
  refine ⟨A₁ * K₀ * K₀ + δ * ℓ * K₀ + (A₂ * K₀ + B₃), by positivity, ?_⟩
  intro h hh hh₁ D g V₀ W₀ v hD hDc hg hgc hV hVb hWc hW hv hc hsl hbr hTK hres hlowK
  have hHc : Continuous (carrierScale h δ) := continuous_scale h δ
  have hT : IsTest (scalarTransport D v) := isTest_transport hD ⟨hv, hc⟩
  have hTt : IsTest (scalarTimeDeriv (scalarTransport D v)) := hT.direction (1, 0)
  have hr := isTest_rowsDrift hD hv hc
  have hF := continuous_rowsForcing (W₀ := W₀) (c := c) hD hg hv hc hHc
    (fun t ↦ (scale_positive hh δ t).ne') hV
  have hψm : Measurable fun z : ST ↦ ψ (carrierScale h δ z.1 * Λ z.2) := hψ.continuous.measurable.comp
    ((hHc.measurable.comp measurable_fst).mul rowsMultiplier_bracket.measurable)
  have hone : Continuous fun _ : ℝ ↦ (1 : ℝ) := continuous_const
  have hvK : scalarL2Norm v ≤ K₀ := (scalarL2Norm_le_adjointBracketNorm hv hc).trans hbr
  have hn₀ (f : CT → ℂ) : 0 ≤ scalarL2Norm f := Real.sqrt_nonneg _
  have hlow₀ : 0 ≤ adjointLowNorm (carrierScale h δ) v := Real.sqrt_nonneg _
  -- the fields
  obtain ⟨l₁, l₂, l₃, -⟩ := memLp_fixedRowsLowField δ hh hv.continuous hc
  have b₂ : MemLp (rowsBracketField v) 2 MST := (scalarBracketFrequency_plancherel hv hc).1
  have b₁ : Measurable (rowsBracketField v) := rowsMultiplier_bracket.measurable.smul
    (memLp_scalarSpatialFourier_of_continuous hv.continuous hc).1
  have b₃ : lpNorm (rowsBracketField v) 2 MST = adjointBracketNorm v :=
    (scalarL2Norm_eq_lpNorm b₂.aestronglyMeasurable).symm
  obtain ⟨t₁, -, t₂, t₃⟩ := memLp_scalarSpatialFourier_of_continuous hT.1.continuous hT.2
  obtain ⟨f₁, -, f₂, f₃⟩ := memLp_scalarSpatialFourier_of_continuous hF.1 hF.2
  have m₁ := memLp_time_mul_scalarSpatialFourier hr.1.continuous hr.2 hone hψm fun z ↦ hψ₁ _
  have m₂ := memLp_time_mul_scalarSpatialFourier hTt.1.continuous hTt.2 hHc hψm fun z ↦ hψ₁ _
  simp only [one_mul] at m₁
  -- the drift
  have hdr := fixedRows_lpNorm_le_of_slices (Finset.univ : Finset (Fin 2)) m₁.1 m₁.2.2
    (G := ![rowsBracketField v, fixedRowsLowField h δ v]) (c := ![A₁ * h, A₂])
    (by simpa [Fin.forall_fin_two] using ⟨⟨b₁, b₂⟩, l₁, l₂⟩)
    (by simpa [Fin.forall_fin_two] using ⟨mul_nonneg hA₁ hh.le, hA₂⟩) fun t ↦ by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rcases hsl t with hout | ⟨ht, hk, -⟩
      · have e : (fun x : Space ↦ ψ (carrierScale h δ t * Λ x) •
            scalarSpatialFourier (rowsDrift D v) (t, x)) = 0 := funext fun x ↦ by
          rw [(fixedRows_slice_eq_zero hout x).1, smul_zero]
          rfl
        change lpNorm (fun x : Space ↦ ψ (carrierScale h δ t * Λ x) •
          scalarSpatialFourier (rowsDrift D v) (t, x)) 2 volume ≤ _
        rw [e, lpNorm_zero]
        exact add_nonneg (mul_nonneg (mul_nonneg hA₁ hh.le) lpNorm_nonneg)
          (mul_nonneg hA₂ lpNorm_nonneg)
      · refine (fixedRows_low_drift_le hψ.continuous.measurable hℓ₀ hlip hψ₁ hz hh hD hDc hv hc hk
          (carrierScale_mem_Icc hh.le hδ ht).2).trans_eq ?_
        simp only [A₁, A₂]
        ring
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, b₃, l₃] at hdr
  -- the time derivative of the velocity
  have hvel := fixedRows_lpNorm_le_of_slices (Finset.univ : Finset (Fin 4)) m₂.1 m₂.2.2
    (G := ![rowsBracketField v, scalarSpatialFourier (scalarTransport D v), fixedRowsLowField h δ v,
      scalarSpatialFourier (rowsForcing D g (carrierScale h δ) V₀ W₀ c v)]) (c := ![B₁, B₂, V₁, 1])
    (by simpa [Fin.forall_fin_succ] using ⟨⟨b₁, b₂⟩, ⟨t₁, t₂⟩, ⟨l₁, l₂⟩, f₁, f₂⟩)
    (by simpa [Fin.forall_fin_succ] using ⟨hB₁, hB₂, hV₁⟩) fun t ↦ by
      simp only [Fin.sum_univ_four, Matrix.cons_val, one_mul]
      rcases hsl t with hout | ⟨ht, hk, hp⟩
      · have e : (fun x : Space ↦ (carrierScale h δ t * ψ (carrierScale h δ t * Λ x)) •
            scalarSpatialFourier (scalarTimeDeriv (scalarTransport D v)) (t, x)) = 0 := funext fun x ↦ by
          rw [(fixedRows_slice_eq_zero hout x).2, smul_zero]
          rfl
        change lpNorm (fun x : Space ↦ (carrierScale h δ t * ψ (carrierScale h δ t * Λ x)) •
          scalarSpatialFourier (scalarTimeDeriv (scalarTransport D v)) (t, x)) 2 volume ≤ _
        rw [e, lpNorm_zero]
        exact add_nonneg (add_nonneg (add_nonneg (mul_nonneg hB₁ lpNorm_nonneg)
          (mul_nonneg hB₂ lpNorm_nonneg)) (mul_nonneg hV₁ lpNorm_nonneg)) lpNorm_nonneg
      · exact fixedRows_low_velocity_le hψ.continuous.measurable hψ₁ hz hh hD hDc hg hgc hv hc hV W₀ c
          hk hp (hVb t) ((carrierScale_mem_Icc hh.le hδ ht).2.trans hh₁)
  simp only [Fin.sum_univ_four, Matrix.cons_val, one_mul, b₃, l₃, t₃, f₃] at hvel
  have hfor := scalarL2Norm_rowsForcing_le (H := carrierScale h δ) (V₀ := V₀) hWb hWc hW hv.continuous
    hc hF.1 hF.2
  have hvel' := hvel.trans (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hbr hB₁)
    (mul_le_mul_of_nonneg_left hTK hB₂)) (mul_le_mul_of_nonneg_left hlowK hV₁))
      (hfor.trans (add_le_add hres (mul_le_mul_of_nonneg_left hvK (by positivity)))))
  have hdr' := hdr.trans (add_le_add (mul_le_mul_of_nonneg_left hbr (mul_nonneg hA₁ hh.le)) le_rfl)
  refine (fixedRows_low_time hψ hℓ hz δ hh hD hv hc).trans ?_
  set L := adjointLowNorm (carrierScale h δ) v
  set N := scalarL2Norm v
  have hN : 0 ≤ N := hn₀ v
  rw [abs_of_nonneg hδ]
  calc
    _ ≤ ((A₁ * h * K₀ + A₂ * L) + δ * ℓ * N) * K₀ + L * B₃ := by
      refine add_le_add (mul_le_mul (add_le_add hdr' le_rfl) hTK (hn₀ _) (by positivity))
        (mul_le_mul_of_nonneg_left hvel' hlow₀)
    _ = (A₁ * K₀ * K₀) * h + (δ * ℓ * K₀) * N + (A₂ * K₀ + B₃) * L := by ring
    _ ≤ _ := by
      have e₁ : 0 ≤ A₁ * K₀ * K₀ := by positivity
      have e₂ : 0 ≤ δ * ℓ * K₀ := by positivity
      have e₃ : 0 ≤ A₂ * K₀ + B₃ := by positivity
      nlinarith [mul_nonneg e₁ hN, mul_nonneg e₁ hlow₀, mul_nonneg e₂ hh.le, mul_nonneg e₂ hlow₀,
        mul_nonneg e₃ hh.le, mul_nonneg e₃ hN]

end NLW
