module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The leading logarithmic layer profile

The positive solution of the transition equation (4.11), its joint regularity, and the primitive
with zero limit at the inward end.
-/

public section

open Filter Set MeasureTheory
open scoped Topology ContDiff

namespace NLW

variable {Γ r u : ℝ}

private theorem strictMonoOn_layer_equation (hΓ : 0 < Γ) :
    StrictMonoOn (fun v : ℝ ↦ v + Γ * Real.log v) (Ioi 0) := by
  intro a ha b _ hab
  exact add_lt_add hab (mul_lt_mul_of_pos_left (Real.log_lt_log ha hab) hΓ)

/-- The logarithmic layer equation has exactly one positive solution. -/
theorem existsUnique_layer_root (hΓ : 0 < Γ) (r : ℝ) :
    ∃! u : ℝ, 0 < u ∧ u + Γ * Real.log u = r := by
  let a := min 1 (Real.exp ((r - 1) / Γ))
  let b := max 1 r
  let f := fun v : ℝ ↦ v + Γ * Real.log v
  have ha : 0 < a := lt_min zero_lt_one (Real.exp_pos _)
  have ha₁ : a ≤ 1 := min_le_left _ _
  have hb₁ : 1 ≤ b := le_max_left _ _
  have hab : a ≤ b := ha₁.trans hb₁
  have hfa : f a ≤ r := by
    have hlog : Real.log a ≤ (r - 1) / Γ := by
      rw [← Real.log_exp ((r - 1) / Γ)]
      exact Real.log_le_log ha (min_le_right _ _)
    have hm : Γ * Real.log a ≤ r - 1 := by
      have := (le_div_iff₀ hΓ).mp hlog
      simpa only [mul_comm] using this
    exact (add_le_add ha₁ hm).trans_eq (by ring)
  have hfb : r ≤ f b :=
    (le_max_right 1 r).trans (le_add_of_nonneg_right (mul_nonneg hΓ.le (Real.log_nonneg hb₁)))
  have hc : ContinuousOn f (Icc a b) :=
    continuous_id.continuousOn.add (continuousOn_const.mul
      (Real.continuousOn_log.mono fun _ hv ↦ (ha.trans_le hv.1).ne'))
  obtain ⟨v, hv, hvr⟩ := intermediate_value_Icc hab hc ⟨hfa, hfb⟩
  refine ⟨v, ⟨ha.trans_le hv.1, hvr⟩, fun w hw ↦ ?_⟩
  exact (strictMonoOn_layer_equation hΓ).injOn hw.1 (ha.trans_le hv.1) (hw.2.trans hvr.symm)

/-- The root of the logarithmic layer equation, defined as the infimum of its positive solutions. -/
@[expose] noncomputable def layerRoot (Γ r : ℝ) : ℝ :=
  sInf {u : ℝ | 0 < u ∧ u + Γ * Real.log u = r}

/-- A positive solution of the layer equation equals the layer root. -/
theorem layer_root_eq_of_pos_of_eq (hΓ : 0 < Γ) (hu : 0 < u)
    (heq : u + Γ * Real.log u = r) : layerRoot Γ r = u := by
  have hset : {v : ℝ | 0 < v ∧ v + Γ * Real.log v = r} = {u} := by
    ext v
    change (0 < v ∧ v + Γ * Real.log v = r) ↔ v = u
    refine ⟨fun hv ↦ ?_, fun h ↦ h.symm ▸ ⟨hu, heq⟩⟩
    exact (strictMonoOn_layer_equation hΓ).injOn hv.1 hu (hv.2.trans heq.symm)
  rw [layerRoot, hset, csInf_singleton]

/-- The logarithmic layer root is positive. -/
theorem layer_root_pos (hΓ : 0 < Γ) : 0 < layerRoot Γ r := by
  obtain ⟨u, ⟨hu, heq⟩, _⟩ := existsUnique_layer_root hΓ r
  rwa [layer_root_eq_of_pos_of_eq hΓ hu heq]

/-- The logarithmic layer root satisfies its defining equation. -/
theorem layer_root_add_mul_log (hΓ : 0 < Γ) :
    layerRoot Γ r + Γ * Real.log (layerRoot Γ r) = r := by
  obtain ⟨u, ⟨hu, heq⟩, _⟩ := existsUnique_layer_root hΓ r
  rwa [layer_root_eq_of_pos_of_eq hΓ hu heq]

/-- The root is smooth jointly in the positive coefficient and the radial coordinate. -/
theorem contDiffAt_layer_root {n : ℕ∞ω} (hΓ : 0 < Γ) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ ↦ layerRoot p.1 p.2) (Γ, r) := by
  let u := layerRoot Γ r
  have hu : 0 < u := layer_root_pos hΓ
  let f := fun p : (ℝ × ℝ) × ℝ ↦ p.2 + p.1.1 * Real.log p.2 - p.1.2
  let x : (ℝ × ℝ) × ℝ := ((Γ, r), u)
  have hlog : ContDiffAt ℝ (max n 1) (fun p : (ℝ × ℝ) × ℝ ↦ Real.log p.2) x :=
    (Real.contDiffAt_log.mpr hu.ne').comp x contDiffAt_snd
  have hf : ContDiffAt ℝ (max n 1) f x :=
    (contDiffAt_snd.add (contDiffAt_fst.fst.mul hlog)).sub contDiffAt_fst.snd
  have hn : max n 1 ≠ 0 := ne_of_gt (zero_lt_one.trans_le (le_max_right n 1))
  let A : ℝ →L[ℝ] ℝ := fderiv ℝ f x ∘L .inr ℝ (ℝ × ℝ) ℝ
  have hslice : HasDerivAt (fun y : ℝ ↦ f ((Γ, r), y)) (1 + Γ * u⁻¹) u :=
    ((hasDerivAt_id' u).add ((Real.hasDerivAt_log hu.ne').const_mul Γ)).sub_const r
  have hA : ∀ y, A y = (1 + Γ * u⁻¹) * y := by
    intro y
    have hd := (hf.differentiableAt hn).hasFDerivAt.comp u (hasFDerivAt_prodMk_right (Γ, r) u)
    have he := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L y) (hd.unique hslice.hasFDerivAt)
    simpa only [A, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, mul_comm y] using he
  have hne : 1 + Γ * u⁻¹ ≠ 0 := (add_pos zero_lt_one (mul_pos hΓ (inv_pos.mpr hu))).ne'
  have hinv : A.IsInvertible := by
    apply ContinuousLinearMap.IsInvertible.of_inverse
      (g := (1 + Γ * u⁻¹)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    · apply ContinuousLinearMap.ext
      intro y
      change A ((1 + Γ * u⁻¹)⁻¹ * y) = y
      rw [hA, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    · apply ContinuousLinearMap.ext
      intro y
      change (1 + Γ * u⁻¹)⁻¹ * A y = y
      rw [hA, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  let ψ := hf.implicitFunction hn hinv
  have hψ : ContDiffAt ℝ (max n 1) ψ (Γ, r) := hf.contDiffAt_implicitFunction hn hinv
  have hψpos : ∀ᶠ p in 𝓝 (Γ, r), 0 < ψ p := by
    have hvalue : ψ (Γ, r) = u := hf.implicitFunction_apply_self hn hinv
    exact hψ.continuousAt (Ioi_mem_nhds (hvalue.symm ▸ hu))
  have hΓnear : ∀ᶠ p : ℝ × ℝ in 𝓝 (Γ, r), 0 < p.1 :=
    continuous_fst.continuousAt (Ioi_mem_nhds hΓ)
  have hbase : f x = 0 := sub_eq_zero.mpr (layer_root_add_mul_log hΓ)
  apply ((hψ.congr_of_eventuallyEq ?_).of_le (le_max_left n 1))
  filter_upwards [hf.eventually_apply_implicitFunction hn hinv, hψpos, hΓnear]
    with p hp hpψ hpΓ
  exact layer_root_eq_of_pos_of_eq hpΓ hpψ (sub_eq_zero.mp (hp.trans hbase))

/-- Joint smoothness of the layer root on the positive-coefficient half-plane. -/
theorem contDiffOn_layer_root {n : ℕ∞ω} :
    ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ layerRoot p.1 p.2) {p | 0 < p.1} :=
  fun _ hp ↦ (contDiffAt_layer_root hp).contDiffWithinAt

/-- The radial derivative of the layer root is the root divided by its sum with the coefficient. -/
theorem hasDerivAt_layer_root (hΓ : 0 < Γ) :
    HasDerivAt (layerRoot Γ) (layerRoot Γ r / (Γ + layerRoot Γ r)) r := by
  have hc : ContDiffAt ℝ 1 (layerRoot Γ) r :=
    (contDiffAt_layer_root hΓ).comp r (contDiffAt_const.prodMk contDiffAt_id)
  have hu := layer_root_pos (r := r) hΓ
  have hd := hc.differentiableAt one_ne_zero |>.hasDerivAt
  have heq := hd.add ((hd.log hu.ne').const_mul Γ)
  have heq' := heq.congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ (layer_root_add_mul_log hΓ).symm)
  have h := heq'.unique (hasDerivAt_id' r)
  apply hd.congr_deriv
  apply (eq_div_iff (add_pos hΓ hu).ne').2
  field_simp [hu.ne'] at h
  linarith only [h]

/-- The radial derivative in deriv form. -/
theorem deriv_layer_root (hΓ : 0 < Γ) :
    deriv (layerRoot Γ) r = layerRoot Γ r / (Γ + layerRoot Γ r) :=
  (hasDerivAt_layer_root hΓ).deriv

/-- Differentiation at fixed radius with respect to the positive coefficient. -/
theorem hasDerivAt_layer_root_coeff (hΓ : 0 < Γ) :
    HasDerivAt (fun γ ↦ layerRoot γ r)
      (-(layerRoot Γ r * Real.log (layerRoot Γ r)) / (Γ + layerRoot Γ r)) Γ := by
  have hc : ContDiffAt ℝ 1 (fun γ ↦ layerRoot γ r) Γ :=
    (contDiffAt_layer_root (r := r) hΓ).comp (f := fun γ : ℝ ↦ (γ, r)) Γ
      (contDiff_prodMk_left r).contDiffAt
  have hu := layer_root_pos (r := r) hΓ
  have hd := hc.differentiableAt one_ne_zero |>.hasDerivAt
  have heq := hd.add ((hasDerivAt_id' Γ).mul (hd.log hu.ne'))
  have heq' := heq.congr_of_eventuallyEq (f₁ := fun _ ↦ r) (by
    filter_upwards [Ioi_mem_nhds hΓ] with γ hγ
    exact (layer_root_add_mul_log hγ).symm)
  have h := heq'.unique (hasDerivAt_const Γ r)
  apply hd.congr_deriv
  apply (eq_div_iff (add_pos hΓ hu).ne').2
  field_simp [hu.ne'] at h
  linarith only [h]

/-- The coefficient derivative in deriv form. -/
theorem deriv_layer_root_coeff (hΓ : 0 < Γ) :
    deriv (fun γ ↦ layerRoot γ r) Γ =
      -(layerRoot Γ r * Real.log (layerRoot Γ r)) / (Γ + layerRoot Γ r) :=
  (hasDerivAt_layer_root_coeff hΓ).deriv

/-- The differential of the root in the coefficient and radial variables. -/
theorem fderiv_layer_root_apply (hΓ : 0 < Γ) (p : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ ↦ layerRoot q.1 q.2) (Γ, r) p =
      (layerRoot Γ r / (Γ + layerRoot Γ r)) *
        (p.2 - Real.log (layerRoot Γ r) * p.1) := by
  let D := fderiv ℝ (fun q : ℝ × ℝ ↦ layerRoot q.1 q.2) (Γ, r)
  have hd := ((contDiffAt_layer_root (r := r) (n := 1) hΓ).differentiableAt
    one_ne_zero).hasFDerivAt
  have hleft : HasDerivAt (fun γ : ℝ ↦ (γ, r)) (1, 0) Γ :=
    HasDerivAt.prodMk (hasDerivAt_id' Γ) (hasDerivAt_const Γ r)
  have hright : HasDerivAt (fun t : ℝ ↦ (Γ, t)) (0, 1) r :=
    HasDerivAt.prodMk (hasDerivAt_const r Γ) (hasDerivAt_id' r)
  have hdl := hd.comp_hasDerivAt Γ hleft
  have hdr := hd.comp_hasDerivAt r hright
  have hl : D (1, 0) = -(layerRoot Γ r * Real.log (layerRoot Γ r)) / (Γ + layerRoot Γ r) :=
    hdl.unique (hasDerivAt_layer_root_coeff (r := r) hΓ)
  have hr : D (0, 1) = layerRoot Γ r / (Γ + layerRoot Γ r) :=
    hdr.unique (hasDerivAt_layer_root (r := r) hΓ)
  change D p = _
  have hp : p = p.1 • ((1, 0) : ℝ × ℝ) + p.2 • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  calc
    D p = D (p.1 • ((1, 0) : ℝ × ℝ) + p.2 • ((0, 1) : ℝ × ℝ)) := congrArg D hp
    _ = _ := by
      rw [map_add, map_smul, map_smul, hl, hr]
      simp only [smul_eq_mul]
      field_simp [(add_pos hΓ (layer_root_pos (r := r) hΓ)).ne']
      ring

/-- At every radius the layer slope lies strictly between zero and one. -/
theorem deriv_layer_root_mem_Ioo (hΓ : 0 < Γ) : deriv (layerRoot Γ) r ∈ Ioo (0 : ℝ) 1 := by
  have hu := layer_root_pos (r := r) hΓ
  have hden := add_pos hΓ hu
  rw [deriv_layer_root hΓ]
  exact ⟨div_pos hu hden, (div_lt_one hden).2 (lt_add_of_pos_left _ hΓ)⟩

/-- The first-order differential equation in (4.11). -/
theorem add_mul_deriv_layer_root (hΓ : 0 < Γ) :
    (Γ + layerRoot Γ r) * deriv (layerRoot Γ) r = layerRoot Γ r := by
  rw [deriv_layer_root hΓ, mul_div_cancel₀ _ (add_pos hΓ (layer_root_pos hΓ)).ne']

/-- The second radial derivative follows by differentiating the radial slope. -/
theorem hasDerivAt_deriv_layer_root (hΓ : 0 < Γ) :
    HasDerivAt (deriv (layerRoot Γ))
      (Γ * layerRoot Γ r / (Γ + layerRoot Γ r) ^ 3) r := by
  have hd := hasDerivAt_layer_root (r := r) hΓ
  have hden := (add_pos hΓ (layer_root_pos (r := r) hΓ)).ne'
  have hquot := hd.div (hd.const_add Γ) hden
  have h := hquot.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ deriv_layer_root hΓ)
  apply h.congr_deriv
  field_simp [hden]
  ring

/-- Exponentiating the defining equation separates the inward exponential factor. -/
theorem layer_root_eq_exp_mul (hΓ : 0 < Γ) :
    layerRoot Γ r = Real.exp (r / Γ) * Real.exp (-layerRoot Γ r / Γ) := by
  have heq := layer_root_add_mul_log (r := r) hΓ
  have hlog : Real.log (layerRoot Γ r) = r / Γ + -layerRoot Γ r / Γ := by
    rw [← add_div]
    apply (eq_div_iff hΓ.ne').2
    linarith only [heq]
  rw [← Real.exp_add, ← hlog, Real.exp_log (layer_root_pos hΓ)]

/-- The inward exponential upper bound holds at every radius. -/
theorem layer_root_le_exp (hΓ : 0 < Γ) : layerRoot Γ r ≤ Real.exp (r / Γ) := by
  calc
    layerRoot Γ r = Real.exp (r / Γ) * Real.exp (-layerRoot Γ r / Γ) :=
      layer_root_eq_exp_mul hΓ
    _ ≤ Real.exp (r / Γ) * 1 :=
      mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (layer_root_pos hΓ).le) hΓ.le))
        (Real.exp_pos _).le
    _ = _ := mul_one _

/-- The inward exponential has a matching lower bound on the nonpositive half-line. -/
theorem layer_root_left_bounds (hΓ : 0 < Γ) (hr : r ≤ 0) :
    Real.exp (-1 / Γ) * Real.exp (r / Γ) ≤ layerRoot Γ r ∧
      layerRoot Γ r ≤ Real.exp (r / Γ) := by
  have hu := layer_root_le_exp (r := r) hΓ
  have hu₁ : layerRoot Γ r ≤ 1 :=
    hu.trans (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg hr hΓ.le))
  refine ⟨?_, hu⟩
  calc
    _ ≤ Real.exp (-layerRoot Γ r / Γ) * Real.exp (r / Γ) :=
      mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hu₁) hΓ.le))
        (Real.exp_pos _).le
    _ = layerRoot Γ r := (mul_comm _ _).trans (layer_root_eq_exp_mul hΓ).symm

/-- The radial slope also admits two-sided inward exponential bounds. -/
theorem deriv_layer_root_left_bounds (hΓ : 0 < Γ) (hr : r ≤ 0) :
    (Real.exp (-1 / Γ) / (Γ + 1)) * Real.exp (r / Γ) ≤ deriv (layerRoot Γ) r ∧
      deriv (layerRoot Γ) r ≤ Real.exp (r / Γ) / Γ := by
  have hu := layer_root_pos (r := r) hΓ
  have hden := add_pos hΓ hu
  obtain ⟨hlo, hhi⟩ := layer_root_left_bounds hΓ hr
  have hu₁ := hhi.trans (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg hr hΓ.le))
  rw [deriv_layer_root hΓ]
  constructor
  · calc
      _ = (Real.exp (-1 / Γ) * Real.exp (r / Γ)) / (Γ + 1) := by ring
      _ ≤ layerRoot Γ r / (Γ + 1) := div_le_div_of_nonneg_right hlo (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left hu.le hden (add_le_add le_rfl hu₁)
  · calc
      _ ≤ layerRoot Γ r / Γ :=
        div_le_div_of_nonneg_left hu.le hΓ (le_add_of_nonneg_right hu.le)
      _ ≤ _ := div_le_div_of_nonneg_right hhi hΓ.le

/-- The layer root is comparable to the radius to the right of one. -/
theorem layer_root_right_bounds (hΓ : 0 < Γ) (hr : 1 ≤ r) :
    r / (1 + Γ) ≤ layerRoot Γ r ∧ layerRoot Γ r ≤ r := by
  have hu := layer_root_pos (r := r) hΓ
  have heq := layer_root_add_mul_log (r := r) hΓ
  have hu₁ : 1 ≤ layerRoot Γ r := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos hΓ.le (Real.log_nonpos hu.le h.le)
    linarith only [this, hr, h, heq]
  have hlog := Real.log_le_sub_one_of_pos hu
  refine ⟨(div_le_iff₀ (add_pos zero_lt_one hΓ)).2 ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left hlog hΓ.le
    linarith only [this, heq, hΓ]
  · have := mul_nonneg hΓ.le (Real.log_nonneg hu₁)
    linarith only [this, heq]

/-- The nonnegative outward defect is at most logarithmic. -/
theorem layer_root_right_defect (hΓ : 0 < Γ) (hr : 1 ≤ r) :
    0 ≤ r - layerRoot Γ r ∧ r - layerRoot Γ r ≤ Γ * Real.log r := by
  have hu := (layer_root_right_bounds hΓ hr).2
  refine ⟨sub_nonneg.mpr hu, ?_⟩
  have heq := layer_root_add_mul_log (r := r) hΓ
  have hlog := mul_le_mul_of_nonneg_left (Real.log_le_log (layer_root_pos hΓ) hu) hΓ.le
  linarith only [heq, hlog]

/-- The deficit of the radial slope on the right is nonnegative and at most inverse linear. -/
theorem deriv_layer_root_right_defect (hΓ : 0 < Γ) (hr : 1 ≤ r) :
    0 ≤ 1 - deriv (layerRoot Γ) r ∧
      1 - deriv (layerRoot Γ) r ≤ Γ * (1 + Γ) / r := by
  have hden := add_pos hΓ (layer_root_pos (r := r) hΓ)
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hΓ₁ := add_pos zero_lt_one hΓ
  have h := (div_le_iff₀ hΓ₁).1 (layer_root_right_bounds hΓ hr).1
  rw [deriv_layer_root hΓ, show 1 - layerRoot Γ r / (Γ + layerRoot Γ r) =
    Γ / (Γ + layerRoot Γ r) by field_simp [hden.ne']; ring]
  refine ⟨(div_pos hΓ hden).le, (div_le_div_iff₀ hden hr₀).2 ?_⟩
  calc
    Γ * r ≤ Γ * (layerRoot Γ r * (1 + Γ)) := mul_le_mul_of_nonneg_left h hΓ.le
    _ ≤ Γ * ((Γ + layerRoot Γ r) * (1 + Γ)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hΓ.le) hΓ₁.le) hΓ.le
    _ = _ := by ring

/-- The layer root vanishes at the inward end. -/
theorem tendsto_layer_root_atBot (hΓ : 0 < Γ) :
    Tendsto (layerRoot Γ) atBot (𝓝 0) := by
  apply squeeze_zero (fun _ ↦ (layer_root_pos hΓ).le) (fun _ ↦ layer_root_le_exp hΓ)
  apply Real.tendsto_exp_atBot.comp
  exact tendsto_id.atBot_div_const hΓ

/-- The closed form of the paper's inward-normalized primitive. -/
@[expose] noncomputable def layerPrimitive (Γ r : ℝ) : ℝ :=
  layerRoot Γ r ^ 2 / 4 + Γ * layerRoot Γ r / 2

/-- The radial derivative of the closed form is half the layer root. -/
theorem hasDerivAt_layer_primitive (hΓ : 0 < Γ) :
    HasDerivAt (layerPrimitive Γ) (layerRoot Γ r / 2) r := by
  have hd := hasDerivAt_layer_root (r := r) hΓ
  have hp := ((hd.pow 2).div_const 4).add ((hd.const_mul Γ).div_const 2)
  apply hp.congr_deriv
  have hden := (add_pos hΓ (layer_root_pos (r := r) hΓ)).ne'
  field_simp [hden]
  ring

/-- The polynomial primitive has zero limit at the inward end. -/
theorem tendsto_layer_primitive_atBot (hΓ : 0 < Γ) :
    Tendsto (layerPrimitive Γ) atBot (𝓝 0) := by
  have hu := tendsto_layer_root_atBot hΓ
  change Tendsto (fun x ↦ layerRoot Γ x ^ 2 / 4 + Γ * layerRoot Γ x / 2) atBot (𝓝 0)
  simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, mul_zero, add_zero]
    using ((hu.pow 2).div_const 4).add ((hu.const_mul Γ).div_const 2)

/-- Half the layer root is integrable on each left half-line. -/
theorem integrableOn_half_layer_root (hΓ : 0 < Γ) :
    IntegrableOn (fun x ↦ layerRoot Γ x / 2) (Iic r) := by
  have hc : Continuous (fun x ↦ layerRoot Γ x / 2) :=
    continuous_iff_continuousAt.2 fun x ↦ ((hasDerivAt_layer_root (r := x) hΓ).div_const 2).continuousAt
  refine integrableOn_Iic_of_intervalIntegral_norm_bounded (layerPrimitive Γ r) r
    (fun x ↦ hc.integrableOn_Ioc (a := x) (b := r)) (tendsto_id (x := atBot)) ?_
  have hnorm : ∀ x : ℝ, ‖layerRoot Γ x / 2‖ = layerRoot Γ x / 2 :=
    fun x ↦ Real.norm_of_nonneg (div_nonneg (layer_root_pos hΓ).le zero_le_two)
  filter_upwards with x
  change (∫ t in x..r, ‖layerRoot Γ t / 2‖) ≤ layerPrimitive Γ r
  simp_rw [hnorm]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_layer_primitive (r := t) hΓ) (hc.intervalIntegrable x r)]
  have hu := (layer_root_pos (r := x) hΓ).le
  exact sub_le_self _ (by unfold layerPrimitive; positivity)

/-- The primitive equals the integral of half the root from minus infinity. -/
theorem integral_half_layer_root_Iic (hΓ : 0 < Γ) :
    (∫ x in Iic r, layerRoot Γ x / 2) = layerPrimitive Γ r := by
  rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun x _ ↦ hasDerivAt_layer_primitive (r := x) hΓ)
    (integrableOn_half_layer_root hΓ) (tendsto_layer_primitive_atBot hΓ), sub_zero]

/-- The paper's normalization takes half the integral of the root from minus infinity. -/
theorem layer_primitive_eq_half_integral (hΓ : 0 < Γ) :
    layerPrimitive Γ r = (1 / 2) * ∫ x in Iic r, layerRoot Γ x := by
  rw [← integral_half_layer_root_Iic hΓ]
  simp only [div_eq_mul_inv, integral_mul_const, one_mul]
  exact mul_comm _ _

end NLW
