module

public import NLW.Scalar.WaveFormEnergy
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import NLW.Scalar.BackwardEnergy
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic.Ring

/-! # Forced backward wave energy on a form domain

The displacement evolves in the form domain and the velocity in the ambient
inner product space. A separate ambient source enters the backward bound
through its norm, with the two state-dependent remainders in the growth rate.
-/

public section

open Set MeasureTheory
open scoped InnerProductSpace Topology

namespace NLW

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The nonnegative energy associated with the two-domain squared wave energy. -/
@[expose] noncomputable def waveFormEnergy (i : V →L[ℝ] H)
    (A : V →L[ℝ] V →L[ℝ] ℝ) (x : V) (v : H) : ℝ :=
  Real.sqrt (waveFormSquaredEnergy i A x v)

/-- Squaring the energy recovers the quadratic expression when the form is nonnegative
on the displacement. -/
theorem waveFormEnergy_sq {i : V →L[ℝ] H} {A : V →L[ℝ] V →L[ℝ] ℝ} {x : V} {v : H}
    (hA : 0 ≤ A x x) :
    waveFormEnergy i A x v ^ 2 = waveFormSquaredEnergy i A x v :=
  Real.sq_sqrt (add_nonneg (add_nonneg (sq_nonneg _) hA) (sq_nonneg _))

/-- The wave energy is continuous along continuous form, displacement and velocity curves. -/
theorem continuousOn_waveFormEnergy {i : V →L[ℝ] H} {A : ℝ → V →L[ℝ] V →L[ℝ] ℝ}
    {u : ℝ → V} {v : ℝ → H} {S : Set ℝ}
    (hA : ContinuousOn A S) (hu : ContinuousOn u S) (hv : ContinuousOn v S) :
    ContinuousOn (fun s ↦ waveFormEnergy i (A s) (u s) (v s)) S :=
  Real.continuous_sqrt.comp_continuousOn
    ((((i.continuous.comp_continuousOn hu).norm.pow 2).add
      ((hA.clm_apply hu).clm_apply hu)).add (hv.norm.pow 2))

private theorem waveFormEnergy_zero (i : V →L[ℝ] H) (A : V →L[ℝ] V →L[ℝ] ℝ) :
    waveFormEnergy i A 0 0 = 0 := by
  simp only [waveFormEnergy, waveFormSquaredEnergy, map_zero, norm_zero,
    zero_pow two_ne_zero, add_zero, Real.sqrt_zero]

private theorem wave_form_forced_derivative_abs_le {i : V →L[ℝ] H}
    {A : V →L[ℝ] V →L[ℝ] ℝ} {x Tu r : V} {v r₂ g : H} {d c Λ L K R : ℝ}
    (hc : 0 ≤ c) (hL : 0 ≤ L) (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hA : 0 ≤ A x x) (hΛ : ‖A‖ ≤ Λ)
    (hEll : ‖x‖ ^ 2 ≤ c ^ 2 * (‖i x‖ ^ 2 + A x x))
    (hd : |d| ≤ L * ‖x‖ ^ 2) (hcomm : |A x Tu| ≤ K * ‖x‖ ^ 2)
    (hr : ‖r‖ ≤ R * (‖x‖ + ‖v‖)) (hr₂ : ‖r₂‖ ≤ R * (‖x‖ + ‖v‖)) :
    let e := waveFormEnergy i A x v
    |d - 2 * A x Tu + 2 * ⟪i x, v⟫_ℝ +
        2 * (⟪i x, i r⟫_ℝ + A x r) + 2 * ⟪v, r₂ + g⟫_ℝ| ≤
      2 * e * (waveFormGrowthRate i c Λ L K R / 2 * e + ‖g‖) := by
  intro e
  have he : 0 ≤ e := Real.sqrt_nonneg _
  have heq : e ^ 2 = waveFormSquaredEnergy i A x v := waveFormEnergy_sq hA
  have hi : ‖i x‖ ≤ e := by
    apply (sq_le_sq₀ (norm_nonneg _) he).mp
    rw [heq, waveFormSquaredEnergy]
    exact (le_add_of_nonneg_right hA).trans (le_add_of_nonneg_right (sq_nonneg _))
  have hv : ‖v‖ ≤ e := by
    apply (sq_le_sq₀ (norm_nonneg _) he).mp
    rw [heq, waveFormSquaredEnergy]
    exact le_add_of_nonneg_left (add_nonneg (sq_nonneg _) hA)
  have hx_sq : ‖x‖ ^ 2 ≤ (c * e) ^ 2 := by
    rw [mul_pow, heq, waveFormSquaredEnergy]
    exact hEll.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _))
  have hx := (sq_le_sq₀ (norm_nonneg x) (mul_nonneg hc he)).mp hx_sq
  have htime := hd.trans (mul_le_mul_of_nonneg_left hx_sq hL)
  have htransport := hcomm.trans (mul_le_mul_of_nonneg_left hx_sq hK)
  have hmass : |⟪i x, v⟫_ℝ| ≤ e ^ 2 := by
    rw [pow_two]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hi hv (norm_nonneg _) he)
  have hrem := mul_le_mul_of_nonneg_left (add_le_add hx hv) hR
  have hr' := hr.trans hrem
  have hr₂' := hr₂.trans hrem
  have hinner : |⟪i x, i r⟫_ℝ| ≤ e * (‖i‖ * (R * (c * e + e))) :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hi ((i.le_opNorm r).trans (mul_le_mul_of_nonneg_left hr' i.opNorm_nonneg))
        (norm_nonneg _) he)
  have hform : |A x r| ≤ Λ * (c * e) * (R * (c * e + e)) := by
    rw [← Real.norm_eq_abs]
    exact A.le_of_opNorm₂_le_of_le hΛ hx hr'
  have hvel : |⟪v, r₂ + g⟫_ℝ| ≤ e * (R * (c * e + e) + ‖g‖) :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hv ((norm_add_le _ _).trans (add_le_add hr₂' le_rfl)) (norm_nonneg _) he)
  have hadd {p q b₁ b₂ : ℝ} (hp : |p| ≤ b₁) (hq : |q| ≤ b₂) :
      |p + q| ≤ b₁ + b₂ := (abs_add_le _ _).trans (add_le_add hp hq)
  have htwo {p b : ℝ} (hp : |p| ≤ b) : |2 * p| ≤ 2 * b := by
    rw [abs_mul, abs_of_nonneg two_pos.le]
    exact mul_le_mul_of_nonneg_left hp two_pos.le
  have hneg : |-(2 * A x Tu)| ≤ 2 * (K * (c * e) ^ 2) := by
    rw [abs_neg]
    exact htwo htransport
  calc
    _ ≤ L * (c * e) ^ 2 + 2 * (K * (c * e) ^ 2) + 2 * e ^ 2 +
        2 * (e * (‖i‖ * (R * (c * e + e))) + Λ * (c * e) * (R * (c * e + e))) +
        2 * (e * (R * (c * e + e) + ‖g‖)) := by
      rw [sub_eq_add_neg]
      exact hadd (hadd (hadd (hadd htime hneg) (htwo hmass))
        (htwo (hadd hinner hform))) (htwo hvel)
    _ = _ := by rw [waveFormGrowthRate]; ring

section Backward

variable {i : V →L[ℝ] H} {A : ℝ → V →L[ℝ] V →L[ℝ] ℝ}
  {T : ℝ → V →ₗ[ℝ] H} {u w Tu r : ℝ → V} {v m r₂ g : ℝ → H} {d : ℝ → ℝ}
  {a b c Λ L K R : ℝ}
  (hc : 0 ≤ c) (hL : 0 ≤ L) (hK : 0 ≤ K) (hR : 0 ≤ R)
  (hA : ContinuousOn A (Icc a b)) (hu : ContinuousOn u (Icc a b))
  (hv : ContinuousOn v (Icc a b))
  (hnonneg : ∀ s ∈ Icc a b, 0 ≤ A s (u s) (u s))
  (hEll : ∀ s ∈ Icc a b, ‖u s‖ ^ 2 ≤ c ^ 2 * (‖i (u s)‖ ^ 2 + A s (u s) (u s)))
  (hΛ : ∀ s ∈ Ioo a b, ‖A s‖ ≤ Λ)
  (hdir : ∀ s ∈ Ioo a b, HasDerivAt (fun t ↦ A t (u s) (u s)) (d s) s)
  (hd : ∀ s ∈ Ioo a b, |d s| ≤ L * ‖u s‖ ^ 2)
  (hcomm : ∀ s ∈ Ioo a b, |A s (u s) (Tu s)| ≤ K * ‖u s‖ ^ 2)
  (hsymm : ∀ s ∈ Ioo a b, ∀ x y, A s x y = A s y x)
  (hskew : ∀ s ∈ Ioo a b, ∀ x y, ⟪i x, T s y⟫_ℝ + ⟪T s x, i y⟫_ℝ = 0)
  (hw : ∀ s ∈ Ioo a b, v s = i (w s))
  (hTu : ∀ s ∈ Ioo a b, i (Tu s) = T s (u s))
  (hM : ∀ s ∈ Ioo a b, ∀ y, ⟪i y, m s⟫_ℝ = A s (u s) y)
  (hr : ∀ s ∈ Ioo a b, ‖r s‖ ≤ R * (‖u s‖ + ‖v s‖))
  (hr₂ : ∀ s ∈ Ioo a b, ‖r₂ s‖ ≤ R * (‖u s‖ + ‖v s‖))
  (hu' : ∀ s ∈ Ioo a b, HasDerivAt u (w s - Tu s + r s) s)
  (hv' : ∀ s ∈ Ioo a b, HasDerivAt v (-T s (w s) - m s + r₂ s + g s) s)

include hc hL hK hR hA hnonneg hEll hΛ hdir hd hcomm hsymm hskew hw hTu hM hr hr₂ hu' hv'

/-- The forced first-order equations yield the squared-energy derivative and absolute
bound used by backward Gronwall, including at interior zeros of the energy. -/
theorem exists_hasDerivAt_waveFormEnergy_sq_abs_le :
    ∃ D : ℝ → ℝ, ∀ s ∈ Ioo a b,
      HasDerivAt (fun t ↦ waveFormEnergy i (A t) (u t) (v t) ^ 2) (D s) s ∧
      |D s| ≤ 2 * waveFormEnergy i (A s) (u s) (v s) *
        (waveFormGrowthRate i c Λ L K R / 2 * waveFormEnergy i (A s) (u s) (v s) + ‖g s‖) := by
  refine ⟨fun s ↦ d s - 2 * A s (u s) (Tu s) + 2 * ⟪i (u s), v s⟫_ℝ +
    2 * (⟪i (u s), i (r s)⟫_ℝ + A s (u s) (r s)) + 2 * ⟪v s, r₂ s + g s⟫_ℝ, ?_⟩
  intro s hs
  have hs' := Ioo_subset_Icc_self hs
  have hnear := Icc_mem_nhds hs.1 hs.2
  have hAs := (hA s hs').continuousAt hnear
  have hD := hasDerivAt_waveFormSquaredEnergy hAs (hdir s hs) (hsymm s hs)
    (hskew s hs) (hw s hs) (hTu s hs) (hM s hs) (hu' s hs)
    (show HasDerivAt v (-T s (w s) - m s + (r₂ s + g s)) s by
      simpa only [add_assoc] using hv' s hs)
  exact ⟨hD.congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨Icc a b, hnear, fun t ht ↦ waveFormEnergy_sq (hnonneg t ht)⟩),
    wave_form_forced_derivative_abs_le hc hL hK hR (hnonneg s hs') (hΛ s hs) (hEll s hs')
      (hd s hs) (hcomm s hs) (hr s hs) (hr₂ s hs)⟩

include hu hv

/-- With zero terminal displacement and velocity, the energy is bounded by the
backward exponential integral of the norm of the ambient source. -/
theorem waveFormEnergy_le_backward_integral {t : ℝ} (ht : t ∈ Icc a b)
    (hg : IntervalIntegrable (fun s ↦ ‖g s‖) volume a b) (hub : u b = 0) (hvb : v b = 0) :
    waveFormEnergy i (A t) (u t) (v t) ≤
      ∫ s in t..b, Real.exp ((waveFormGrowthRate i c Λ L K R / 2) * (s - t)) * ‖g s‖ := by
  obtain ⟨D, hD⟩ := exists_hasDerivAt_waveFormEnergy_sq_abs_le hc hL hK hR hA hnonneg hEll
    hΛ hdir hd hcomm hsymm hskew hw hTu hM hr hr₂ hu' hv'
  apply backward_energy_gronwall ht (continuousOn_waveFormEnergy hA hu hv)
    (fun _ _ ↦ Real.sqrt_nonneg _) (fun _ _ ↦ norm_nonneg _) hg
    ?_ (fun s hs ↦ (hD s hs).1) (fun s hs ↦ (hD s hs).2)
  rw [hub, hvb, waveFormEnergy_zero]

/-- The zero extensions of the energy and source satisfy the backward estimate
as a half-line integral, with kernel depending only on the time difference. -/
theorem waveFormEnergy_le_backward_integral_zero_extension {t : ℝ} (ht : a ≤ t)
    (hg : IntervalIntegrable (fun s ↦ ‖g s‖) volume a b) (hub : u b = 0) (hvb : v b = 0) :
    (Iic b).indicator (fun s ↦ waveFormEnergy i (A s) (u s) (v s)) t ≤
      ∫ s in Ioi t, Real.exp ((waveFormGrowthRate i c Λ L K R / 2) * (s - t)) *
        (Iic b).indicator (fun s ↦ ‖g s‖) s := by
  obtain ⟨D, hD⟩ := exists_hasDerivAt_waveFormEnergy_sq_abs_le hc hL hK hR hA hnonneg hEll
    hΛ hdir hd hcomm hsymm hskew hw hTu hM hr hr₂ hu' hv'
  apply backward_energy_gronwall_zero_extension ht (continuousOn_waveFormEnergy hA hu hv)
    (fun _ _ ↦ Real.sqrt_nonneg _) (fun _ _ ↦ norm_nonneg _) hg
    ?_ (fun s hs ↦ (hD s hs).1) (fun s hs ↦ (hD s hs).2)
  rw [hub, hvb, waveFormEnergy_zero]

end Backward

end NLW
