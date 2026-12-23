module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import NLW.Scalar.BackwardEnergy
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Energy of a transported first-order wave system

The test domain carries a norm in which the spatial form is continuous. The
transport and stiffness act on that domain as linear maps, which may be
unbounded in the ambient Hilbert norm.
-/

public section

open scoped InnerProductSpace
open Set MeasureTheory

namespace NLW

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Spatial data for a wave system on a dense test domain, including the
integration-by-parts identity relating stiffness to the spatial form. -/
structure WaveEnergySystem (V H : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  inclusion : V →L[ℝ] H
  inclusion_injective : Function.Injective inclusion
  inclusion_dense : DenseRange inclusion
  form : ℝ → V →L[ℝ] V →L[ℝ] ℝ
  transport : ℝ → V →ₗ[ℝ] V
  stiffness : ℝ → V →ₗ[ℝ] H
  damping : ℝ
  symmetric : ∀ s x y, form s x y = form s y x
  nonneg : ∀ s x, 0 ≤ form s x x
  skew : ∀ s x y,
    ⟪inclusion x, inclusion (transport s y)⟫_ℝ +
      ⟪inclusion (transport s x), inclusion y⟫_ℝ = 0
  stiffness_pairing : ∀ s x y, ⟪inclusion y, stiffness s x⟫_ℝ = form s x y

namespace WaveEnergySystem

variable (W : WaveEnergySystem V H)

/-- The squared wave energy, including the zeroth-order norm of the first field. -/
@[expose] def squaredEnergy (s : ℝ) (x : V) (v : H) : ℝ :=
  ‖W.inclusion x‖ ^ 2 + W.form s x x + ‖v‖ ^ 2

/-- The nonnegative wave energy. -/
@[expose] noncomputable def energy (s : ℝ) (x : V) (v : H) : ℝ :=
  Real.sqrt (W.squaredEnergy s x v)

/-- The form commutator for transport, written as a sum in the two slots. -/
@[expose] def formCommutator (s : ℝ) (x y : V) : ℝ :=
  W.form s (W.transport s x) y + W.form s x (W.transport s y)

/-- The square of the wave energy is the sum of its three squared-energy terms. -/
theorem energy_sq (s : ℝ) (x : V) (v : H) :
    W.energy s x v ^ 2 = W.squaredEnergy s x v :=
  Real.sq_sqrt (add_nonneg (add_nonneg (sq_nonneg _) (W.nonneg s x)) (sq_nonneg _))

/-- Ellipticity controls the test-domain norm, and the kinetic energy controls
the ambient norm of the second field. -/
theorem norm_le_energy {s : ℝ} {x : V} {v : H} {c : ℝ} (hc : 0 ≤ c)
    (hEll : ‖x‖ ^ 2 ≤ c ^ 2 * (‖W.inclusion x‖ ^ 2 + W.form s x x)) :
    ‖x‖ ≤ c * W.energy s x v ∧ ‖W.inclusion x‖ ≤ W.energy s x v ∧
      ‖v‖ ≤ W.energy s x v := by
  have he := W.energy_sq s x v
  have hfirst : ‖W.inclusion x‖ ^ 2 ≤ W.energy s x v ^ 2 := by
    rw [he, squaredEnergy]
    linarith only [W.nonneg s x, sq_nonneg ‖v‖]
  have hsecond : ‖v‖ ^ 2 ≤ W.energy s x v ^ 2 := by
    rw [he, squaredEnergy]
    linarith only [W.nonneg s x, sq_nonneg ‖W.inclusion x‖]
  have htest : ‖x‖ ^ 2 ≤ (c * W.energy s x v) ^ 2 := by
    rw [mul_pow, he, squaredEnergy]
    exact hEll.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (sq_nonneg ‖v‖)) (sq_nonneg c))
  have hE : 0 ≤ W.energy s x v := Real.sqrt_nonneg _
  exact ⟨le_of_pow_le_pow_left₀ (by decide) (mul_nonneg hc hE) htest,
    le_of_pow_le_pow_left₀ (by decide) hE hfirst, le_of_pow_le_pow_left₀ (by decide) hE hsecond⟩

/-- Differentiate the squared energy from the two first-order equations.
The stiffness pairing cancels the spatial-form pairing with the second field.
Skew transport cancels in both ambient norm terms. -/
theorem hasDerivAt_squaredEnergy {s : ℝ} {Z₁ Z₂ : ℝ → V}
    {X : V} {Y : H} {A' : V →L[ℝ] V →L[ℝ] ℝ} {r₁ : V} {r₂ f : H}
    (hA : HasDerivAt W.form A' s) (h₁ : HasDerivAt Z₁ X s)
    (h₂ : HasDerivAt (fun t ↦ W.inclusion (Z₂ t)) Y s)
    (eq₁ : X = Z₂ s - W.transport s (Z₁ s) + W.damping • Z₁ s + r₁)
    (eq₂ : Y = -W.stiffness s (Z₁ s) - W.inclusion (W.transport s (Z₂ s)) +
      W.damping • W.inclusion (Z₂ s) + r₂ + f) :
    HasDerivAt (fun t ↦ W.squaredEnergy t (Z₁ t) (W.inclusion (Z₂ t)))
      (A' (Z₁ s) (Z₁ s) - W.formCommutator s (Z₁ s) (Z₁ s) +
        2 * W.damping * W.squaredEnergy s (Z₁ s) (W.inclusion (Z₂ s)) +
        2 * ⟪W.inclusion (Z₁ s), W.inclusion (Z₂ s)⟫_ℝ +
        2 * (⟪W.inclusion (Z₁ s), W.inclusion r₁⟫_ℝ + W.form s (Z₁ s) r₁) +
        2 * ⟪W.inclusion (Z₂ s), r₂⟫_ℝ + 2 * ⟪W.inclusion (Z₂ s), f⟫_ℝ) s := by
  have h₁H := (hasDerivAt_const s W.inclusion).clm_apply h₁
  have h₁H' : HasDerivAt (fun t ↦ W.inclusion (Z₁ t)) (W.inclusion X) s := by
    simpa using h₁H
  have hform := (hA.clm_apply h₁).clm_apply h₁
  have htotal := (h₁H'.norm_sq.add hform).add h₂.norm_sq
  have hskew (x : V) : ⟪W.inclusion x, W.inclusion (W.transport s x)⟫_ℝ = 0 := by
    have h := W.skew s x x
    rw [real_inner_comm (W.inclusion x) (W.inclusion (W.transport s x))] at h
    linarith only [h]
  convert htotal using 1 <;> try rfl
  rw [eq₁, eq₂]
  simp only [squaredEnergy, formCommutator, IsAddApply.add_apply,
    map_add, map_sub, map_smul,
    IsSubApply.sub_apply, IsSMulApply.smul_apply, smul_eq_mul,
    inner_add_right, inner_sub_right, inner_neg_right, real_inner_smul_right,
    hskew, real_inner_self_eq_norm_sq, W.stiffness_pairing,
    W.symmetric s (Z₂ s) (Z₁ s), W.symmetric s r₁ (Z₁ s)]
  ring

/-- A uniform growth rate from ellipticity, the form and its coefficient
derivative, the transport commutator, and the two error bounds. The
ellipticity scale is `c`, with `‖x‖ ^ 2 ≤ c ^ 2 * (‖inclusion x‖ ^ 2 + form s x x)`. -/
@[expose] noncomputable def growthRate (c Λ L K R₁ R₂ : ℝ) : ℝ :=
  |W.damping| + 1 + (L + K) * c ^ 2 / 2 +
    (c + 1) * ((‖W.inclusion‖ + Λ * c) * R₁ + R₂)

private theorem abs_add_le_of_bounds {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x + y| ≤ a + b :=
  (abs_add_le x y).trans (add_le_add hx hy)

private theorem abs_twice_le {x a : ℝ} (h : |x| ≤ a) : |2 * x| ≤ 2 * a := by
  rw [abs_mul, abs_of_nonneg two_pos.le]
  exact mul_le_mul_of_nonneg_left h two_pos.le

/-- The two equations imply the squared-energy differential inequality with
individual first-field and second-field errors and the ambient source norm. -/
theorem exists_hasDerivAt_squaredEnergy_abs_le {s : ℝ} {Z₁ Z₂ : ℝ → V}
    {X : V} {Y : H} {A' : V →L[ℝ] V →L[ℝ] ℝ} {r₁ : V} {r₂ f : H}
    {c Λ L K R₁ R₂ : ℝ} (hc : 0 ≤ c)
    (hEll : ∀ x, ‖x‖ ^ 2 ≤ c ^ 2 * (‖W.inclusion x‖ ^ 2 + W.form s x x))
    (hΛ : ‖W.form s‖ ≤ Λ) (hL : ‖A'‖ ≤ L)
    (hK₀ : 0 ≤ K) (hK : ∀ x y, |W.formCommutator s x y| ≤ K * ‖x‖ * ‖y‖)
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hr₁ : ‖r₁‖ ≤ R₁ * (‖Z₁ s‖ + ‖W.inclusion (Z₂ s)‖))
    (hr₂ : ‖r₂‖ ≤ R₂ * (‖Z₁ s‖ + ‖W.inclusion (Z₂ s)‖))
    (hA : HasDerivAt W.form A' s) (h₁ : HasDerivAt Z₁ X s)
    (h₂ : HasDerivAt (fun t ↦ W.inclusion (Z₂ t)) Y s)
    (eq₁ : X = Z₂ s - W.transport s (Z₁ s) + W.damping • Z₁ s + r₁)
    (eq₂ : Y = -W.stiffness s (Z₁ s) - W.inclusion (W.transport s (Z₂ s)) +
      W.damping • W.inclusion (Z₂ s) + r₂ + f) :
    ∃ d, HasDerivAt (fun t ↦ W.squaredEnergy t (Z₁ t) (W.inclusion (Z₂ t))) d s ∧
      |d| ≤ 2 * W.energy s (Z₁ s) (W.inclusion (Z₂ s)) *
        (W.growthRate c Λ L K R₁ R₂ * W.energy s (Z₁ s) (W.inclusion (Z₂ s)) + ‖f‖) := by
  let x := Z₁ s
  let v := W.inclusion (Z₂ s)
  let e := W.energy s x v
  have he : 0 ≤ e := Real.sqrt_nonneg _
  have heq : W.squaredEnergy s x v = e ^ 2 := (W.energy_sq s x v).symm
  obtain ⟨hx, hi, hv⟩ := W.norm_le_energy (v := v) hc (hEll x)
  have hΛ₀ := (W.form s).opNorm_nonneg.trans hΛ
  have hL₀ := A'.opNorm_nonneg.trans hL
  have hquad : ‖x‖ ^ 2 ≤ (c * e) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc he)).2 hx
  have hLC : |A' x x - W.formCommutator s x x| ≤ (L + K) * c ^ 2 * e ^ 2 := by
    have hpart := A'.le_opNorm₂ x x
    rw [Real.norm_eq_abs] at hpart
    have hAxx : |A' x x| ≤ L * ‖x‖ * ‖x‖ :=
      hpart.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hL (norm_nonneg _)) (norm_nonneg _))
    have hsum : |A' x x - W.formCommutator s x x| ≤ (L + K) * ‖x‖ ^ 2 := by
      rw [sub_eq_add_neg]
      have hneg : |-(W.formCommutator s x x)| ≤ K * ‖x‖ * ‖x‖ := by
        rw [abs_neg]
        exact hK x x
      convert abs_add_le_of_bounds hAxx hneg using 1; ring
    calc
      _ ≤ (L + K) * ‖x‖ ^ 2 := hsum
      _ ≤ (L + K) * (c * e) ^ 2 :=
        mul_le_mul_of_nonneg_left hquad (add_nonneg hL₀ hK₀)
      _ = _ := by ring
  have hmass : |⟪W.inclusion x, v⟫_ℝ| ≤ e ^ 2 := by
    rw [pow_two]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hi hv (norm_nonneg _) he)
  have hp₁ : |⟪W.inclusion x, W.inclusion r₁⟫_ℝ + W.form s x r₁| ≤
      (‖W.inclusion‖ + Λ * c) * R₁ * (c + 1) * e ^ 2 := by
    have hinner : |⟪W.inclusion x, W.inclusion r₁⟫_ℝ| ≤
        ‖W.inclusion‖ * e * ‖r₁‖ := by
      calc
        _ ≤ ‖W.inclusion x‖ * ‖W.inclusion r₁‖ := abs_real_inner_le_norm _ _
        _ ≤ e * (‖W.inclusion‖ * ‖r₁‖) :=
          mul_le_mul hi (W.inclusion.le_opNorm r₁) (norm_nonneg _) he
        _ = _ := by ring
    have hform : |W.form s x r₁| ≤ Λ * (c * e) * ‖r₁‖ := by
      rw [← Real.norm_eq_abs]
      exact (W.form s).le_of_opNorm₂_le_of_le hΛ hx le_rfl
    have hr : ‖r₁‖ ≤ R₁ * (c * e + e) :=
      hr₁.trans (mul_le_mul_of_nonneg_left (add_le_add hx hv) hR₁)
    calc
      _ ≤ ‖W.inclusion‖ * e * ‖r₁‖ + Λ * (c * e) * ‖r₁‖ :=
        abs_add_le_of_bounds hinner hform
      _ = (‖W.inclusion‖ + Λ * c) * e * ‖r₁‖ := by ring
      _ ≤ (‖W.inclusion‖ + Λ * c) * e * (R₁ * (c * e + e)) :=
        mul_le_mul_of_nonneg_left hr
          (mul_nonneg (add_nonneg (W.inclusion.opNorm_nonneg) (mul_nonneg hΛ₀ hc)) he)
      _ = _ := by ring
  have hp₂ : |⟪v, r₂⟫_ℝ| ≤ R₂ * (c + 1) * e ^ 2 := by
    have hr : ‖r₂‖ ≤ R₂ * (c * e + e) :=
      hr₂.trans (mul_le_mul_of_nonneg_left (add_le_add hx hv) hR₂)
    calc
      _ ≤ ‖v‖ * ‖r₂‖ := abs_real_inner_le_norm _ _
      _ ≤ e * (R₂ * (c * e + e)) := mul_le_mul hv hr (norm_nonneg _) he
      _ = _ := by ring
  have hf : |⟪v, f⟫_ℝ| ≤ e * ‖f‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _))
  have hb : |2 * W.damping * W.squaredEnergy s x v| ≤ 2 * |W.damping| * e ^ 2 := by
    rw [heq, abs_mul, abs_mul, abs_of_nonneg two_pos.le, abs_of_nonneg (sq_nonneg e)]
  refine ⟨_, W.hasDerivAt_squaredEnergy hA h₁ h₂ eq₁ eq₂, ?_⟩
  calc
    _ ≤ (L + K) * c ^ 2 * e ^ 2 + 2 * |W.damping| * e ^ 2 + 2 * e ^ 2 +
        2 * ((‖W.inclusion‖ + Λ * c) * R₁ * (c + 1) * e ^ 2) +
        2 * (R₂ * (c + 1) * e ^ 2) + 2 * (e * ‖f‖) :=
      abs_add_le_of_bounds (abs_add_le_of_bounds (abs_add_le_of_bounds
        (abs_add_le_of_bounds (abs_add_le_of_bounds hLC hb) (abs_twice_le hmass))
        (abs_twice_le hp₁)) (abs_twice_le hp₂)) (abs_twice_le hf)
    _ = _ := by change _ = 2 * e * (_ * e + ‖f‖); unfold growthRate; ring

/-- A solution of the first-order system with zero terminal fields satisfies
the pointwise backward exponential bound. The two equations hold on the open
time interval, with continuous traces at both endpoints. -/
theorem energy_le_backward_integral {a t T : ℝ} {Z₁ Z₂ r₁ : ℝ → V}
    {r₂ f : ℝ → H} {A' : ℝ → V →L[ℝ] V →L[ℝ] ℝ} {c Λ L K R₁ R₂ : ℝ}
    (ht : t ∈ Icc a T) (hc : 0 ≤ c)
    (hEll : ∀ s ∈ Icc a T, ∀ x,
      ‖x‖ ^ 2 ≤ c ^ 2 * (‖W.inclusion x‖ ^ 2 + W.form s x x))
    (hΛ : ∀ s ∈ Ioo a T, ‖W.form s‖ ≤ Λ) (hL : ∀ s ∈ Ioo a T, ‖A' s‖ ≤ L)
    (hK₀ : 0 ≤ K)
    (hK : ∀ s ∈ Ioo a T, ∀ x y, |W.formCommutator s x y| ≤ K * ‖x‖ * ‖y‖)
    (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (hr₁ : ∀ s ∈ Ioo a T, ‖r₁ s‖ ≤ R₁ * (‖Z₁ s‖ + ‖W.inclusion (Z₂ s)‖))
    (hr₂ : ∀ s ∈ Ioo a T, ‖r₂ s‖ ≤ R₂ * (‖Z₁ s‖ + ‖W.inclusion (Z₂ s)‖))
    (hAcont : ContinuousOn W.form (Icc a T)) (h₁cont : ContinuousOn Z₁ (Icc a T))
    (h₂cont : ContinuousOn (fun s ↦ W.inclusion (Z₂ s)) (Icc a T))
    (hA : ∀ s ∈ Ioo a T, HasDerivAt W.form (A' s) s)
    (eq₁ : ∀ s ∈ Ioo a T, HasDerivAt Z₁
      (Z₂ s - W.transport s (Z₁ s) + W.damping • Z₁ s + r₁ s) s)
    (eq₂ : ∀ s ∈ Ioo a T, HasDerivAt (fun u ↦ W.inclusion (Z₂ u))
      (-W.stiffness s (Z₁ s) - W.inclusion (W.transport s (Z₂ s)) +
        W.damping • W.inclusion (Z₂ s) + r₂ s + f s) s)
    (hf : IntervalIntegrable (fun s ↦ ‖f s‖) volume a T)
    (hT₁ : Z₁ T = 0) (hT₂ : Z₂ T = 0) :
    W.energy t (Z₁ t) (W.inclusion (Z₂ t)) ≤
      ∫ s in t..T, Real.exp (W.growthRate c Λ L K R₁ R₂ * (s - t)) * ‖f s‖ := by
  let E (s : ℝ) := W.energy s (Z₁ s) (W.inclusion (Z₂ s))
  let D (s : ℝ) := deriv (fun u ↦ E u ^ 2) s
  have hfirst : ContinuousOn (fun s ↦ W.inclusion (Z₁ s)) (Icc a T) :=
    W.inclusion.continuous.comp_continuousOn h₁cont
  have hE : ContinuousOn E (Icc a T) :=
    Real.continuous_sqrt.comp_continuousOn
      (((hfirst.norm.pow 2).add ((hAcont.clm_apply h₁cont).clm_apply h₁cont)).add
        (h₂cont.norm.pow 2))
  have hT : E T = 0 := by
    simp [E, energy, squaredEnergy, hT₁, hT₂]
  have hD (s : ℝ) (hs : s ∈ Ioo a T) :
      HasDerivAt (fun u ↦ E u ^ 2) (D s) s ∧
        |D s| ≤ 2 * E s * (W.growthRate c Λ L K R₁ R₂ * E s + ‖f s‖) := by
    obtain ⟨d, hd, hb⟩ := W.exists_hasDerivAt_squaredEnergy_abs_le hc
      (hEll s (Ioo_subset_Icc_self hs)) (hΛ s hs) (hL s hs) hK₀ (hK s hs) hR₁ hR₂
      (hr₁ s hs) (hr₂ s hs) (hA s hs) (eq₁ s hs) (eq₂ s hs) rfl rfl
    have hd' : HasDerivAt (fun u ↦ E u ^ 2) d s := by
      simpa only [E, energy_sq] using hd
    have hDd : D s = d := hd'.deriv
    rw [hDd]
    exact ⟨hd', hb⟩
  exact backward_energy_gronwall ht hE (fun _ _ ↦ Real.sqrt_nonneg _)
    (fun _ _ ↦ norm_nonneg _) hf hT (fun s hs ↦ (hD s hs).1)
    (fun s hs ↦ (hD s hs).2)

end WaveEnergySystem
end NLW
