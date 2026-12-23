module

public import NLW.Acoustic.BaseFamilyOuterBootChart
public import NLW.Acoustic.BaseFamilyOuterBootContinuity

import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The integrated outgoing energy inequality

Section 4.4, (4.30): for a solution of the differentiated outgoing system on the shrinking chart
disks, the weighted integral of the corrected density satisfies the differential inequality that the
scalar estimates of (4.31) start from.
-/

public section

namespace NLW

open Function MeasureTheory Set
open scoped BigOperators Topology

variable {G J ι : Type*}

/-- Coefficients, fields and sources of the differentiated outgoing system (4.29) on a chart. The
index `ι` runs over the spatial derivatives of a fixed length, `S` is the matrix `I + ε K_l`, `R` is
`c₁⁰ I + Y_l`, and `T` is the full transport vector `X = ∂_Ω / ε + T₁` in the coordinate directions
`J`. Subscripts `s` and prefixes `D` denote evolution and coordinate derivatives. -/
structure BootChart (G J ι : Type*) where
  A : ℝ → G → ℝ
  As : ℝ → G → ℝ
  d : ℝ → G → ℝ
  S : ℝ → G → ι → ι → ℝ
  Ss : ℝ → G → ι → ι → ℝ
  R : ℝ → G → ι → ι → ℝ
  T : ℝ → G → J → ℝ
  dT : ℝ → G → J → ℝ
  dd : ℝ → G → J → ℝ
  DS : ℝ → G → J → ι → ι → ℝ
  W : ℝ → G → ι → ℝ
  Wt : ℝ → G → ι → ℝ
  F : ℝ → G → ι → ℝ
  DW : ℝ → G → J → ι → ℝ
  P : ℝ → G → Fin 2 → ι → ℝ
  Pt : ℝ → G → Fin 2 → ι → ℝ
  H : ℝ → G → Fin 2 → ι → ℝ
  DP : ℝ → G → J → Fin 2 → ι → ℝ

namespace BootChart

variable [Fintype ι] [Fintype J]

/-- The chart data solve (4.29) with `m` scaled radial derivatives. The equations are used only on
the sets `U t`, the shrinking disks. -/
structure IsSolution [TopologicalSpace G] [Add G] (D : BootChart G J ι) (γ : J → ℝ → G)
    (η : J → Fin 2 → ℝ) (ε m a b : ℝ) (U : ℝ → Set G) : Prop where
  cont_A : ContinuousOn (fun z : ℝ × G ↦ D.A z.1 z.2) (Icc a b ×ˢ univ)
  cont_As : ContinuousOn (fun z : ℝ × G ↦ D.As z.1 z.2) (Icc a b ×ˢ univ)
  cont_d : ContinuousOn (fun z : ℝ × G ↦ D.d z.1 z.2) (Icc a b ×ˢ univ)
  cont_S : ContinuousOn (fun z : ℝ × G ↦ D.S z.1 z.2) (Icc a b ×ˢ univ)
  cont_Ss : ContinuousOn (fun z : ℝ × G ↦ D.Ss z.1 z.2) (Icc a b ×ˢ univ)
  cont_T : ContinuousOn (fun z : ℝ × G ↦ D.T z.1 z.2) (Icc a b ×ˢ univ)
  cont_dT : ContinuousOn (fun z : ℝ × G ↦ D.dT z.1 z.2) (Icc a b ×ˢ univ)
  cont_dd : ContinuousOn (fun z : ℝ × G ↦ D.dd z.1 z.2) (Icc a b ×ˢ univ)
  cont_DS : ContinuousOn (fun z : ℝ × G ↦ D.DS z.1 z.2) (Icc a b ×ˢ univ)
  cont_W : ContinuousOn (fun z : ℝ × G ↦ D.W z.1 z.2) (Icc a b ×ˢ univ)
  cont_Wt : ContinuousOn (fun z : ℝ × G ↦ D.Wt z.1 z.2) (Icc a b ×ˢ univ)
  cont_F : ContinuousOn (fun z : ℝ × G ↦ D.F z.1 z.2) (Icc a b ×ˢ univ)
  cont_DW : ContinuousOn (fun z : ℝ × G ↦ D.DW z.1 z.2) (Icc a b ×ˢ univ)
  cont_P : ContinuousOn (fun z : ℝ × G ↦ D.P z.1 z.2) (Icc a b ×ˢ univ)
  cont_Pt : ContinuousOn (fun z : ℝ × G ↦ D.Pt z.1 z.2) (Icc a b ×ˢ univ)
  cont_H : ContinuousOn (fun z : ℝ × G ↦ D.H z.1 z.2) (Icc a b ×ˢ univ)
  cont_DP : ContinuousOn (fun z : ℝ × G ↦ D.DP z.1 z.2) (Icc a b ×ˢ univ)
  symm : ∀ t x i k, D.S t x i k = D.S t x k i
  time_A : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (D.A · x) (D.As t x) t
  time_S : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (D.S · x) (D.Ss t x) t
  time_W : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (D.W · x) (D.Wt t x) t
  time_P : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (D.P · x) (D.Pt t x) t
  space_T : ∀ t ∈ Ioo a b, ∀ j s x,
    HasDerivAt (fun r ↦ D.T t (x + γ j r) j) (D.dT t (x + γ j s) j) s
  space_d : ∀ t ∈ Ioo a b, ∀ j s x,
    HasDerivAt (fun r ↦ D.d t (x + γ j r)) (D.dd t (x + γ j s) j) s
  space_S : ∀ t ∈ Ioo a b, ∀ j s x,
    HasDerivAt (fun r ↦ D.S t (x + γ j r)) (D.DS t (x + γ j s) j) s
  space_W : ∀ t ∈ Ioo a b, ∀ j s x,
    HasDerivAt (fun r ↦ D.W t (x + γ j r)) (D.DW t (x + γ j s) j) s
  space_P : ∀ t ∈ Ioo a b, ∀ j s x,
    HasDerivAt (fun r ↦ D.P t (x + γ j r)) (D.DP t (x + γ j s) j) s
  eq_velocity : ∀ t ∈ Ioo a b, ∀ x ∈ U t, ∀ i,
    D.A t x * D.Wt t x i + ∑ j, D.T t x j * D.DW t x j i +
      D.d t x / (2 * ε) * ∑ j, ∑ v, η j v * D.DP t x j v i +
      (m * D.As t x * D.W t x i + ∑ k, D.R t x i k * D.W t x k) = D.F t x i
  eq_gradient : ∀ t ∈ Ioo a b, ∀ x ∈ U t, ∀ v i,
    D.Pt t x v i + D.d t x / (2 * ε) * ∑ j, η j v * D.DW t x j i = D.H t x v i

/-- The coefficient bounds of (4.20) on the disks. All constants are independent of `ε` and `R₀`;
the only small quantity required is the corrected reaction form, which the mean-zero choice of `K_l`
makes `O(ε)`. -/
structure Bounds (D : BootChart G J ι) (ε c a b : ℝ) (U : ℝ → Set G) : Prop where
  mass : ∀ t ∈ Icc a b, ∀ x ∈ U t, t / 2 ≤ D.A t x ∧ D.A t x ≤ 2 * t
  form : ∀ t ∈ Icc a b, ∀ x ∈ U t, ∀ u : ι → ℝ, (∑ i, u i ^ 2) / 2 ≤ bootForm (D.S t x) u u ∧
    bootForm (D.S t x) u u ≤ 2 * ∑ i, u i ^ 2
  entry : ∀ t ∈ Ioo a b, ∀ x ∈ U t, ∀ i k, |D.S t x i k| ≤ c ∧ |D.Ss t x i k| ≤ c
  speed : ∀ t ∈ Ioo a b, ∀ x ∈ U t, ∀ j, |D.dd t x j / ε| ≤ c
  cross : ∀ t ∈ Ioo a b, ∀ x ∈ U t, ∀ j i k, |D.d t x / ε * D.DS t x j i k| ≤ c
  reaction : ∀ t ∈ Ioo a b, ∀ x ∈ U t, bootReactionForm (D.T t x) (D.dT t x) (D.S t x)
    (D.DS t x) (D.R t x) (D.W t x) ≤ c * ε * bootLen (D.W t x) ^ 2

/-- A localization weight of the chart, with its coordinate derivatives. The weights `exp (-|y -
y_*|)` depend only on the slow variables, whose components in `T` are `O(ε)` and in `ε ∇_ω` carry
the factor `ε`. -/
structure IsWeight [TopologicalSpace G] [Add G] (D : BootChart G J ι) (γ : J → ℝ → G)
    (η : J → Fin 2 → ℝ) (ε c a b : ℝ) (U : ℝ → Set G) (ρ : G → ℝ) (ρx : J → G → ℝ) : Prop where
  cont : Continuous ρ
  cont_deriv : ∀ j, Continuous (ρx j)
  nonneg : ∀ x, 0 ≤ ρ x
  deriv : ∀ j s x, HasDerivAt (fun r ↦ ρ (x + γ j r)) (ρx j (x + γ j s)) s
  transport : ∀ t ∈ Ioo a b, ∀ x ∈ U t, ∀ j, |ρx j x * D.T t x j| ≤ c * ε * ρ x
  gradient : ∀ t ∈ Ioo a b, ∀ x ∈ U t, ∀ j v, |ρx j x * (D.d t x / ε * η j v)| ≤ c * ρ x

end BootChart

section Integral

variable [TopologicalSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- The localized integral over a chart disk with a smooth inward cutoff. -/
@[expose] noncomputable def bootIntegral (μ : Measure G) (n : ℕ) (H : ℝ → ℝ) (height ρ : G → ℝ)
    (t : ℝ) (φ : G → ℝ) : ℝ := ∫ x, bootCutoff n H height t x * (ρ x * φ x) ∂μ

variable {μ : Measure G} [IsFiniteMeasureOnCompacts μ] {n : ℕ} {H : ℝ → ℝ} {height ρ : G → ℝ}
  {t : ℝ} {K : Set G}

theorem bootIntegral_integrable (hh : Continuous height) (hρ : Continuous ρ) (hK : IsCompact K)
    (hKH : ∀ x ∉ K, height x ≤ H t) {φ : G → ℝ} (hφ : Continuous φ) :
    Integrable (fun x ↦ bootCutoff n H height t x * (ρ x * φ x)) μ := by
  have hχ : Continuous (bootCutoff n H height t) :=
    Real.smoothTransition.continuous.comp (continuous_const.mul (hh.sub continuous_const))
  exact (hχ.mul (hρ.mul hφ)).integrable_of_hasCompactSupport (HasCompactSupport.intro hK
    fun x hx ↦ mul_eq_zero_of_left (bootCutoff_eq_zero n (hKH x hx)) _)

omit [IsFiniteMeasureOnCompacts μ] [T2Space G] [TopologicalSpace G] [BorelSpace G] in
theorem bootIntegral_nonneg (hρ₀ : ∀ x, 0 ≤ ρ x) {φ : G → ℝ} (hφ : ∀ x, 0 ≤ φ x) :
    0 ≤ bootIntegral μ n H height ρ t φ :=
  integral_nonneg fun x ↦ mul_nonneg (bootCutoff_mem n H height t x).1
    (mul_nonneg (hρ₀ x) (hφ x))

theorem bootIntegral_add (hh : Continuous height) (hρ : Continuous ρ) (hK : IsCompact K)
    (hKH : ∀ x ∉ K, height x ≤ H t) {φ ψ : G → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ) :
    bootIntegral μ n H height ρ t (fun x ↦ φ x + ψ x) =
      bootIntegral μ n H height ρ t φ + bootIntegral μ n H height ρ t ψ := by
  unfold bootIntegral
  rw [← integral_add (bootIntegral_integrable hh hρ hK hKH hφ)
    (bootIntegral_integrable hh hρ hK hKH hψ)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)

omit [IsFiniteMeasureOnCompacts μ] [T2Space G] [TopologicalSpace G] [BorelSpace G] in
theorem bootIntegral_const_mul (r : ℝ) (φ : G → ℝ) :
    bootIntegral μ n H height ρ t (fun x ↦ r * φ x) = r * bootIntegral μ n H height ρ t φ := by
  unfold bootIntegral
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)

/-- An inequality inside the disk integrates against the localized weight. -/
theorem bootIntegral_mono (hh : Continuous height) (hρ : Continuous ρ) (hρ₀ : ∀ x, 0 ≤ ρ x)
    (hK : IsCompact K) (hKH : ∀ x ∉ K, height x ≤ H t) {φ ψ : G → ℝ} (hφ : Continuous φ)
    (hψ : Continuous ψ) (h : ∀ x, H t < height x → φ x ≤ ψ x) :
    bootIntegral μ n H height ρ t φ ≤ bootIntegral μ n H height ρ t ψ := by
  apply integral_mono (bootIntegral_integrable hh hρ hK hKH hφ)
    (bootIntegral_integrable hh hρ hK hKH hψ)
  intro x
  by_cases hx : H t < height x
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h x hx) (hρ₀ x))
      (bootCutoff_mem n H height t x).1
  · simp only [bootCutoff_eq_zero n (not_lt.mp hx), zero_mul, le_refl]

/-- Cauchy--Schwarz for the localized integral. -/
theorem bootIntegral_mul_le (hh : Continuous height) (hρ : Continuous ρ) (hρ₀ : ∀ x, 0 ≤ ρ x)
    (hK : IsCompact K) (hKH : ∀ x ∉ K, height x ≤ H t) {u v : G → ℝ} (hu : Continuous u)
    (hv : Continuous v) :
    bootIntegral μ n H height ρ t (fun x ↦ u x * v x) ≤
      √(bootIntegral μ n H height ρ t fun x ↦ u x ^ 2) *
        √(bootIntegral μ n H height ρ t fun x ↦ v x ^ 2) := by
  set a := bootIntegral μ n H height ρ t fun x ↦ u x ^ 2
  set b := bootIntegral μ n H height ρ t fun x ↦ u x * v x
  set c := bootIntegral μ n H height ρ t fun x ↦ v x ^ 2
  have ha : 0 ≤ a := bootIntegral_nonneg hρ₀ fun x ↦ sq_nonneg _
  have hq (r : ℝ) : 0 ≤ a * (r * r) + (-2 * b) * r + c := by
    have h : 0 ≤ bootIntegral μ n H height ρ t fun x ↦ (r * u x - v x) ^ 2 :=
      bootIntegral_nonneg hρ₀ fun x ↦ sq_nonneg _
    have e : (fun x ↦ (r * u x - v x) ^ 2) =
        fun x ↦ (r * r) * u x ^ 2 + ((-2 * r) * (u x * v x) + v x ^ 2) := by
      funext x
      ring
    rw [e, bootIntegral_add hh hρ hK hKH (by fun_prop) (by fun_prop),
      bootIntegral_add hh hρ hK hKH (by fun_prop) (by fun_prop),
      bootIntegral_const_mul, bootIntegral_const_mul] at h
    change 0 ≤ r * r * a + (-2 * r * b + c) at h
    linarith only [h]
  have hdisc := discrim_le_zero hq
  unfold discrim at hdisc
  rw [← Real.sqrt_mul ha]
  exact Real.le_sqrt_of_sq_le (by linarith only [hdisc])

end Integral

section Energy

variable [Fintype ι] [Fintype J]
variable [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]

/-- The localized `L²` norm of a differentiated velocity. -/
@[expose] noncomputable def bootNorm (μ : Measure G) (n : ℕ) (H : ℝ → ℝ) (height ρ : G → ℝ)
    (t : ℝ) (u : G → ι → ℝ) : ℝ :=
  √(bootIntegral μ n H height ρ t fun x ↦ bootLen (u x) ^ 2)

/-- The localized `L²` norm of a differentiated gradient. -/
@[expose] noncomputable def bootNorm₂ (μ : Measure G) (n : ℕ) (H : ℝ → ℝ) (height ρ : G → ℝ)
    (t : ℝ) (u : G → Fin 2 → ι → ℝ) : ℝ :=
  √(bootIntegral μ n H height ρ t fun x ↦ bootLen₂ (u x) ^ 2)

/-- The corrected energy of (4.30), localized to the cutoff disk. -/
@[expose] noncomputable def BootChart.energy (D : BootChart G J ι) (μ : Measure G) (n : ℕ)
    (H : ℝ → ℝ) (height ρ : G → ℝ) (t : ℝ) : ℝ :=
  bootIntegral μ n H height ρ t fun x ↦ bootDensity (D.A t x) (D.S t x) (D.W t x) (D.P t x)

omit [AddCommGroup G] [IsTopologicalAddGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private theorem slice_continuous {E : Type*} [TopologicalSpace E] {f : ℝ → G → E} {a b t : ℝ}
    (hf : ContinuousOn (fun z : ℝ × G ↦ f z.1 z.2) (Icc a b ×ˢ univ)) (ht : t ∈ Icc a b) :
    Continuous (f t) :=
  continuousOn_univ.mp (hf.comp (continuous_const.prodMk continuous_id).continuousOn
    fun _ _ ↦ ⟨ht, mem_univ _⟩)

omit [AddCommGroup G] [IsTopologicalAddGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private theorem at_ {E : Type*} [TopologicalSpace E] {f : ℝ → G → E} {a b : ℝ}
    (hf : ContinuousOn (fun z : ℝ × G ↦ f z.1 z.2) (Icc a b ×ˢ univ)) (s : ℝ)
    (hs : s ∈ Ioo a b) : ContinuousOn (f s) univ :=
  (slice_continuous hf (Ioo_subset_Icc_self hs)).continuousOn

omit [AddCommGroup G] [IsTopologicalAddGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private theorem comp_ {E I : Type*} [TopologicalSpace E] {f : G → I → E}
    (hf : ContinuousOn f univ) (i : I) : ContinuousOn (fun x ↦ f x i) univ :=
  (continuous_apply i).comp_continuousOn hf

/-- Section 4.4, (4.30): the differential inequality of the corrected energy for an actual solution
of the differentiated outgoing system on the shrinking disks. The disk boundary moves at least at
the reach speed of (4.22). The constant depends only on the coefficient bound, the number of
differentiated fields and the number of coordinate directions; neither the disk, the weight center
nor the cutoff enters. -/
theorem BootChart.IsSolution.exists_energy_deriv_le {D : BootChart G J ι} {μ : Measure G}
    [IsFiniteMeasureOnCompacts μ] [μ.IsAddLeftInvariant] {γ : J → ℝ → G} {η : J → Fin 2 → ℝ}
    {ε m a b c C κ : ℝ} (hγ : ∀ j, Continuous (γ j)) (hγ₀ : ∀ j, γ j 0 = 0)
    (hε : 0 < ε) (ha : 0 < a) (hc : 0 ≤ c) (hη : ∀ j v, |η j v| ≤ c)
    (hC : 4 ≤ C) (hCκ : 3 * κ ≤ C)
    {H H' : ℝ → ℝ} (hHd : ∀ t ∈ Icc a b, HasDerivAt H (H' t) t) (hHc : ContinuousOn H' (Icc a b))
    (hreach : ∀ t ∈ Ioo a b, outgoingReachSpeed C ε t ≤ H' t)
    {height : G → ℝ} (hh : Continuous height) {hx : J → G → ℝ} (hhx : ∀ j, Continuous (hx j))
    (hflow : ∀ j s x, HasDerivAt (fun r ↦ height (x + γ j r)) (hx j (x + γ j s)) s)
    {K : Set G} (hK : IsCompact K) (hKH : ∀ t ∈ Icc a b, ∀ x ∉ K, height x ≤ H t)
    (hsol : D.IsSolution γ η ε m a b fun t ↦ {x | H t < height x})
    (hbd : D.Bounds ε c a b fun t ↦ {x | H t < height x})
    (hnormal : ∀ t ∈ Ioo a b, ∀ x, H t < height x →
      ∑ j, hx j x * D.T t x j ≤ κ * ε ∧
        ∑ v, (∑ j, hx j x * (D.d t x / ε * η j v)) ^ 2 ≤ 4)
    {ρ : G → ℝ} {ρx : J → G → ℝ}
    (hρ : D.IsWeight γ η ε c a b (fun t ↦ {x | H t < height x}) ρ ρx)
    (n : ℕ) {t : ℝ} (ht : t ∈ Ioo a b) :
    let w := bootNorm μ n H height ρ t (D.W t)
    let p := bootNorm₂ μ n H height ρ t (D.P t)
    ∃ E' : ℝ, HasDerivAt (D.energy μ n H height ρ) E' t ∧
      E' ≤ (1 - 2 * m) * (bootIntegral μ n H height ρ t fun x ↦
          D.As t x * bootForm (D.S t x) (D.W t x) (D.W t x)) +
        bootBulkConstant (Fintype.card ι) (Fintype.card J) c *
          (t * w ^ 2 + p ^ 2 + w * p + ε * w ^ 2 +
            w * bootNorm μ n H height ρ t (D.F t) + p * bootNorm₂ μ n H height ρ t (D.H t)) := by
  intro w p
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨cA, cAs, cd, cS, cSs, cT, cdT, cdd, cDS, cW, cWt, cF, cDW, cP, cPt, cH, cDP, hsym,
    tA, tS, tW, tP, sT, sd, sS, sW, sP, e₁, e₂⟩ := hsol
  let Cb := bootBulkConstant (Fintype.card ι) (Fintype.card J) c
  let Φ (s : ℝ) (x : G) : ℝ :=
    s * bootLen (D.W s x) ^ 2 + bootLen₂ (D.P s x) ^ 2 + bootLen (D.W s x) * bootLen₂ (D.P s x) +
      ε * bootLen (D.W s x) ^ 2 + bootLen (D.W s x) * bootLen (D.F s x) +
      bootLen₂ (D.P s x) * bootLen₂ (D.H s x)
  let Q (s : ℝ) (x : G) : ℝ := D.As s x * bootForm (D.S s x) (D.W s x) (D.W s x)
  have hρc : ContinuousOn (fun z : ℝ × G ↦ ρ z.2) (Icc a b ×ˢ univ) :=
    (hρ.cont.comp continuous_snd).continuousOn
  have hdens : ContinuousOn (fun z : ℝ × G ↦
      bootDensity (D.A z.1 z.2) (D.S z.1 z.2) (D.W z.1 z.2) (D.P z.1 z.2)) (Icc a b ×ˢ univ) :=
    continuousOn_bootDensity cA cS cW cP
  have htimeC : ContinuousOn (fun z : ℝ × G ↦ bootDensityTime (D.A z.1 z.2) (D.As z.1 z.2)
      (D.S z.1 z.2) (D.Ss z.1 z.2) (D.W z.1 z.2) (D.Wt z.1 z.2) (D.P z.1 z.2) (D.Pt z.1 z.2))
      (Icc a b ×ˢ univ) :=
    continuousOn_bootDensityTime cA cAs cS cSs cW cWt cP cPt
  have hfluxC (s : ℝ) (hs : s ∈ Ioo a b) (j : J) : ContinuousOn (fun x ↦
      bootFlux ε (D.T s x j) (D.d s x) (η j) (D.S s x) (D.W s x) (D.P s x)) univ :=
    continuousOn_bootFlux (comp_ (at_ cT s hs) j) (at_ cd s hs) (at_ cS s hs) (at_ cW s hs)
      (at_ cP s hs)
  have hfluxSC (s : ℝ) (hs : s ∈ Ioo a b) (j : J) : ContinuousOn (fun x ↦
      bootFluxSpace ε (D.T s x j) (D.dT s x j) (D.d s x) (D.dd s x j) (η j) (D.S s x)
        (D.DS s x j) (D.W s x) (D.DW s x j) (D.P s x) (D.DP s x j)) univ :=
    continuousOn_bootFluxSpace (comp_ (at_ cT s hs) j) (comp_ (at_ cdT s hs) j) (at_ cd s hs)
      (comp_ (at_ cdd s hs) j) (at_ cS s hs) (comp_ (at_ cDS s hs) j) (at_ cW s hs)
      (comp_ (at_ cDW s hs) j) (at_ cP s hs) (comp_ (at_ cDP s hs) j)
  have lenC {f : ℝ → G → ι → ℝ}
      (hf : ContinuousOn (fun z : ℝ × G ↦ f z.1 z.2) (Icc a b ×ˢ univ)) (s : ℝ)
      (hs : s ∈ Ioo a b) : Continuous (fun x ↦ bootLen (f s x)) :=
    continuous_bootLen.comp (slice_continuous hf (Ioo_subset_Icc_self hs))
  have lenC₂ {f : ℝ → G → Fin 2 → ι → ℝ}
      (hf : ContinuousOn (fun z : ℝ × G ↦ f z.1 z.2) (Icc a b ×ˢ univ)) (s : ℝ)
      (hs : s ∈ Ioo a b) : Continuous (fun x ↦ bootLen₂ (f s x)) :=
    continuous_bootLen₂.comp (slice_continuous hf (Ioo_subset_Icc_self hs))
  have hΦ (s : ℝ) (hs : s ∈ Ioo a b) : Continuous (Φ s) := by
    have l₁ := lenC cW s hs
    have l₂ := lenC cF s hs
    have l₃ := lenC₂ cP s hs
    have l₄ := lenC₂ cH s hs
    dsimp only [Φ]
    fun_prop
  have hQc (s : ℝ) (hs : s ∈ Ioo a b) : Continuous (Q s) :=
    continuousOn_univ.mp ((at_ cAs s hs).mul
      (continuousOn_bootForm (at_ cS s hs) (at_ cW s hs) (at_ cW s hs)))
  have hpos (s : ℝ) (hs : s ∈ Ioo a b) (x : G) (hx' : H s < height x) (u : ι → ℝ) :
      0 ≤ bootForm (D.S s x) u u :=
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num)).trans
      (hbd.form s (Ioo_subset_Icc_self hs) x hx' u).1
  obtain ⟨E', hE', hle⟩ := bootCutoff_energy (μ := μ) hγ hγ₀ hHd hHc hh hhx hflow hK hKH
    (e := fun s x ↦ ρ x * bootDensity (D.A s x) (D.S s x) (D.W s x) (D.P s x))
    (q := fun s x ↦ ρ x * bootDensityTime (D.A s x) (D.As s x) (D.S s x) (D.Ss s x) (D.W s x)
      (D.Wt s x) (D.P s x) (D.Pt s x))
    (B := fun s x ↦ ρ x * ((1 - 2 * m) * Q s x + Cb * Φ s x))
    (p := fun j s x ↦ ρ x * bootFlux ε (D.T s x j) (D.d s x) (η j) (D.S s x) (D.W s x) (D.P s x))
    (d := fun j s x ↦
      ρx j x * bootFlux ε (D.T s x j) (D.d s x) (η j) (D.S s x) (D.W s x) (D.P s x) +
      ρ x * bootFluxSpace ε (D.T s x j) (D.dT s x j) (D.d s x) (D.dd s x j) (η j) (D.S s x)
        (D.DS s x j) (D.W s x) (D.DW s x j) (D.P s x) (D.DP s x j))
    (hρc.mul hdens) (hρc.mul htimeC)
    (fun s hs x ↦ (hasDerivAt_bootDensity (hsym s x) (tA s hs x) (tS s hs x) (tW s hs x)
      (tP s hs x)).const_mul (ρ x))
    (fun s hs j ↦ hρ.cont.mul (continuousOn_univ.mp (hfluxC s hs j)))
    (fun s hs j ↦ ((hρ.cont_deriv j).mul (continuousOn_univ.mp (hfluxC s hs j))).add
      (hρ.cont.mul (continuousOn_univ.mp (hfluxSC s hs j))))
    (fun s hs j r x ↦ (hρ.deriv j r x).fun_mul
      (hasDerivAt_bootFlux (hsym s _) (sT s hs j r x) (sd s hs j r x) (sS s hs j r x)
        (sW s hs j r x) (sP s hs j r x)))
    (fun s hs ↦ hρ.cont.mul (((hQc s hs).const_mul _).add ((hΦ s hs).const_mul _)))
    (fun s hs x hx' ↦ by
      have hm := hbd.mass s (Ioo_subset_Icc_self hs) x hx'
      have hs₀ : 0 < s := ha.trans hs.1
      exact boot_density_bulk_le (e₁ s hs x hx') (e₂ s hs x hx') hε.le hc (hρ.nonneg x)
        (by linarith only [hm.1, hs₀]) (by linarith only [hm.2, hs₀])
        (fun i k ↦ (hbd.entry s hs x hx' i k).1) (fun i k ↦ (hbd.entry s hs x hx' i k).2) hη
        (hbd.speed s hs x hx') (hbd.cross s hs x hx') (hbd.reaction s hs x hx')
        (hρ.transport s hs x hx') (hρ.gradient s hs x hx'))
    (fun s hs x hx' ↦ by
      have hm := hbd.mass s (Ioo_subset_Icc_self hs) x hx'
      have hs₀ : 0 < s := ha.trans hs.1
      obtain ⟨hN₁, hN₂⟩ := hnormal s hs x hx'
      have hf := boot_flux_le_reachSpeed (A := D.A s x) (W := D.W s x) (P := D.P s x) hC hCκ hε hs₀
        (by linarith only [hm.1, hs₀]) (hsym s x) (hpos s hs x hx') hN₁ hN₂
      have hdn : 0 ≤ bootDensity (D.A s x) (D.S s x) (D.W s x) (D.P s x) :=
        add_nonneg (mul_nonneg (by linarith only [hm.1, hs₀]) (hpos s hs x hx' _))
          (Finset.sum_nonneg fun v _ ↦ hpos s hs x hx' _)
      have h2 := mul_le_mul_of_nonneg_left
        (hf.trans (mul_le_mul_of_nonneg_right (hreach s hs) hdn)) (hρ.nonneg x)
      calc
        _ = ρ x * ∑ j, hx j x *
            bootFlux ε (D.T s x j) (D.d s x) (η j) (D.S s x) (D.W s x) (D.P s x) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ _ := h2.trans_eq (by ring))
    n ht
  refine ⟨E', hE', hle.trans ?_⟩
  have hK' := hKH t ht'
  have l₁ := lenC cW t ht
  have l₂ := lenC cF t ht
  have l₃ := lenC₂ cP t ht
  have l₄ := lenC₂ cH t ht
  let I := bootIntegral μ n H height ρ t
  have hIadd {φ ψ : G → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ) :
      I (fun x ↦ φ x + ψ x) = I φ + I ψ := bootIntegral_add hh hρ.cont hK hK' hφ hψ
  have hImul (r : ℝ) (φ : G → ℝ) : I (fun x ↦ r * φ x) = r * I φ := bootIntegral_const_mul r φ
  have hwsq : w ^ 2 = I fun x ↦ bootLen (D.W t x) ^ 2 :=
    Real.sq_sqrt (bootIntegral_nonneg hρ.nonneg fun _ ↦ sq_nonneg _)
  have hpsq : p ^ 2 = I fun x ↦ bootLen₂ (D.P t x) ^ 2 :=
    Real.sq_sqrt (bootIntegral_nonneg hρ.nonneg fun _ ↦ sq_nonneg _)
  have c₁ : I (fun x ↦ bootLen (D.W t x) * bootLen₂ (D.P t x)) ≤ w * p :=
    bootIntegral_mul_le hh hρ.cont hρ.nonneg hK hK' l₁ l₃
  have c₂ : I (fun x ↦ bootLen (D.W t x) * bootLen (D.F t x)) ≤
      w * bootNorm μ n H height ρ t (D.F t) :=
    bootIntegral_mul_le hh hρ.cont hρ.nonneg hK hK' l₁ l₂
  have c₃ : I (fun x ↦ bootLen₂ (D.P t x) * bootLen₂ (D.H t x)) ≤
      p * bootNorm₂ μ n H height ρ t (D.H t) :=
    bootIntegral_mul_le hh hρ.cont hρ.nonneg hK hK' l₃ l₄
  have hIΦ : I (Φ t) = t * w ^ 2 + p ^ 2 + I (fun x ↦ bootLen (D.W t x) * bootLen₂ (D.P t x)) +
      ε * w ^ 2 + I (fun x ↦ bootLen (D.W t x) * bootLen (D.F t x)) +
      I (fun x ↦ bootLen₂ (D.P t x) * bootLen₂ (D.H t x)) := by
    dsimp only [Φ]
    rw [hIadd (by fun_prop) (by fun_prop), hIadd (by fun_prop) (by fun_prop),
      hIadd (by fun_prop) (by fun_prop), hIadd (by fun_prop) (by fun_prop),
      hIadd (by fun_prop) (by fun_prop), hImul, hImul, hwsq, hpsq]
  have hCb : 0 ≤ Cb := by
    dsimp only [Cb, bootBulkConstant]
    positivity
  change I (fun x ↦ (1 - 2 * m) * Q t x + Cb * Φ t x) ≤ (1 - 2 * m) * I (Q t) + _
  rw [hIadd ((hQc t ht).const_mul _) ((hΦ t ht).const_mul _), hImul, hImul, hIΦ]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hCb)
  linarith only [c₁, c₂, c₃]

end Energy

end NLW
