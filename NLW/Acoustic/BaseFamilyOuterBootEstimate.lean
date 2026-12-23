module

public import NLW.Acoustic.BaseFamilyOuterBootEnergy
public import NLW.Angular.OutgoingHighEnergy
public import NLW.Angular.OutgoingLowEnergy

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two lines of the outgoing estimate on charts

Section 4.4, (4.31), for solutions of the differentiated outgoing system on the shrinking chart
disks. The energy inequality is the one proved for the actual equation, and the constants are
uniform in the disk, in the weight center and in the cutoff. For `m = 0` the coefficient defects are
measured by the time-dependent bounds of (4.26).
-/

public section

namespace NLW

open Function MeasureTheory Set
open scoped BigOperators Topology

variable {G J ι : Type*} [Fintype ι] [Fintype J]
variable [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]

/-- A family of shrinking disks `H(t) < height` of the chart whose boundary moves at least at the
reach speed of (4.22). -/
structure IsBootDisk (γ : J → ℝ → G) (C ε a b : ℝ) (H H' : ℝ → ℝ) (height : G → ℝ)
    (hx : J → G → ℝ) (K : Set G) : Prop where
  curve_cont : ∀ j, Continuous (γ j)
  curve_zero : ∀ j, γ j 0 = 0
  level_deriv : ∀ t ∈ Icc a b, HasDerivAt H (H' t) t
  level_cont : ContinuousOn H' (Icc a b)
  reach : ∀ t ∈ Ioo a b, outgoingReachSpeed C ε t ≤ H' t
  height_cont : Continuous height
  height_deriv_cont : ∀ j, Continuous (hx j)
  height_deriv : ∀ j s x, HasDerivAt (fun r ↦ height (x + γ j r)) (hx j (x + γ j s)) s
  compact : IsCompact K
  subset : ∀ t ∈ Icc a b, ∀ x ∉ K, height x ≤ H t

/-- The slow normal of the disks sees only the slow transport, of size `κ ε`, and a lifted normal of
length at most one, as in the flux bound after (4.22). -/
@[expose] def BootChart.NormalBound (D : BootChart G J ι) (η : J → Fin 2 → ℝ) (ε κ a b : ℝ)
    (H : ℝ → ℝ) (height : G → ℝ) (hx : J → G → ℝ) : Prop :=
  ∀ t ∈ Ioo a b, ∀ x, H t < height x →
    ∑ j, hx j x * D.T t x j ≤ κ * ε ∧ ∑ v, (∑ j, hx j x * (D.d t x / ε * η j v)) ^ 2 ≤ 4

section Common

variable {D : BootChart G J ι} {μ : Measure G} [IsFiniteMeasureOnCompacts μ]
  {γ : J → ℝ → G} {η : J → Fin 2 → ℝ} {ε m a b c C : ℝ} {H H' : ℝ → ℝ} {height : G → ℝ}
  {hx : J → G → ℝ} {K : Set G} {ρ : G → ℝ} {ρx : J → G → ℝ}

omit [Fintype ι] [Fintype J] [AddCommGroup G] [IsTopologicalAddGroup G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] in
private theorem boot_slice {E : Type*} [TopologicalSpace E] {f : ℝ → G → E} {t : ℝ}
    (hf : ContinuousOn (fun z : ℝ × G ↦ f z.1 z.2) (Icc a b ×ˢ univ)) (ht : t ∈ Icc a b) :
    Continuous (f t) :=
  continuousOn_univ.mp (hf.comp (continuous_const.prodMk continuous_id).continuousOn
    fun _ _ ↦ ⟨ht, mem_univ _⟩)

omit [Fintype J] [IsTopologicalAddGroup G] [T2Space G] in
private theorem boot_integral_continuousOn (hd : IsBootDisk γ C ε a b H H' height hx K)
    (hρ : Continuous ρ) {φ : ℝ → G → ℝ}
    (hφ : ContinuousOn (fun z : ℝ × G ↦ φ z.1 z.2) (Icc a b ×ˢ univ)) (n : ℕ) :
    ContinuousOn (fun t ↦ bootIntegral μ n H height ρ t (φ t)) (Icc a b) :=
  continuousOn_bootCutoff_integral (e := fun s x ↦ ρ x * φ s x)
    (fun s hs ↦ (hd.level_deriv s hs).continuousAt.continuousWithinAt) hd.height_cont hd.compact
    hd.subset ((hρ.comp continuous_snd).continuousOn.mul hφ) n

omit [Fintype J] [IsTopologicalAddGroup G] [T2Space G] in
private theorem boot_norm_continuousOn (hd : IsBootDisk γ C ε a b H H' height hx K)
    (hρ : Continuous ρ) {f : ℝ → G → ι → ℝ}
    (hf : ContinuousOn (fun z : ℝ × G ↦ f z.1 z.2) (Icc a b ×ˢ univ)) (n : ℕ) :
    ContinuousOn (fun t ↦ bootNorm μ n H height ρ t (f t)) (Icc a b) :=
  Real.continuous_sqrt.comp_continuousOn (boot_integral_continuousOn hd hρ
    (φ := fun t x ↦ bootLen (f t x) ^ 2) ((continuous_bootLen.comp_continuousOn hf).pow 2) n)

omit [Fintype J] [IsTopologicalAddGroup G] [T2Space G] in
private theorem boot_norm₂_continuousOn (hd : IsBootDisk γ C ε a b H H' height hx K)
    (hρ : Continuous ρ) {f : ℝ → G → Fin 2 → ι → ℝ}
    (hf : ContinuousOn (fun z : ℝ × G ↦ f z.1 z.2) (Icc a b ×ˢ univ)) (n : ℕ) :
    ContinuousOn (fun t ↦ bootNorm₂ μ n H height ρ t (f t)) (Icc a b) :=
  Real.continuous_sqrt.comp_continuousOn (boot_integral_continuousOn hd hρ
    (φ := fun t x ↦ bootLen₂ (f t x) ^ 2) ((continuous_bootLen₂.comp_continuousOn hf).pow 2) n)

omit [IsTopologicalAddGroup G] [T2Space G] in
private theorem boot_energy_continuousOn (hd : IsBootDisk γ C ε a b H H' height hx K)
    (hρ : Continuous ρ) (hsol : D.IsSolution γ η ε m a b fun t ↦ {x | H t < height x}) (n : ℕ) :
    ContinuousOn (D.energy μ n H height ρ) (Icc a b) :=
  boot_integral_continuousOn hd hρ
    (φ := fun t x ↦ bootDensity (D.A t x) (D.S t x) (D.W t x) (D.P t x))
    (continuousOn_bootDensity hsol.cont_A hsol.cont_S hsol.cont_W hsol.cont_P) n

/-- The gradient part of the corrected energy. -/
@[expose] noncomputable def BootChart.gradientEnergy (D : BootChart G J ι) (μ : Measure G) (n : ℕ)
    (H : ℝ → ℝ) (height ρ : G → ℝ) (t : ℝ) : ℝ :=
  bootIntegral μ n H height ρ t fun x ↦ ∑ v, bootForm (D.S t x) (D.P t x v) (D.P t x v)

/-- A velocity quadratic form of the corrected energy with a scalar weight. -/
@[expose] noncomputable def BootChart.velocityForm (D : BootChart G J ι) (μ : Measure G) (n : ℕ)
    (H : ℝ → ℝ) (height ρ : G → ℝ) (α : ℝ → G → ℝ) (t : ℝ) : ℝ :=
  bootIntegral μ n H height ρ t fun x ↦ α t x * bootForm (D.S t x) (D.W t x) (D.W t x)

omit [IsTopologicalAddGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private theorem boot_gradient_cont
    (hsol : D.IsSolution γ η ε m a b fun t ↦ {x | H t < height x}) {t : ℝ} (ht : t ∈ Icc a b) :
    Continuous (fun x ↦ ∑ v, bootForm (D.S t x) (D.P t x v) (D.P t x v)) := by
  have hS := (boot_slice hsol.cont_S ht).continuousOn (s := univ)
  have hP (v : Fin 2) : ContinuousOn (fun x ↦ D.P t x v) univ :=
    ((continuous_apply v).comp (boot_slice hsol.cont_P ht)).continuousOn
  exact continuousOn_univ.mp
    (continuousOn_finsetSum _ fun v _ ↦ continuousOn_bootForm hS (hP v) (hP v))

omit [IsTopologicalAddGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
private theorem boot_velocity_cont
    (hsol : D.IsSolution γ η ε m a b fun t ↦ {x | H t < height x}) {t : ℝ} (ht : t ∈ Icc a b)
    {α : G → ℝ} (hα : Continuous α) :
    Continuous (fun x ↦ α x * bootForm (D.S t x) (D.W t x) (D.W t x)) :=
  hα.mul (continuousOn_univ.mp (continuousOn_bootForm (boot_slice hsol.cont_S ht).continuousOn
    (boot_slice hsol.cont_W ht).continuousOn (boot_slice hsol.cont_W ht).continuousOn))

omit [IsTopologicalAddGroup G] in
private theorem boot_energy_split (hd : IsBootDisk γ C ε a b H H' height hx K)
    (hρ : Continuous ρ) (hsol : D.IsSolution γ η ε m a b fun t ↦ {x | H t < height x}) (n : ℕ)
    {t : ℝ} (ht : t ∈ Icc a b) :
    D.energy μ n H height ρ t = D.velocityForm μ n H height ρ D.A t +
      D.gradientEnergy μ n H height ρ t :=
  bootIntegral_add hd.height_cont hρ hd.compact (hd.subset t ht)
    (boot_velocity_cont hsol ht (boot_slice hsol.cont_A ht)) (boot_gradient_cont hsol ht)

omit [IsTopologicalAddGroup G] in
/-- The corrected energy is comparable with `E_{ml}` with a factor four. -/
theorem BootChart.IsSolution.energy_comparable (hd : IsBootDisk γ C ε a b H H' height hx K)
    (hsol : D.IsSolution γ η ε m a b fun t ↦ {x | H t < height x})
    (hbd : D.Bounds ε c a b fun t ↦ {x | H t < height x}) (hρ : Continuous ρ)
    (hρ₀ : ∀ x, 0 ≤ ρ x) (n : ℕ) (ha : 0 < a) {t : ℝ} (ht : t ∈ Icc a b) :
    let w := bootNorm μ n H height ρ t (D.W t)
    let p := bootNorm₂ μ n H height ρ t (D.P t)
    (t * w ^ 2 + p ^ 2) / 4 ≤ D.energy μ n H height ρ t ∧
      D.energy μ n H height ρ t ≤ 4 * (t * w ^ 2 + p ^ 2) := by
  intro w p
  have ht₀ : 0 < t := ha.trans_le ht.1
  have hwsq : w ^ 2 = bootIntegral μ n H height ρ t fun x ↦ bootLen (D.W t x) ^ 2 :=
    Real.sq_sqrt (bootIntegral_nonneg hρ₀ fun _ ↦ sq_nonneg _)
  have hpsq : p ^ 2 = bootIntegral μ n H height ρ t fun x ↦ bootLen₂ (D.P t x) ^ 2 :=
    Real.sq_sqrt (bootIntegral_nonneg hρ₀ fun _ ↦ sq_nonneg _)
  have l₁ : Continuous fun x ↦ bootLen (D.W t x) ^ 2 :=
    (continuous_bootLen.comp (boot_slice hsol.cont_W ht)).pow 2
  have l₂ : Continuous fun x ↦ bootLen₂ (D.P t x) ^ 2 :=
    (continuous_bootLen₂.comp (boot_slice hsol.cont_P ht)).pow 2
  have hbase (r : ℝ) : (bootIntegral μ n H height ρ t fun x ↦
      r * (t * bootLen (D.W t x) ^ 2 + bootLen₂ (D.P t x) ^ 2)) = r * (t * w ^ 2 + p ^ 2) := by
    rw [bootIntegral_const_mul, bootIntegral_add hd.height_cont hρ hd.compact (hd.subset t ht)
      (l₁.const_mul t) l₂, bootIntegral_const_mul, hwsq, hpsq]
  have hdc : Continuous fun x ↦ bootDensity (D.A t x) (D.S t x) (D.W t x) (D.P t x) :=
    (boot_velocity_cont hsol ht (boot_slice hsol.cont_A ht)).add (boot_gradient_cont hsol ht)
  have hpoint (x : G) (hx' : H t < height x) :
      1 / 4 * (t * bootLen (D.W t x) ^ 2 + bootLen₂ (D.P t x) ^ 2) ≤
          bootDensity (D.A t x) (D.S t x) (D.W t x) (D.P t x) ∧
        bootDensity (D.A t x) (D.S t x) (D.W t x) (D.P t x) ≤
          4 * (t * bootLen (D.W t x) ^ 2 + bootLen₂ (D.P t x) ^ 2) := by
    obtain ⟨m₁, m₂⟩ := hbd.mass t ht x hx'
    obtain ⟨f₁, f₂⟩ := hbd.form t ht x hx' (D.W t x)
    have g₁ (v : Fin 2) := (hbd.form t ht x hx' (D.P t x v)).1
    have g₂ (v : Fin 2) := (hbd.form t ht x hx' (D.P t x v)).2
    rw [← sq_bootLen] at f₁ f₂
    have hw₀ : 0 ≤ bootLen (D.W t x) ^ 2 := sq_nonneg _
    have hS₀ : 0 ≤ bootForm (D.S t x) (D.W t x) (D.W t x) := by linarith only [f₁, hw₀]
    have hA₀ : 0 ≤ D.A t x := by linarith only [m₁, ht₀]
    have s₁ := mul_le_mul m₁ f₁ (by positivity) hA₀
    have s₂ := mul_le_mul m₂ f₂ hS₀ (by positivity)
    have hP₁ : bootLen₂ (D.P t x) ^ 2 / 2 ≤
        ∑ v, bootForm (D.S t x) (D.P t x v) (D.P t x v) := by
      rw [sq_bootLen₂, Finset.sum_div]
      exact Finset.sum_le_sum fun v _ ↦ g₁ v
    have hP₂ : (∑ v, bootForm (D.S t x) (D.P t x v) (D.P t x v)) ≤ 2 * bootLen₂ (D.P t x) ^ 2 := by
      rw [sq_bootLen₂, Finset.mul_sum]
      exact Finset.sum_le_sum fun v _ ↦ g₂ v
    have hp₀ : 0 ≤ bootLen₂ (D.P t x) ^ 2 := sq_nonneg _
    unfold bootDensity
    constructor <;> linarith only [s₁, s₂, hP₁, hP₂, hp₀]
  constructor
  · have h := bootIntegral_mono (μ := μ) (n := n) hd.height_cont hρ hρ₀ hd.compact (hd.subset t ht)
      (((l₁.const_mul t).add l₂).const_mul (1 / 4)) hdc fun x hx' ↦ (hpoint x hx').1
    refine le_trans (le_of_eq ?_) h
    exact (by ring : (t * w ^ 2 + p ^ 2) / 4 = 1 / 4 * (t * w ^ 2 + p ^ 2)).trans (hbase _).symm
  · have h := bootIntegral_mono (μ := μ) (n := n) hd.height_cont hρ hρ₀ hd.compact (hd.subset t ht)
      hdc (((l₁.const_mul t).add l₂).const_mul 4) fun x hx' ↦ (hpoint x hx').2
    exact h.trans (hbase _).le

omit [AddCommGroup G] [IsTopologicalAddGroup G] in
/-- The localized norm of a function bounded pointwise by a sum. -/
private theorem boot_sqrt_le_add (hh : Continuous height) (hρ : Continuous ρ)
    (hρ₀ : ∀ x, 0 ≤ ρ x) (hK : IsCompact K) {n : ℕ} {t : ℝ} (hKH : ∀ x ∉ K, height x ≤ H t)
    (hc : 0 ≤ c) {f g e : G → ℝ} (hf : Continuous f) (hg : Continuous g) (he : Continuous e)
    (hf₀ : ∀ x, 0 ≤ f x) (hle : ∀ x, H t < height x → f x ≤ g x + c * e x) :
    √(bootIntegral μ n H height ρ t fun x ↦ f x ^ 2) ≤
      √(bootIntegral μ n H height ρ t fun x ↦ g x ^ 2) +
        c * √(bootIntegral μ n H height ρ t fun x ↦ e x ^ 2) := by
  have hmono := bootIntegral_mono (μ := μ) (n := n) hh hρ hρ₀ hK hKH (hf.pow 2)
    (ψ := fun x ↦ g x ^ 2 + (2 * c * (g x * e x) + c ^ 2 * e x ^ 2)) (by fun_prop)
    (fun x hx ↦ (pow_le_pow_left₀ (hf₀ x) (hle x hx) 2).trans_eq (by ring))
  rw [bootIntegral_add hh hρ hK hKH (by fun_prop) (by fun_prop),
    bootIntegral_add hh hρ hK hKH (by fun_prop) (by fun_prop),
    bootIntegral_const_mul, bootIntegral_const_mul] at hmono
  have hcs := mul_le_mul_of_nonneg_left
    (bootIntegral_mul_le (μ := μ) (n := n) hh hρ hρ₀ hK hKH hg he) (by positivity : 0 ≤ 2 * c)
  have h₁ := Real.sq_sqrt (bootIntegral_nonneg (μ := μ) (n := n) (H := H) (height := height)
    (t := t) hρ₀ fun x ↦ sq_nonneg (g x))
  have h₂ := Real.sq_sqrt (bootIntegral_nonneg (μ := μ) (n := n) (H := H) (height := height)
    (t := t) hρ₀ fun x ↦ sq_nonneg (e x))
  refine Real.sqrt_le_iff.mpr ⟨by positivity, hmono.trans ?_⟩
  nlinarith only [hcs, h₁, h₂]

/-- The sources of (4.29) split into the top order cross terms, with a derivative on `d_B`, and
remaining sources `F₀`, `H₀`. The cross terms are bounded by the fields themselves and are treated
in the energy. -/
structure BootChart.IsSource (D : BootChart G J ι) (c a b : ℝ) (V : ℝ → Set G)
    (F₀ : ℝ → G → ι → ℝ) (H₀ : ℝ → G → Fin 2 → ι → ℝ) : Prop where
  cont_velocity : ContinuousOn (fun z : ℝ × G ↦ F₀ z.1 z.2) (Icc a b ×ˢ univ)
  cont_gradient : ContinuousOn (fun z : ℝ × G ↦ H₀ z.1 z.2) (Icc a b ×ˢ univ)
  velocity : ∀ t ∈ Ioo a b, ∀ x ∈ V t,
    bootLen (D.F t x) ≤ bootLen (F₀ t x) + c * bootLen₂ (D.P t x)
  gradient : ∀ t ∈ Ioo a b, ∀ x ∈ V t,
    bootLen₂ (D.H t x) ≤ bootLen₂ (H₀ t x) + c * bootLen (D.W t x)

/-- The energy inequality with the top order cross terms absorbed. -/
private theorem boot_energy_deriv_source [μ.IsAddLeftInvariant] {κ : ℝ}
    (hd : IsBootDisk γ C ε a b H H' height hx K)
    (hε : 0 < ε) (ha : 0 < a) (hc : 0 ≤ c) (hη : ∀ j v, |η j v| ≤ c) (hC : 4 ≤ C)
    (hCκ : 3 * κ ≤ C) (hsol : D.IsSolution γ η ε m a b fun t ↦ {x | H t < height x})
    (hbd : D.Bounds ε c a b fun t ↦ {x | H t < height x})
    (hnormal : D.NormalBound η ε κ a b H height hx)
    (hρ : D.IsWeight γ η ε c a b (fun t ↦ {x | H t < height x}) ρ ρx)
    {F₀ : ℝ → G → ι → ℝ} {H₀ : ℝ → G → Fin 2 → ι → ℝ}
    (hs : D.IsSource c a b (fun t ↦ {x | H t < height x}) F₀ H₀) (n : ℕ) {t : ℝ}
    (ht : t ∈ Ioo a b) :
    let w := bootNorm μ n H height ρ t (D.W t)
    let p := bootNorm₂ μ n H height ρ t (D.P t)
    ∃ E', HasDerivAt (D.energy μ n H height ρ) E' t ∧
      E' ≤ (1 - 2 * m) * D.velocityForm μ n H height ρ D.As t +
        bootBulkConstant (Fintype.card ι) (Fintype.card J) c * (1 + 2 * c) *
          (t * w ^ 2 + p ^ 2 + w * p + ε * w ^ 2 + w * bootNorm μ n H height ρ t (F₀ t) +
            p * bootNorm₂ μ n H height ρ t (H₀ t)) := by
  intro w p
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨E', hE', hle⟩ := hsol.exists_energy_deriv_le (μ := μ) hd.curve_cont hd.curve_zero hε ha
    hc hη hC hCκ hd.level_deriv hd.level_cont hd.reach hd.height_cont hd.height_deriv_cont
    hd.height_deriv hd.compact hd.subset hbd hnormal hρ n ht
  refine ⟨E', hE', hle.trans (add_le_add le_rfl ?_)⟩
  have hf : bootNorm μ n H height ρ t (D.F t) ≤ bootNorm μ n H height ρ t (F₀ t) + c * p :=
    boot_sqrt_le_add hd.height_cont hρ.cont hρ.nonneg hd.compact (hd.subset t ht') hc
      (continuous_bootLen.comp (boot_slice hsol.cont_F ht'))
      (continuous_bootLen.comp (boot_slice hs.cont_velocity ht'))
      (continuous_bootLen₂.comp (boot_slice hsol.cont_P ht'))
      (fun _ ↦ bootLen_nonneg _) (hs.velocity t ht)
  have hg : bootNorm₂ μ n H height ρ t (D.H t) ≤ bootNorm₂ μ n H height ρ t (H₀ t) + c * w :=
    boot_sqrt_le_add hd.height_cont hρ.cont hρ.nonneg hd.compact (hd.subset t ht') hc
      (continuous_bootLen₂.comp (boot_slice hsol.cont_H ht'))
      (continuous_bootLen₂.comp (boot_slice hs.cont_gradient ht'))
      (continuous_bootLen.comp (boot_slice hsol.cont_W ht'))
      (fun _ ↦ bootLen₂_nonneg _) (hs.gradient t ht)
  have hw₀ : 0 ≤ w := Real.sqrt_nonneg _
  have hp₀ : 0 ≤ p := Real.sqrt_nonneg _
  have hf₀ : 0 ≤ bootNorm μ n H height ρ t (F₀ t) := Real.sqrt_nonneg _
  have hh₀ : 0 ≤ bootNorm₂ μ n H height ρ t (H₀ t) := Real.sqrt_nonneg _
  have ht₀ : 0 < t := ha.trans ht.1
  have hCb : 0 ≤ bootBulkConstant (Fintype.card ι) (Fintype.card J) c := by
    unfold bootBulkConstant
    positivity
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hCb
  have h₁ := mul_le_mul_of_nonneg_left hf hw₀
  have h₂ := mul_le_mul_of_nonneg_left hg hp₀
  have h₃ : 0 ≤ 2 * c * (t * w ^ 2 + p ^ 2 + ε * w ^ 2 + w * bootNorm μ n H height ρ t (F₀ t) +
    p * bootNorm₂ μ n H height ρ t (H₀ t)) := by positivity
  linarith only [h₁, h₂, h₃]

end Common

/-- Section 4.4, the second line of (4.31): for `m ≥ 1` scaled radial derivatives, the energy and
the integrated velocity norm of an actual solution on the shrinking disks are bounded by the data
and the spacetime norm of the sources, with the common factor `ε⁻³`. -/
theorem BootChart.IsSolution.high_estimate {D : BootChart G J ι} {μ : Measure G}
    [IsFiniteMeasureOnCompacts μ] [μ.IsAddLeftInvariant] {γ : J → ℝ → G} {η : J → Fin 2 → ℝ}
    {ε R₀ s c C κ : ℝ} {k : ℕ} (hk : 1 ≤ k) (hε : 0 < ε) (hR : 0 < R₀) (hs : ε ^ 2 * R₀ ≤ s)
    (hc : 0 ≤ c) (hη : ∀ j v, |η j v| ≤ c) (hC : 4 ≤ C) (hCκ : 3 * κ ≤ C)
    {H H' : ℝ → ℝ} {height : G → ℝ} {hx : J → G → ℝ} {K : Set G}
    (hd : IsBootDisk γ C ε (ε ^ 2 * R₀) s H H' height hx K)
    (hsol : D.IsSolution γ η ε k (ε ^ 2 * R₀) s fun t ↦ {x | H t < height x})
    (hbd : D.Bounds ε c (ε ^ 2 * R₀) s fun t ↦ {x | H t < height x})
    (hnormal : D.NormalBound η ε κ (ε ^ 2 * R₀) s H height hx)
    (hAs : ∀ t ∈ Ioo (ε ^ 2 * R₀) s, ∀ x, H t < height x → 1 / 2 ≤ D.As t x)
    {ρ : G → ℝ} {ρx : J → G → ℝ}
    (hρ : D.IsWeight γ η ε c (ε ^ 2 * R₀) s (fun t ↦ {x | H t < height x}) ρ ρx)
    {F₀ : ℝ → G → ι → ℝ} {H₀ : ℝ → G → Fin 2 → ι → ℝ}
    (hsource : D.IsSource c (ε ^ 2 * R₀) s (fun t ↦ {x | H t < height x}) F₀ H₀)
    (hsmall : bootBulkConstant (Fintype.card ι) (Fintype.card J) c * (1 + 2 * c) * ε ≤ 1 / 16)
    (n : ℕ) :
    let Cb := bootBulkConstant (Fintype.card ι) (Fintype.card J) c * (1 + 2 * c)
    let w := fun t ↦ bootNorm μ n H height ρ t (D.W t)
    let p := fun t ↦ bootNorm₂ μ n H height ρ t (D.P t)
    let f := fun t ↦ bootNorm μ n H height ρ t (F₀ t)
    let h := fun t ↦ bootNorm₂ μ n H height ρ t (H₀ t)
    (ε ^ 3)⁻¹ * ((⨆ t : Icc (ε ^ 2 * R₀) s, √(t.val * w t ^ 2 + p t ^ 2)) +
        √(∫ t in (ε ^ 2 * R₀)..s, w t ^ 2)) ≤
      6 * √(Real.exp ((6 * Cb + 16 * Cb ^ 2) * (s - ε ^ 2 * R₀))) *
        (2 * ((ε ^ 3)⁻¹ * √(ε ^ 2 * R₀ * w (ε ^ 2 * R₀) ^ 2 + p (ε ^ 2 * R₀) ^ 2)) +
          √(4 * Cb ^ 2 + Cb / 2) *
            ((ε ^ 3)⁻¹ * √(∫ t in (ε ^ 2 * R₀)..s, f t ^ 2 + h t ^ 2))) := by
  intro Cb w p f h
  have ha : 0 < ε ^ 2 * R₀ := mul_pos (sq_pos_of_pos hε) hR
  have hCb : 0 ≤ Cb := by
    dsimp only [Cb, bootBulkConstant]
    positivity
  have hw : ContinuousOn w (Icc (ε ^ 2 * R₀) s) := boot_norm_continuousOn hd hρ.cont hsol.cont_W n
  have hf : ContinuousOn f (Icc (ε ^ 2 * R₀) s) :=
    boot_norm_continuousOn hd hρ.cont hsource.cont_velocity n
  have hh : ContinuousOn h (Icc (ε ^ 2 * R₀) s) :=
    boot_norm₂_continuousOn hd hρ.cont hsource.cont_gradient n
  have hcmp (t : ℝ) (ht : t ∈ Icc (ε ^ 2 * R₀) s) :=
    hsol.energy_comparable (μ := μ) hd hbd hρ.cont hρ.nonneg n ha ht
  have henergy (t : ℝ) (ht : t ∈ Ioo (ε ^ 2 * R₀) s) :=
    boot_energy_deriv_source (μ := μ) hd hε ha hc hη hC hCκ hsol hbd hnormal hρ hsource n ht
  refine outgoing_high_energy_estimate (E := D.energy μ n H height ρ)
    (E' := deriv (D.energy μ n H height ρ))
    (B := D.velocityForm μ n H height ρ D.As) hk hε hR rfl hs hCb hsmall
    (boot_energy_continuousOn hd hρ.cont hsol n) ((hw.pow 2).intervalIntegrable_of_Icc hs)
    (((hf.pow 2).add (hh.pow 2)).intervalIntegrable_of_Icc hs) ?_ ?_
    (fun t ht ↦ (hcmp t ht).1) (hcmp _ (left_mem_Icc.mpr hs)).2 ?_
  · intro t ht
    obtain ⟨E', hE', _⟩ := henergy t ht
    rw [hE'.deriv]
    exact hE'
  · intro t ht
    have ht' := Ioo_subset_Icc_self ht
    have hwsq : w t ^ 2 = bootIntegral μ n H height ρ t fun x ↦ bootLen (D.W t x) ^ 2 :=
      Real.sq_sqrt (bootIntegral_nonneg hρ.nonneg fun _ ↦ sq_nonneg _)
    have hm := bootIntegral_mono (μ := μ) (n := n) hd.height_cont hρ.cont hρ.nonneg hd.compact
      (hd.subset t ht') (φ := fun x ↦ 1 / 4 * bootLen (D.W t x) ^ 2)
      (((continuous_bootLen.comp (boot_slice hsol.cont_W ht')).pow 2).const_mul (1 / 4))
      (boot_velocity_cont hsol ht' (boot_slice hsol.cont_As ht')) (fun x hx' ↦ by
        have h₁ := hAs t ht x hx'
        have h₂ := (hbd.form t ht' x hx' (D.W t x)).1
        rw [← sq_bootLen] at h₂
        have h₃ := mul_le_mul h₁ h₂ (by positivity) (by linarith only [h₁])
        linarith only [h₃])
    rw [bootIntegral_const_mul, ← hwsq] at hm
    exact le_of_eq_of_le (by ring) hm
  · intro t ht
    obtain ⟨E', hE', hle⟩ := henergy t ht
    rw [hE'.deriv]
    exact hle

/-- Section 4.4, the first line of (4.31): without radial derivatives the normalized energy of an
actual solution on the shrinking disks is bounded by its initial value and the weighted time
integrals of the sources. The defects of `A` and `Aₛ` are bounded by the time-dependent right sides
of (4.26) with the factor `R₀^(1/8)`. The constant does not depend on `ε`, `R₀`, the disk, the
weight center or the cutoff. -/
theorem exists_bootChart_low_estimate (N : ℕ) {c C κ : ℝ} (hc : 0 ≤ c) (hC : 4 ≤ C)
    (hCκ : 3 * κ ≤ C) :
    ∃ Q ≥ (0 : ℝ), ∀ {ε R₀ s : ℝ}, 0 < ε → 1 ≤ R₀ → ε ^ 2 * R₀ ≤ s → s ≤ 3 / 2 →
      ∀ {D : BootChart G J ι} {μ : Measure G} [IsFiniteMeasureOnCompacts μ] [μ.IsAddLeftInvariant]
        {γ : J → ℝ → G} {η : J → Fin 2 → ℝ} {H H' : ℝ → ℝ} {height : G → ℝ} {hx : J → G → ℝ}
        {K : Set G}, (∀ j v, |η j v| ≤ c) →
      IsBootDisk γ C ε (ε ^ 2 * R₀) s H H' height hx K →
      D.IsSolution γ η ε 0 (ε ^ 2 * R₀) s (fun t ↦ {x | H t < height x}) →
      D.Bounds ε c (ε ^ 2 * R₀) s (fun t ↦ {x | H t < height x}) →
      D.NormalBound η ε κ (ε ^ 2 * R₀) s H height hx →
      (∀ t ∈ Ioo (ε ^ 2 * R₀) s, ∀ x, H t < height x →
        let L := (1 + Real.log (t / (ε ^ 2 * R₀))) ^ N
        let M := R₀ ^ (1 / 8 : ℝ)
        t - D.A t x ≤ c * (ε ^ 2 + M * ε ^ 2 * L) ∧
          D.As t x - 1 ≤ c * (ε + M * ε * L / √t + M * ε ^ 2 * L)) →
      ∀ {ρ : G → ℝ} {ρx : J → G → ℝ},
      D.IsWeight γ η ε c (ε ^ 2 * R₀) s (fun t ↦ {x | H t < height x}) ρ ρx →
      ∀ {F₀ : ℝ → G → ι → ℝ} {H₀ : ℝ → G → Fin 2 → ι → ℝ},
      D.IsSource c (ε ^ 2 * R₀) s (fun t ↦ {x | H t < height x}) F₀ H₀ →
      ∀ n : ℕ,
        outgoingLowSize ε s (bootNorm μ n H height ρ s (D.W s)) (bootNorm₂ μ n H height ρ s (D.P s)) ≤
          Q * outgoingLowSize ε (ε ^ 2 * R₀) (bootNorm μ n H height ρ (ε ^ 2 * R₀) (D.W (ε ^ 2 * R₀)))
              (bootNorm₂ μ n H height ρ (ε ^ 2 * R₀) (D.P (ε ^ 2 * R₀))) +
            Q * ε⁻¹ ^ 2 * ∫ t in (ε ^ 2 * R₀)..s, bootNorm μ n H height ρ t (F₀ t) / t +
              bootNorm₂ μ n H height ρ t (H₀ t) / √t := by
  let Cb := bootBulkConstant (Fintype.card ι) (Fintype.card J) c * (1 + 2 * c)
  have hCb : 0 ≤ Cb := by
    dsimp only [Cb, bootBulkConstant]
    positivity
  obtain ⟨Q, hQ, hbound⟩ := exists_outgoing_low_energy_X_bound.{0} N (S := 3 / 2) (C := Cb + 2 * c)
    (J := 4) (by norm_num) (by positivity) (by norm_num)
  refine ⟨Q, hQ, ?_⟩
  intro ε R₀ s hε hR hs hs' D μ _ _ γ η H H' height hx K hη hd hsol hbd hnormal hdefect ρ ρx hρ
    F₀ H₀ hsource n
  have hRp : 0 < R₀ := zero_lt_one.trans_le hR
  have ha : 0 < ε ^ 2 * R₀ := mul_pos (sq_pos_of_pos hε) hRp
  let w := fun t ↦ bootNorm μ n H height ρ t (D.W t)
  let p := fun t ↦ bootNorm₂ μ n H height ρ t (D.P t)
  let f := fun t ↦ bootNorm μ n H height ρ t (F₀ t)
  let h := fun t ↦ bootNorm₂ μ n H height ρ t (H₀ t)
  have hwn (t : ℝ) : 0 ≤ w t := Real.sqrt_nonneg _
  have hpn (t : ℝ) : 0 ≤ p t := Real.sqrt_nonneg _
  have hfn (t : ℝ) : 0 ≤ f t := Real.sqrt_nonneg _
  have hhn (t : ℝ) : 0 ≤ h t := Real.sqrt_nonneg _
  have hf : ContinuousOn f (Icc (ε ^ 2 * R₀) s) :=
    boot_norm_continuousOn hd hρ.cont hsource.cont_velocity n
  have hh : ContinuousOn h (Icc (ε ^ 2 * R₀) s) :=
    boot_norm₂_continuousOn hd hρ.cont hsource.cont_gradient n
  have hcmp (t : ℝ) (ht : t ∈ Icc (ε ^ 2 * R₀) s) :=
    hsol.energy_comparable (μ := μ) hd hbd hρ.cont hρ.nonneg n ha ht
  have henergy (t : ℝ) (ht : t ∈ Ioo (ε ^ 2 * R₀) s) :=
    boot_energy_deriv_source (μ := μ) hd hε ha hc hη hC hCκ hsol hbd hnormal hρ hsource n ht
  -- A pointwise scalar defect integrates against the velocity form.
  have hform {t r : ℝ} (ht : t ∈ Icc (ε ^ 2 * R₀) s) (hr : 0 ≤ r) {α β : ℝ → G → ℝ}
      (hα : Continuous (α t)) (hβ : Continuous (β t))
      (hle : ∀ x, H t < height x → α t x - β t x ≤ c * r) :
      D.velocityForm μ n H height ρ α t - D.velocityForm μ n H height ρ β t ≤
        (Cb + 2 * c) * r * w t ^ 2 := by
    have hwsq : w t ^ 2 = bootIntegral μ n H height ρ t fun x ↦ bootLen (D.W t x) ^ 2 :=
      Real.sq_sqrt (bootIntegral_nonneg hρ.nonneg fun _ ↦ sq_nonneg _)
    have l₁ : Continuous fun x ↦ bootLen (D.W t x) ^ 2 :=
      (continuous_bootLen.comp (boot_slice hsol.cont_W ht)).pow 2
    have hm := bootIntegral_mono (μ := μ) (n := n) hd.height_cont hρ.cont hρ.nonneg hd.compact
      (hd.subset t ht)
      (ψ := fun x ↦ β t x * bootForm (D.S t x) (D.W t x) (D.W t x) +
        2 * c * r * bootLen (D.W t x) ^ 2) (boot_velocity_cont hsol ht hα)
      ((boot_velocity_cont hsol ht hβ).add (l₁.const_mul (2 * c * r))) (fun x hx' ↦ by
        obtain ⟨g₁, g₂⟩ := hbd.form t ht x hx' (D.W t x)
        rw [← sq_bootLen] at g₁ g₂
        have h₀ : 0 ≤ bootForm (D.S t x) (D.W t x) (D.W t x) :=
          (by positivity : 0 ≤ bootLen (D.W t x) ^ 2 / 2).trans g₁
        have h₁ := mul_le_mul_of_nonneg_right (hle x hx') h₀
        have h₂ := mul_le_mul_of_nonneg_left g₂ (mul_nonneg hc hr)
        linarith only [h₁, h₂])
    rw [bootIntegral_add hd.height_cont hρ.cont hd.compact (hd.subset t ht)
      (boot_velocity_cont hsol ht hβ) (l₁.const_mul _), bootIntegral_const_mul, ← hwsq] at hm
    have h₃ : 0 ≤ Cb * r * w t ^ 2 := by positivity
    change D.velocityForm μ n H height ρ α t ≤ D.velocityForm μ n H height ρ β t + _ at hm
    linarith only [hm, h₃]
  have hconst (t r : ℝ) : D.velocityForm μ n H height ρ (fun _ _ ↦ r) t =
      r * D.velocityForm μ n H height ρ (fun _ _ ↦ 1) t := by
    unfold BootChart.velocityForm
    rw [← bootIntegral_const_mul]
    simp only [one_mul]
  have hscale {t : ℝ} (ht : t ∈ Ioo (ε ^ 2 * R₀) s) :
      0 ≤ (1 + Real.log (t / (ε ^ 2 * R₀))) ^ N := by
    have := Real.log_nonneg ((one_le_div ha).mpr ht.1.le)
    positivity
  have hM : 0 ≤ R₀ ^ (1 / 8 : ℝ) := Real.rpow_nonneg hRp.le _
  have hmain := hbound (ι := Unit) hε hR hs hs' (fun _ ↦ D.energy μ n H height ρ)
    (fun _ ↦ deriv (D.energy μ n H height ρ)) (fun _ ↦ D.velocityForm μ n H height ρ D.A)
    (fun _ ↦ D.velocityForm μ n H height ρ D.As)
    (fun _ ↦ D.velocityForm μ n H height ρ fun _ _ ↦ 1)
    (fun _ ↦ D.gradientEnergy μ n H height ρ) (fun _ ↦ w) (fun _ ↦ p) (fun _ ↦ f) (fun _ ↦ h)
    (fun _ ↦ boot_energy_continuousOn hd hρ.cont hsol n)
    (fun _ t ht ↦ by
      obtain ⟨E', hE', _⟩ := henergy t ht
      rw [hE'.deriv]
      exact hE')
    (fun _ ↦ hf) (fun _ ↦ hh)
    (fun _ t ht ↦ ⟨hwn t, hpn t, hfn t, hhn t, by
      have hm := bootIntegral_mono (μ := μ) (n := n) hd.height_cont hρ.cont hρ.nonneg hd.compact
        (hd.subset t ht) (continuous_const (y := (0 : ℝ))) (boot_gradient_cont hsol ht)
        (fun x hx' ↦ Finset.sum_nonneg fun v _ ↦
          (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num)).trans
            (hbd.form t ht x hx' _).1)
      have hz : bootIntegral μ n H height ρ t (fun _ ↦ (0 : ℝ)) = 0 := by
        simp only [bootIntegral, mul_zero, integral_zero]
      rw [hz] at hm
      exact hm⟩)
    (fun _ t ht ↦ ⟨by linarith only [(hcmp t ht).1], (hcmp t ht).2⟩)
    (fun _ t ht ↦ boot_energy_split hd hρ.cont hsol n ht)
    (fun _ t ht ↦ by
      have hL := hscale ht
      have hh := hform (Ioo_subset_Icc_self ht) (α := fun _ _ ↦ t) (β := D.A)
        (r := ε ^ 2 + R₀ ^ (1 / 8 : ℝ) * ε ^ 2 * (1 + Real.log (t / (ε ^ 2 * R₀))) ^ N)
        (by positivity) continuous_const (boot_slice hsol.cont_A (Ioo_subset_Icc_self ht))
        fun x hx' ↦ (hdefect t ht x hx').1
      rw [hconst] at hh
      exact hh)
    (fun _ t ht ↦ by
      have hL := hscale ht
      exact hform (Ioo_subset_Icc_self ht) (α := D.As) (β := fun _ _ ↦ 1)
        (r := ε + R₀ ^ (1 / 8 : ℝ) * ε * (1 + Real.log (t / (ε ^ 2 * R₀))) ^ N / √t +
          R₀ ^ (1 / 8 : ℝ) * ε ^ 2 * (1 + Real.log (t / (ε ^ 2 * R₀))) ^ N)
        (by positivity) (boot_slice hsol.cont_As (Ioo_subset_Icc_self ht)) continuous_const
        fun x hx' ↦ (hdefect t ht x hx').2)
    (fun _ t ht ↦ by
      obtain ⟨E', hE', hle⟩ := henergy t ht
      rw [hE'.deriv]
      have ht₀ : 0 < t := ha.trans ht.1
      have h₀ : 0 ≤ t * w t ^ 2 + p t ^ 2 + w t * p t + ε * w t ^ 2 + w t * f t + p t * h t := by
        have := hwn t
        have := hpn t
        have := hfn t
        have := hhn t
        positivity
      have h₁ : 0 ≤ 2 * c * (t * w t ^ 2 + p t ^ 2 + w t * p t + ε * w t ^ 2 +
          w t * f t + p t * h t) := by positivity
      rw [mul_zero, sub_zero, one_mul] at hle
      refine hle.trans ?_
      change D.velocityForm μ n H height ρ D.As t + Cb * _ ≤ _
      linarith only [h₁])
    ((finite_range _).bddAbove) ((finite_range _).bddAbove)
  simpa only [ciSup_const] using hmain

end NLW
