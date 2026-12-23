module

public import NLW.Scalar.NarrowGapSymbolJets
public import NLW.Scalar.NarrowIntegrated
public import NLW.Scalar.WeylPairOrder

import NLW.Scalar.LevelGapCommutator

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # The narrow Hill pairing at physical frequency

The moving frequency and the fast angle both enter the differentiation of the
test. The principal symbol is the covariant derivative of the resulting Hill
form, with the same physical frequency in the test and in the generator.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Elementwise Topology

namespace NLW

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

private theorem hasDerivAt_profile_along
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : ℝ → ℝ → F} {k θ : ℝ → ℝ} {t k' θ' : ℝ}
    (hs : DifferentiableAt ℝ (Function.uncurry s) (k t, θ t))
    (hk : HasDerivAt k k' t) (hθ : HasDerivAt θ θ' t) :
    HasDerivAt (fun u ↦ s (k u) (θ u))
      (k' • deriv (fun v ↦ s v (θ t)) (k t) + θ' • deriv (s (k t)) (θ t)) t := by
  let D := fderiv ℝ (Function.uncurry s) (k t, θ t)
  have hD : HasFDerivAt (Function.uncurry s) D (k t, θ t) := hs.hasFDerivAt
  have h₁ : HasDerivAt (fun v ↦ s v (θ t)) (D (1, 0)) (k t) := by
    have h := HasFDerivAt.comp_hasDerivAt (k t) hD
      (HasDerivAt.prodMk (hasDerivAt_id (k t)) (hasDerivAt_const (k t) (θ t)))
    exact h
  have h₂ : HasDerivAt (s (k t)) (D (0, 1)) (θ t) := by
    have h := HasFDerivAt.comp_hasDerivAt (θ t) hD
      (HasDerivAt.prodMk (hasDerivAt_const (θ t) (k t)) (hasDerivAt_id (θ t)))
    exact h
  rw [h₁.deriv, h₂.deriv]
  have heq : (k', θ') = k' • ((1 : ℝ), (0 : ℝ)) + θ' • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have h := HasFDerivAt.comp_hasDerivAt t hD (HasDerivAt.prodMk hk hθ)
  change HasDerivAt (fun u ↦ s (k u) (θ u)) (D (k', θ')) t at h
  simpa only [heq, map_add, map_smul] using h

section Symbol

variable {n : ℕ → ℝ} (hn : Tendsto n atTop atTop) {α : ℝ} (hα : 0 < α)
variable (J₀ : ℕ) (w : ℕ → ℝ)
variable {χ ψ : ℝ → ℝ} {S : ℕ → ℝ → ℝ → Mat}

/-- Along a time path the narrow form acquires both the fast angle derivative
and the slow derivative of the center cutoff, frequency cutoff and Hill form. -/
theorem hasDerivAt_narrowGapS_along
    {H k θ : ℝ → ℝ} {t δ k' θ' : ℝ}
    (hH : 0 < H t) (hH₁ : H t < 1)
    (hdH : HasDerivAt H (-δ * H t) t)
    (hdk : HasDerivAt k k' t) (hdθ : HasDerivAt θ θ' t)
    (hχ : Differentiable ℝ χ) (hψ : Differentiable ℝ ψ)
    (hψsupp : ∀ v, narrowWindowB ≤ v → ψ v = 0)
    (hS : ∀ j, DifferentiableAt ℝ (Function.uncurry (S j)) (k t, θ t)) :
    HasDerivAt (fun u ↦ narrowGapS hn hα J₀ w χ ψ S (H u) (k u) (θ u))
      (θ' • narrowGapS hn hα J₀ w χ ψ (fun j v q ↦ deriv (S j v) q) (H t) (k t) (θ t) +
        narrowGapSlowS hn hα J₀ w χ ψ S δ (H t) (k t) k' (θ t)) t := by
  let s := scaledNarrowWindowActive n hn hα J₀ (H t / 2)
  let W (u : ℝ) (j : ℕ) := narrowGapFormWeight χ ψ α (H u) (n j) (w j) (k u)
  have hweight (j : ℕ) := hasDerivAt_narrowGapFormWeight_along (n := n j) (w := w j)
    hα hH hH₁ hdH hdk (hχ _) (hψ _)
  have hfreeze (angle : ℝ → ℝ) :
      (fun u ↦ narrowGapS hn hα J₀ w χ ψ S (H u) (k u) (angle u)) =ᶠ[𝓝 t]
      (fun u ↦ ∑ j ∈ s, W u j • S j (k u) (angle u)) := by
    have heq := narrow_active_sum_eventuallyEq hn hα J₀ hdH.continuousAt
      (show 0 < H t / 2 by positivity) (show H t / 2 < H t by linarith) hH₁
      (ψ := fun v ↦ ψ v ^ 2) (fun v hv ↦ by rw [hψsupp v hv, zero_pow (by decide)])
      (fun u j ↦ ((w j ^ 5)⁻¹ * χ ((k u - n j) / w j) ^ 2) • S j (k u) (angle u))
    simpa only [s, W, narrowGapS, narrowGapFormWeight, smul_smul, div_eq_mul_inv, mul_assoc]
      using heq
  have hpart (j : ℕ) : DifferentiableAt ℝ (fun v ↦ S j v (θ t)) (k t) := by
    have hd := HasFDerivAt.comp_hasDerivAt (k t) (hS j).hasFDerivAt
      (HasDerivAt.prodMk (hasDerivAt_id (k t)) (hasDerivAt_const (k t) (θ t)))
    exact hd.differentiableAt
  have hslow := hasDerivAt_narrowGapSlowS hn hα J₀ w hH hH₁ hdH hdk hχ hψ hψsupp hpart
  have hfreezeSlow := HasDerivAt.fun_sum (u := s) (fun j _ ↦
    (hweight j).smul ((hpart j).hasDerivAt.scomp t hdk))
  have hslowEq := (hfreezeSlow.congr_of_eventuallyEq (hfreeze fun _ ↦ θ t)).unique hslow
  have hsum := HasDerivAt.fun_sum (u := s) (fun j _ ↦
    (hweight j).smul (hasDerivAt_profile_along (hS j) hdk hdθ))
  apply (hsum.congr_of_eventuallyEq (hfreeze θ)).congr_deriv
  rw [← hslowEq]
  have hangle :
      narrowGapS hn hα J₀ w χ ψ (fun j v q ↦ deriv (S j v) q) (H t) (k t) (θ t) =
        ∑ j ∈ s, W t j • deriv (S j (k t)) (θ t) := by
    have heq := narrow_active_sum_eventuallyEq hn hα J₀ hdH.continuousAt
      (show 0 < H t / 2 by positivity) (show H t / 2 < H t by linarith) hH₁
      (ψ := fun v ↦ ψ v ^ 2) (fun v hv ↦ by rw [hψsupp v hv, zero_pow (by decide)])
      (fun u j ↦ ((w j ^ 5)⁻¹ * χ ((k u - n j) / w j) ^ 2) • deriv (S j (k u)) (θ t))
    simpa only [s, W, narrowGapS, narrowGapFormWeight, smul_smul, div_eq_mul_inv, mul_assoc]
      using heq.eq_of_nhds
  rw [hangle, Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_add, smul_comm θ' (W t j)]
  dsimp only [W, Function.comp_apply]
  ac_rfl

/-- Differentiate the test along a physical covector path using the quadratic
metric rate. Covector velocity equal to minus the scale rate times the covector
gives the differentiation at fixed unscaled Fourier frequency. -/
theorem hasDerivAt_narrowGapS_physical
    {d : ℕ} {H θ : ℝ → ℝ} {b : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {z : ℝ → Fin d → ℝ} {b' L : Matrix (Fin d) (Fin d) ℝ} {t δ : ℝ}
    (hH : 0 < H t) (hH₁ : H t < 1)
    (hdH : HasDerivAt H (-δ * H t) t) (hdθ : HasDerivAt θ (H t)⁻¹ t)
    (hb : ∀ i j, HasDerivAt (fun u ↦ b u i j) (b' i j) t)
    (hz : ∀ i, HasDerivAt (fun u ↦ z u i) ((L *ᵥ z t) i) t)
    (hpos : 0 ≤ ∑ i, ∑ j, b t i j * z t i * z t j)
    (hχ : Differentiable ℝ χ) (hψ : Differentiable ℝ ψ)
    (hψsupp : ∀ v, narrowWindowB ≤ v → ψ v = 0)
    (hS : ∀ j, DifferentiableAt ℝ (Function.uncurry (S j))
      (narrowGapFrequency b (H t) t (z t), θ t)) :
    let k u := narrowGapFrequency b (H u) u (z u)
    let T := (1 / 2 : ℝ) • (b' + Lᵀ * b t + b t * L)
    HasDerivAt (fun u ↦ narrowGapS hn hα J₀ w χ ψ S (H u) (k u) (θ u))
      ((H t)⁻¹ • narrowGapS hn hα J₀ w χ ψ (fun j v q ↦ deriv (S j v) q) (H t) (k t) (θ t) +
        narrowGapSlowS hn hα J₀ w χ ψ S δ (H t) (k t)
          (k t * narrowGapQuadraticLogRate b (fun _ ↦ T) δ (H t) t (z t)) (θ t)) t := by
  exact hasDerivAt_narrowGapS_along hn hα J₀ w hH hH₁ hdH
    (hasDerivAt_narrowGapFrequency_quadratic_rate hH hdH hb hz hpos) hdθ hχ hψ hψsupp hS


/-- At fixed unscaled Fourier frequency the metric rate uses half the metric
time derivative minus the scale rate times the metric. This is the slow
derivative before the separate Weyl drift commutator is added. -/
theorem hasDerivAt_narrowGapS_fixed_frequency
    {d : ℕ} {H θ : ℝ → ℝ} {b : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {ξ : Fin d → ℝ} {b' : Matrix (Fin d) (Fin d) ℝ} {t δ : ℝ}
    (hH : 0 < H t) (hH₁ : H t < 1)
    (hdH : HasDerivAt H (-δ * H t) t) (hdθ : HasDerivAt θ (H t)⁻¹ t)
    (hb : ∀ i j, HasDerivAt (fun u ↦ b u i j) (b' i j) t)
    (hpos : ∀ z : Fin d → ℝ, 0 ≤ ∑ i, ∑ j, b t i j * z i * z j)
    (hχ : Differentiable ℝ χ) (hψ : Differentiable ℝ ψ)
    (hψsupp : ∀ v, narrowWindowB ≤ v → ψ v = 0)
    (hS : ∀ j, DifferentiableAt ℝ (Function.uncurry (S j))
      (narrowGapFrequency b (H t) t (H t • ξ), θ t)) :
    let k u := narrowGapFrequency b (H u) u (H u • ξ)
    let τ := (1 / 2 : ℝ) • b' - δ • b t
    HasDerivAt (fun u ↦ narrowGapS hn hα J₀ w χ ψ S (H u) (k u) (θ u))
      ((H t)⁻¹ • narrowGapS hn hα J₀ w χ ψ (fun j v q ↦ deriv (S j v) q) (H t) (k t) (θ t) +
        narrowGapSlowS hn hα J₀ w χ ψ S δ (H t) (k t)
          (k t * narrowGapQuadraticLogRate b (fun _ ↦ τ) δ (H t) t (H t • ξ)) (θ t)) t := by
  dsimp only
  let L : Matrix (Fin d) (Fin d) ℝ := (-δ) • 1
  have hz i : HasDerivAt (fun u ↦ (H u • ξ) i) ((L *ᵥ (H t • ξ)) i) t := by
    simpa only [L, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, mul_assoc]
      using hdH.mul_const (ξ i)
  have hτ : (1 / 2 : ℝ) • (b' + Lᵀ * b t + b t * L) = (1 / 2 : ℝ) • b' - δ • b t := by
    ext i j
    simp only [L, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      smul_eq_mul]
    ring
  have h := hasDerivAt_narrowGapS_physical hn hα J₀ w hH hH₁ hdH hdθ hb hz
    (hpos (H t • ξ)) hχ hψ hψsupp hS
  dsimp only at h
  rwa [hτ] at h

/-- At the physical frequency the fast test derivative and the two Hill
products sum to the positive principal symbol. The same frequency appears in
the localization multiplier and in the generator. -/
theorem narrowGap_physical_principal_symbols
    {Y : Type*} {d : ℕ} {b : Y → Matrix (Fin d) (Fin d) ℝ}
    {V : ℝ → ℝ} {H θ c : ℝ}
    (hχ : ∀ x, 3 ≤ |x| → χ x = 0) (hw : ∀ j, 0 < w j)
    (hdisj : Pairwise fun i j ↦
      Disjoint (Icc (n i - 4 * w i) (n i + 4 * w i)) (Icc (n j - 4 * w j) (n j + 4 * w j)))
    (hgap : ∀ j k, k ∈ Icc (n j - 4 * w j) (n j + 4 * w j) →
      DifferentiableAt ℝ (S j k) θ ∧ (∀ t, (S j k t).IsSymm) ∧
      ∀ x : Fin 2 → ℝ, c * w j * ‖WithLp.toLp 2 x‖ ^ 2 ≤
        x ⬝ᵥ (hillFormCovariantDerivative V (S j k) k θ *ᵥ x))
    (y : Y) (z : Fin d → ℝ) :
    let k := narrowGapFrequency b H y z
    let A := scaledHillGenerator k (V θ)
    let q := narrowGapS hn hα J₀ w χ ψ S H k θ
    let qθ := narrowGapS hn hα J₀ w χ ψ (fun j u t ↦ deriv (S j u) t) H k θ
    let g := narrowGapG hn hα J₀ w χ ψ V S H k θ
    g = qθ + Aᵀ * q + q * A ∧
      (g - (c * narrowGapQ hn hα J₀ w χ ψ H k ^ 2) • (1 : Mat)).PosSemidef := by
  dsimp only
  let k := narrowGapFrequency b H y z
  have hdiff (j : ℕ) (_ : j ∈ scaledNarrowWindowActive n hn hα J₀ H)
      (hj : narrowGapFormWeight χ ψ α H (n j) (w j) k ≠ 0) :
      DifferentiableAt ℝ (S j k) θ := by
    have hlt : |(k - n j) / w j| < 3 := lt_of_not_ge fun h ↦
      hj (by rw [narrowGapFormWeight, hχ _ h, zero_pow (by decide), mul_zero])
    rw [abs_div, abs_of_pos (hw j), div_lt_iff₀ (hw j)] at hlt
    obtain ⟨hl, hr⟩ := abs_lt.mp hlt
    exact (hgap j k ⟨by linarith only [hl, hw j], by linarith only [hr, hw j]⟩).1
  have heq := narrowGapG_eq_hillFormCovariantDerivative hn hα J₀ w χ ψ V hdiff
  rw [hillFormCovariantDerivative, (hasDerivAt_narrowGapS_angle hn hα J₀ w χ ψ hdiff).deriv] at heq
  exact ⟨heq, narrowGapG_sub_sq_posSemidef hn hα J₀ hχ hw hdisj (fun j ↦ hgap j k)⟩

end Symbol

/-- One entry of a semiclassical composition differs from the unshifted
principal product by a Fourier shift integral of order one in the scale.
The two symbol losses give the exponent used in the integrated estimate. -/
theorem memLp_narrow_weyl_product_remainder
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {q f : Space → Space → ℂ} {u : Space → ℂ} {H D E : ℝ}
    (hH : 0 < H) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hq : Measurable (Function.uncurry q)) (hf : Measurable (Function.uncurry f))
    (hq₀ : ∀ p x, ‖q p x‖ ≤ D * H ^ (-(1 / 100 : ℝ)))
    (hf₀ : ∀ p x, ‖f p x‖ ≤ E * H ^ (-(1 / 100 : ℝ)))
    (hq₁ : ∀ p x y, ‖q p x - q p y‖ ≤ H * (D * H ^ (-(1 / 100 : ℝ))) * ‖x - y‖)
    (hf₁ : ∀ p x y, ‖f p x - f p y‖ ≤ H * (E * H ^ (-(1 / 100 : ℝ))) * ‖x - y‖)
    (hm : Integrable (fun p : Space × Space ↦ ‖p.1‖ + ‖p.2‖) (μ.prod ν))
    (hu : Measurable u) (hu₂ : MemLp u 2 volume) :
    let e := weylPairIntegral μ ν
      (fun p x ↦ weylComposeAmplitude q f p.1 p.2 x - q p.1 x * f p.2 x) u
    MemLp e 2 volume ∧ lpNorm e 2 volume ≤
      (D * E / 2) * H ^ (1 - 2 / 100 : ℝ) *
        (∫ p : Space × Space, ‖p.1‖ + ‖p.2‖ ∂(μ.prod ν)) * lpNorm u 2 volume := by
  intro e
  let C := (D * E / 2) * H ^ (1 - 2 / 100 : ℝ)
  let B (p : Space × Space) := C * (‖p.1‖ + ‖p.2‖)
  let s (p : Space × Space) := p.1 + p.2
  let m (xp : Space × (Space × Space)) := xp.1 - (1 / 2 : ℝ) • s xp.2
  let K (x : Space) (p : Space × Space) :=
    (weylComposeAmplitude q f p.1 p.2 (m (x, p)) -
      q p.1 (m (x, p)) * f p.2 (m (x, p))) * u (x - s p)
  have hs : Measurable s := measurable_fst.add measurable_snd
  have hB : Measurable B := measurable_const.mul (measurable_fst.norm.add measurable_snd.norm)
  have hp : Measurable (fun xp : Space × (Space × Space) ↦ xp.2.1) :=
    measurable_fst.comp measurable_snd
  have hr : Measurable (fun xp : Space × (Space × Space) ↦ xp.2.2) :=
    measurable_snd.comp measurable_snd
  have hm' : Measurable m := measurable_fst.sub ((measurable_const (a := (1 / 2 : ℝ))).smul (hs.comp measurable_snd))
  have hK : Measurable (Function.uncurry K) := by
    change Measurable (fun xp : Space × (Space × Space) ↦
      (q xp.2.1 (m xp + (1 / 2 : ℝ) • xp.2.2) * f xp.2.2 (m xp - (1 / 2 : ℝ) • xp.2.1) -
        q xp.2.1 (m xp) * f xp.2.2 (m xp)) * u (xp.1 - s xp.2))
    exact (((hq.comp (hp.prodMk (hm'.add ((measurable_const (a := (1 / 2 : ℝ))).smul hr)))).mul
      (hf.comp (hr.prodMk (hm'.sub ((measurable_const (a := (1 / 2 : ℝ))).smul hp))))).sub
      ((hq.comp (hp.prodMk hm')).mul (hf.comp (hr.prodMk hm')))).mul
      (hu.comp (measurable_fst.sub (hs.comp measurable_snd)))
  have hdom x p : ‖K x p‖ ≤ B p * ‖u (x - s p)‖ := by
    have h := norm_weyl_pair_cutoff_product_remainder_le
      (a := fun l v ↦ q l.1 v) (χ := f)
      (B := fun _ ↦ D * H ^ (-(1 / 100 : ℝ))) (C := fun _ ↦ D * H ^ (-(1 / 100 : ℝ)))
      (fun l v ↦ hq₀ l.1 v) hf₀ (fun l v v' ↦ hq₁ l.1 v v') hf₁
      (p.1, 0) p.2 (m (x, p))
    simp only [weylPairCutoffProductRemainder, add_zero] at h
    have hrate : H * (H ^ (-(1 / 100 : ℝ)) * H ^ (-(1 / 100 : ℝ))) =
        H ^ (1 - 2 / 100 : ℝ) := by
      rw [show (1 - 2 / 100 : ℝ) = 1 + (-(1 / 100) + -(1 / 100)) by norm_num,
        Real.rpow_add hH, Real.rpow_one, Real.rpow_add hH]
    have heq : H * (E * H ^ (-(1 / 100 : ℝ))) *
        (D * H ^ (-(1 / 100 : ℝ)) * ‖p.2‖ + D * H ^ (-(1 / 100 : ℝ)) * ‖p.1‖) / 2 = B p := by
      rw [show B p = (D * E / 2) *
          (H * (H ^ (-(1 / 100 : ℝ)) * H ^ (-(1 / 100 : ℝ)))) * (‖p.1‖ + ‖p.2‖) by
        rw [hrate]]
      ring
    rw [heq] at h
    dsimp only [K, weylComposeAmplitude]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  obtain ⟨_, he, hn⟩ := memLp_integral_of_norm_le_parametric_shift hs hK hB
    (hm.const_mul C) (fun p ↦ by dsimp only [B, C]; positivity) hu hu₂ hdom
  have hmass : (∫ p, B p ∂(μ.prod ν)) =
      C * ∫ p : Space × Space, ‖p.1‖ + ‖p.2‖ ∂(μ.prod ν) := integral_const_mul ..
  rw [hmass] at hn
  exact ⟨he, hn⟩


section Pairing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

local notation "Op" => E →L[ℂ] E
local notation "μ[" a "," b "]" => volume.restrict (Ioc a b)
local notation "⟪" u ", " v "⟫" => inner ℂ u v


omit [CompleteSpace E] in
/-- A continuous Weyl realization on a normed symbol space transports the
pointwise narrow-test derivative to the operator derivative. The symbol curve
is differentiable in the symbol norm, and point evaluations identify its
derivative through the fast and slow terms. -/
theorem hasDerivAt_narrow_test_quantization
    {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (eval : ι → X →L[ℝ] Mat)
    (hext : ∀ {x y : X}, (∀ i, eval i x = eval i y) → x = y)
    (W : X →L[ℝ] Op) {q : ℝ → X} {a H : ℝ} {qθ qslow : X}
    (hd : DifferentiableAt ℝ q a)
    (hpoint : ∀ i, HasDerivAt (fun t ↦ eval i (q t))
      (H⁻¹ • eval i qθ + eval i qslow) a) :
    HasDerivAt (fun t ↦ W (q t)) (H⁻¹ • W qθ + W qslow) a := by
  have heq : deriv q a = H⁻¹ • qθ + qslow := by
    apply hext
    intro i
    have h := HasFDerivAt.comp_hasDerivAt a (eval i).hasFDerivAt hd.hasDerivAt
    rw [map_add, map_smul]
    exact h.unique (hpoint i)
  have h : HasDerivAt (fun t ↦ W (q t)) (W (deriv q a)) a :=
    HasFDerivAt.comp_hasDerivAt a W.hasFDerivAt hd.hasDerivAt
  rw [heq, W.map_add, W.map_smul] at h
  exact h

/-- The two Weyl composition errors enter the principal defect with their
original signs. The fast derivative carries no composition error. -/
theorem narrow_principal_defect_eq {A S T G P₁ P₂ : Op} (hG : G = T + P₁ + P₂) :
    T + A.adjoint.comp S + S.comp A - G =
      (A.adjoint.comp S - P₁) + (S.comp A - P₂) := by
  rw [hG]
  abel

omit [CompleteSpace E] in
/-- The scalar transport symbol commutes pointwise with the matrix test.
The actual drift commutator therefore consists of the two Weyl product errors. -/
theorem narrow_drift_commutator_eq (B S P : Op) :
    S.comp B - B.comp S = (S.comp B - P) - (B.comp S - P) := by abel

/-- The integrated principal estimate and the sharp lower bound give the
spacetime narrow-window energy estimate. The input product errors are the
separate Weyl products, with the same pointwise product used in both drift
terms. -/
theorem narrow_integrated_energy_of_weyl_products {a b h c : ℝ}
    (hab : a ≤ b) (hh : h ≤ 1) (hc : 0 < c)
    {H H' : ℝ → ℝ} {Z F : ℝ → E}
    {A B S T R G Q Q₂ P₁ P₂ P₀ : ℝ → Op}
    {CH Cₛ Cᵣ Cₐ Cᵦ Cg Cq K : ℝ}
    (hCH : 0 ≤ CH) (hCₛ : 0 ≤ Cₛ) (hCᵣ : 0 ≤ Cᵣ) (hCₐ : 0 ≤ Cₐ)
    (hCᵦ : 0 ≤ Cᵦ) (hCg : 0 ≤ Cg) (hCq : 0 ≤ Cq)
    (hH : ∀ t ∈ uIcc a b, HasDerivAt H (H' t) t)
    (hHpos : ∀ t ∈ uIcc a b, 0 < H t)
    (hHh : ∀ t ∈ uIcc a b, H t ≤ h)
    (hH' : ∀ t ∈ Ioc a b, |H' t| ≤ CH * H t)
    (hZ : ∀ t ∈ uIcc a b, HasDerivAt Z ((H t)⁻¹ • (A t + B t) (Z t) + F t) t)
    (hS : ∀ t ∈ uIcc a b, HasDerivAt S ((H t)⁻¹ • T t + R t) t)
    (hleft : ⟪Z a, H a • S a (Z a)⟫ = 0)
    (hright : ⟪Z b, H b • S b (Z b)⟫ = 0)
    (hB : ∀ t ∈ Ioc a b, (B t).adjoint = -B t)
    (hSq : ∀ t ∈ Ioc a b, (Q t).adjoint = Q t)
    (hSbound : ∀ t ∈ Ioc a b, ‖S t‖ ≤ Cₛ * H t ^ (-(1 / 100 : ℝ)))
    (hRbound : ∀ t ∈ Ioc a b, ‖R t‖ ≤ Cᵣ * H t ^ (-(1 / 100 : ℝ)))
    (hHm : AEStronglyMeasurable H (μ[a,b])) (hH'm : AEStronglyMeasurable H' (μ[a,b]))
    (hSm : AEStronglyMeasurable S (μ[a,b])) (hRm : AEStronglyMeasurable R (μ[a,b]))
    (hQm : AEStronglyMeasurable (fun t ↦ Q t (Z t)) (μ[a,b]))
    (hZ₂ : MemLp Z 2 (μ[a,b])) (hF₂ : MemLp F 2 (μ[a,b]))
    (hG₂ : MemLp (fun t ↦ G t (Z t)) 2 (μ[a,b]))
    (hZbound : lpNorm Z 2 (μ[a,b]) ≤ K) (hFbound : lpNorm F 2 (μ[a,b]) ≤ K)
    (hG : ∀ t, G t = T t + P₁ t + P₂ t)
    (hprod₁m : AEStronglyMeasurable (fun t ↦ (A t).adjoint.comp (S t) - P₁ t) (μ[a,b]))
    (hprod₂m : AEStronglyMeasurable (fun t ↦ (S t).comp (A t) - P₂ t) (μ[a,b]))
    (hprod₃m : AEStronglyMeasurable (fun t ↦ (S t).comp (B t) - P₀ t) (μ[a,b]))
    (hprod₄m : AEStronglyMeasurable (fun t ↦ (B t).comp (S t) - P₀ t) (μ[a,b]))
    (hprod₁ : ∀ t ∈ Ioc a b,
      ‖(A t).adjoint.comp (S t) - P₁ t‖ ≤ Cₐ * H t ^ (1 - 2 / 100 : ℝ))
    (hprod₂ : ∀ t ∈ Ioc a b,
      ‖(S t).comp (A t) - P₂ t‖ ≤ Cₐ * H t ^ (1 - 2 / 100 : ℝ))
    (hprod₃ : ∀ t ∈ Ioc a b,
      ‖(S t).comp (B t) - P₀ t‖ ≤ Cᵦ * H t ^ (1 - 2 / 100 : ℝ))
    (hprod₄ : ∀ t ∈ Ioc a b,
      ‖(B t).comp (S t) - P₀ t‖ ≤ Cᵦ * H t ^ (1 - 2 / 100 : ℝ))
    (hgard : ∀ t ∈ Ioc a b,
      -(Cg * H t ^ (1 - 1 / 100 : ℝ) * ‖Z t‖ ^ 2) ≤
        (⟪Z t, (G t - c • Q₂ t) (Z t)⟫).re)
    (hsquare : ∀ t ∈ Ioc a b, ‖Q₂ t - (Q t).comp (Q t)‖ ≤ Cq * H t ^ (1 - 2 / 100 : ℝ)) :
    let C := (2 * Cₐ + 2 * Cᵦ + Cᵣ + (CH + 3) * Cₛ) * K ^ 2
    ‖∫ t in a..b, ⟪Z t, G t (Z t)⟫‖ ≤ C * h ^ (1 / 2 : ℝ) ∧
      MemLp (fun t ↦ Q t (Z t)) 2 (μ[a,b]) ∧
      (∫ t in a..b, ‖Q t (Z t)‖ ^ 2) ≤
        ((C + (Cg + c * Cq) * K ^ 2) / c) * h ^ (1 / 2 : ℝ) := by
  intro C
  have hdef (t : ℝ) := narrow_principal_defect_eq (A := A t) (S := S t) (hG t)
  have hdrift (t : ℝ) := narrow_drift_commutator_eq (B t) (S t) (P₀ t)
  have hpair := norm_integral_narrow_principal_le hab hh hCH hCₛ hCᵣ
    (mul_nonneg zero_le_two hCₐ) (mul_nonneg zero_le_two hCᵦ)
    hH hHpos hHh hH' hZ hS hleft hright hB hSbound hRbound hHm hH'm hSm hRm
    hZ₂ hF₂ hG₂ hZbound hFbound
  dsimp only at hpair
  have hprin : ‖∫ t in a..b, ⟪Z t, G t (Z t)⟫‖ ≤ C * h ^ (1 / 2 : ℝ) := by
    apply hpair
    · simpa only [hdef, ← Pi.add_def] using hprod₁m.add hprod₂m
    · simpa only [hdrift, ← Pi.sub_def] using hprod₃m.sub hprod₄m
    · intro t ht
      rw [hdef, mul_assoc, two_mul]
      exact (norm_add_le _ _).trans (add_le_add (hprod₁ t ht) (hprod₂ t ht))
    · intro t ht
      rw [hdrift, mul_assoc, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hprod₃ t ht) (hprod₄ t ht))
  have hh₀ := ((hHpos b right_mem_uIcc).le.trans (hHh b right_mem_uIcc))
  have hscale t (ht : t ∈ Ioc a b) : 0 < H t ∧ H t ≤ h :=
    let ht' := Icc_subset_uIcc (Ioc_subset_Icc_self ht)
    ⟨hHpos t ht', hHh t ht'⟩
  exact ⟨hprin, narrow_integrated_localization hab hh₀ hh hc hCg hCq hscale hZ₂ hZbound
    hG₂ hQm hSq ((integral_re_inner_le_norm_integral_inner hab hZ₂ hG₂).trans hprin) hgard hsquare⟩

/-- The physical narrow-window estimate for a Weyl realization on the indicated
symbols. The realization supplies separate product errors and the positive-symbol
lower bound. The principal operator and the square comparison use exactly
the moving physical frequency. -/
theorem narrow_physical_integrated_energy
    {Y : Type*} {d : ℕ} {n : ℕ → ℝ} (hn : Tendsto n atTop atTop)
    {α : ℝ} (hα : 0 < α) (J₀ : ℕ) {w : ℕ → ℝ}
    {χ ψ V : ℝ → ℝ} {Sj : ℕ → ℝ → ℝ → Mat}
    {a b h c δ : ℝ} (hab : a ≤ b) (hh : h ≤ 1) (hc : 0 < c)
    {H θ : ℝ → ℝ} {g : ℝ → Y → Matrix (Fin d) (Fin d) ℝ}
    {Z F : ℝ → E} {A B : ℝ → Op}
    (drift : ℝ → Y × (Fin d → ℝ) → ℝ)
    (W : ℝ → ((Y × (Fin d → ℝ) → Mat) →ₗ[ℝ] Op))
    (hχ : ∀ x, 3 ≤ |x| → χ x = 0) (hw : ∀ j, 0 < w j)
    (hdisj : Pairwise fun i j ↦
      Disjoint (Icc (n i - 4 * w i) (n i + 4 * w i)) (Icc (n j - 4 * w j) (n j + 4 * w j)))
    (hgap : ∀ t j k, k ∈ Icc (n j - 4 * w j) (n j + 4 * w j) →
      DifferentiableAt ℝ (Sj j k) (θ t) ∧ (∀ u, (Sj j k u).IsSymm) ∧
      ∀ x : Fin 2 → ℝ, c * w j * ‖WithLp.toLp 2 x‖ ^ 2 ≤
        x ⬝ᵥ (hillFormCovariantDerivative V (Sj j k) k (θ t) *ᵥ x))
    {Cₛ Cᵣ Cₐ Cᵦ Cg Cq K : ℝ}
    (hCₛ : 0 ≤ Cₛ) (hCᵣ : 0 ≤ Cᵣ) (hCₐ : 0 ≤ Cₐ)
    (hCᵦ : 0 ≤ Cᵦ) (hCg : 0 ≤ Cg) (hCq : 0 ≤ Cq)
    (hH : ∀ t ∈ uIcc a b, HasDerivAt H (-δ * H t) t)
    (hHpos : ∀ t ∈ uIcc a b, 0 < H t) (hHh : ∀ t ∈ uIcc a b, H t ≤ h)
    (hZ : ∀ t ∈ uIcc a b, HasDerivAt Z ((H t)⁻¹ • (A t + B t) (Z t) + F t) t)
    (hB : ∀ t ∈ Ioc a b, (B t).adjoint = -B t)
    (hHm : AEStronglyMeasurable H (μ[a,b]))
    (hZ₂ : MemLp Z 2 (μ[a,b])) (hF₂ : MemLp F 2 (μ[a,b]))
    (hZbound : lpNorm Z 2 (μ[a,b]) ≤ K) (hFbound : lpNorm F 2 (μ[a,b]) ≤ K) :
    let k t (x : Y × (Fin d → ℝ)) := narrowGapFrequency (g t) (H t) x.1 x.2
    let q t x := narrowGapS hn hα J₀ w χ ψ Sj (H t) (k t x) (θ t)
    let qθ t x := narrowGapS hn hα J₀ w χ ψ (fun j v u ↦ deriv (Sj j v) u) (H t) (k t x) (θ t)
    let τ t y := (1 / 2 : ℝ) • deriv (fun u ↦ g u y) t - δ • g t y
    let qslow t x := narrowGapSlowS hn hα J₀ w χ ψ Sj δ (H t) (k t x)
      (k t x * narrowGapQuadraticLogRate (g t) (τ t) δ (H t) x.1 x.2) (θ t)
    let l t x := narrowGapG hn hα J₀ w χ ψ V Sj (H t) (k t x) (θ t)
    let m t x := narrowGapQ hn hα J₀ w χ ψ (H t) (k t x)
    let Q t := W t (fun x ↦ m t x • (1 : Mat))
    let Q₂ t := W t (fun x ↦ m t x ^ 2 • (1 : Mat))
    let S t := W t (q t)
    let T t := W t (qθ t)
    let R t := W t (qslow t)
    let G t := W t (l t)
    let P₁ t := W t (fun x ↦ (scaledHillGenerator (k t x) (V (θ t)))ᵀ * q t x)
    let P₂ t := W t (fun x ↦ q t x * scaledHillGenerator (k t x) (V (θ t)))
    let P₀ t := (-Complex.I) • W t (fun x ↦ drift t x • q t x)
    let e₁ t := (A t).adjoint.comp (S t) - P₁ t
    let e₂ t := (S t).comp (A t) - P₂ t
    let e₃ t := (S t).comp (B t) - P₀ t
    let e₄ t := (B t).comp (S t) - P₀ t
    let C := (2 * Cₐ + 2 * Cᵦ + Cᵣ + (|δ| + 3) * Cₛ) * K ^ 2
    (∀ t ∈ uIcc a b, HasDerivAt S ((H t)⁻¹ • T t + R t) t) →
    ⟪Z a, H a • S a (Z a)⟫ = 0 → ⟪Z b, H b • S b (Z b)⟫ = 0 →
    (∀ t ∈ Ioc a b, (Q t).adjoint = Q t) →
    (∀ t ∈ Ioc a b, ‖S t‖ ≤ Cₛ * H t ^ (-(1 / 100 : ℝ))) →
    (∀ t ∈ Ioc a b, ‖R t‖ ≤ Cᵣ * H t ^ (-(1 / 100 : ℝ))) →
    AEStronglyMeasurable S (μ[a,b]) → AEStronglyMeasurable R (μ[a,b]) →
    AEStronglyMeasurable (fun t ↦ Q t (Z t)) (μ[a,b]) →
    MemLp (fun t ↦ G t (Z t)) 2 (μ[a,b]) →
    AEStronglyMeasurable e₁ (μ[a,b]) → AEStronglyMeasurable e₂ (μ[a,b]) →
    AEStronglyMeasurable e₃ (μ[a,b]) → AEStronglyMeasurable e₄ (μ[a,b]) →
    (∀ t ∈ Ioc a b, ‖e₁ t‖ ≤ Cₐ * H t ^ (1 - 2 / 100 : ℝ)) →
    (∀ t ∈ Ioc a b, ‖e₂ t‖ ≤ Cₐ * H t ^ (1 - 2 / 100 : ℝ)) →
    (∀ t ∈ Ioc a b, ‖e₃ t‖ ≤ Cᵦ * H t ^ (1 - 2 / 100 : ℝ)) →
    (∀ t ∈ Ioc a b, ‖e₄ t‖ ≤ Cᵦ * H t ^ (1 - 2 / 100 : ℝ)) →
    (∀ t ∈ Ioc a b, (∀ x, (l t x - (c * m t x ^ 2) • (1 : Mat)).PosSemidef) →
      ∀ u, -(Cg * H t ^ (1 - 1 / 100 : ℝ)) * ‖u‖ ^ 2 ≤
        (⟪u, W t (fun x ↦ l t x - (c * m t x ^ 2) • (1 : Mat)) u⟫).re) →
    (∀ t ∈ Ioc a b, ‖Q₂ t - (Q t).comp (Q t)‖ ≤ Cq * H t ^ (1 - 2 / 100 : ℝ)) →
    ‖∫ t in a..b, ⟪Z t, G t (Z t)⟫‖ ≤ C * h ^ (1 / 2 : ℝ) ∧
      MemLp (fun t ↦ Q t (Z t)) 2 (μ[a,b]) ∧
      (∫ t in a..b, ‖Q t (Z t)‖ ^ 2) ≤
        ((C + (Cg + c * Cq) * K ^ 2) / c) * h ^ (1 / 2 : ℝ) := by
  intro k q qθ τ qslow l m Q Q₂ S T R G P₁ P₂ P₀ e₁ e₂ e₃ e₄ C
    hS hleft hright hQ hSn hRn hSm hRm hQm hG₂ he₁m he₂m he₃m he₄m he₁ he₂ he₃ he₄ hpos hsq
  have hsymbol t (x : Y × (Fin d → ℝ)) :=
    narrowGap_physical_principal_symbols hn hα J₀ w
      (b := g t) (H := H t) (θ := θ t) (ψ := ψ) hχ hw hdisj (hgap t) x.1 x.2
  have hprincipal (t : ℝ) : G t = T t + P₁ t + P₂ t := by
    change W t (l t) = _
    have heq : l t = qθ t + (fun x ↦ (scaledHillGenerator (k t x) (V (θ t)))ᵀ * q t x) +
        (fun x ↦ q t x * scaledHillGenerator (k t x) (V (θ t))) :=
      funext fun x ↦ (hsymbol t x).1
    rw [heq, map_add, map_add]
  have hdiff t : (fun x ↦ l t x - (c * m t x ^ 2) • (1 : Mat)) =
      l t - c • (fun x ↦ m t x ^ 2 • (1 : Mat)) := by
    funext x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_smul]
  have hGard t (ht : t ∈ Ioc a b) := hpos t ht (fun x ↦ (hsymbol t x).2) (Z t)
  have hscale t (ht : t ∈ Ioc a b) : |-δ * H t| ≤ |δ| * H t := by
    rw [abs_mul, abs_neg, abs_of_pos (hHpos t (Icc_subset_uIcc (Ioc_subset_Icc_self ht)))]
  refine narrow_integrated_energy_of_weyl_products hab hh hc (abs_nonneg δ) hCₛ hCᵣ hCₐ hCᵦ
    hCg hCq hH hHpos hHh hscale hZ hS hleft hright hB hQ hSn hRn hHm
    (aestronglyMeasurable_const.mul hHm) hSm hRm hQm hZ₂ hF₂ hG₂ hZbound hFbound
    hprincipal he₁m he₂m he₃m he₄m he₁ he₂ he₃ he₄ ?_ hsq
  intro t ht
  simpa only [hdiff, map_sub, map_smul, neg_mul, G, Q₂] using hGard t ht

end Pairing

end NLW
