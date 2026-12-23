module

public import NLW.Scalar.NonproductSource
public import NLW.Scalar.EncodedOperator
import NLW.Scalar.ConvolutionLinear
import Mathlib.Tactic.Ring

/-! # The nonproduct operator in source coordinates

For a fixed coefficient, the scaled convolution in Section 9.4 gives a continuous real multilinear
map of the fields, with values in the weighted L² coordinates of the source space.
-/

public section

namespace NLW

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The raw Fourier source profile given by the coefficient-initialized convolution
in index order, scaled by the inverse square of the time scale. -/
@[expose] noncomputable def nonproductProfile {l : ℕ} (H : ℝ → ℝ)
    (c : ℝ → Space → ℂ) (q : E → ℝ → Space → ℂ) (u : Fin l → E) (z : ℝ × Space) : ℂ :=
  H z.1 ^ (-2 : ℝ) • (List.ofFn (fun i => q (u i) z.1)).foldl complexConvolution (c z.1) z.2

private theorem fieldConvolution_update_congr_ae_prod {μ : Measure ℝ} {l : ℕ}
    {c x y : ℝ → Space → ℂ} {q : Fin l → ℝ → Space → ℂ} (i : Fin l)
    (hc : Measurable (uncurry c)) (hq : ∀ j, Measurable (uncurry (q j)))
    (hx : Measurable (uncurry x)) (hy : Measurable (uncurry y))
    (hxy : uncurry x =ᵐ[μ.prod volume] uncurry y) :
    (fun z : ℝ × Space =>
      fieldConvolution (c z.1) (update (fun j => q j z.1) i (x z.1)) z.2)
    =ᵐ[μ.prod volume] (fun z =>
      fieldConvolution (c z.1) (update (fun j => q j z.1) i (y z.1)) z.2) := by
  have hupdate (v : ℝ → Space → ℂ) (a : ℝ) :
      (fun j => update q i v j a) = update (fun j => q j a) i (v a) :=
    comp_update (fun f : ℝ → Space → ℂ => f a) q i v
  simp only [← hupdate]
  apply fieldConvolution_congr_ae_prod hc hc
  · intro j
    by_cases hj : j = i
    · simpa only [hj, update_self] using hx
    · simpa only [update_of_ne hj] using hq j
  · intro j
    by_cases hj : j = i
    · simpa only [hj, update_self] using hy
    · simpa only [update_of_ne hj] using hq j
  · exact EventuallyEq.rfl
  · intro j
    by_cases hj : j = i
    · simpa only [hj, update_self] using hxy
    · rw [update_of_ne hj, update_of_ne hj]

section

variable {l p : ℕ} {h δ C t D Cq : ℝ} {K : ℕ → ℝ}
  {levels : ℝ → Finset ℕ} {Δ : ℕ → ℝ → ℝ}
variable (c : ℝ → Space → ℂ) (q : E → ℝ → Space → ℂ)

local notation "𝓜" => (volume.restrict (Ioi t) : Measure ℝ)
local notation "ρ" => Measure.prod 𝓜 (volume : Measure Space)
local notation "H" => (fun a : ℝ => h * Real.exp (-δ * a))
local notation "F₀" => (fun a : ℝ => 100 * δ * a)
local notation "W" => sourcePlusWeight levels K Δ F₀ H C
local notation "f" => sourceFullExponent levels Δ F₀
local notation "T" => nonproductProfile (l := l) H c q
local notation "A" => (2 * ((((p : ℝ) + 1) ^ 4 * D) * ((l : ℝ) + 1)) * Cq ^ l *
  (⨆ a : Ioi t, nonproductWeight h δ l a))

variable (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (ht : 0 ≤ t)
  (hC : 1 ≤ C) (hD : 0 ≤ D) (hl : 2 ≤ l) (hlp : l ≤ p)
  (hK : ∀ i, 0 ≤ K i) (hgap : ∀ i, 10 ^ 5 * (p : ℝ) * C ^ 4 * K i < K (i + 1))
  (hactive : ∀ i, Measurable (fun a => if i ∈ levels a then Δ i a else 0))
  (hc : Measurable (uncurry c)) (hq : ∀ u, Measurable (uncurry (q u)))
  (hqAdd : ∀ (x y : E), uncurry (q (x + y)) =ᵐ[(volume.restrict (Ioi t)).prod volume]
    uncurry (q x) + uncurry (q y))
  (hqSmul : ∀ (r : ℝ) (x : E), uncurry (q (r • x)) =ᵐ[(volume.restrict (Ioi t)).prod volume]
    r • uncurry (q x))
  (hΔ : ∀ᵐ a ∂volume.restrict (Ioi t), ∀ i ∈ levels a, 0 ≤ Δ i a ∧ Δ i a ≤ (δ / 32) * a)
  (hcoeff : ∀ᵐ a ∂volume.restrict (Ioi t),
    let scale := h * Real.exp (-δ * a)
    let v := fun x : Space =>
      (thresholdWeightPlus (levels a) K (fun i => Δ i a) (100 * δ * a) C scale
        (japaneseBracket x) * thresholdD4 scale (japaneseBracket x)) • c a x
    Integrable (c a) ∧ MemLp v 2 volume ∧ lpNorm (c a) 1 volume ≤ D ∧
      lpNorm v 2 volume ≤ D * Real.exp (100 * δ * a))
  (hfields : ∀ (u : E), ∀ᵐ a ∂volume.restrict (Ioi t),
    let scale := h * Real.exp (-δ * a)
    Integrable (q u a) ∧ MemLp (fun x =>
      (thresholdWeightOut (levels a) K (fun i => Δ i a) (100 * δ * a) C scale
        (japaneseBracket x) * thresholdD4 scale (japaneseBracket x)) • q u a x) 2 volume)
  (hmass : ∀ (u : E), MemLp (fun a =>
    Real.exp (100 * δ * a) * (h * Real.exp (-δ * a)) ^ (20 : ℕ) *
      lpNorm (q u a) 1 volume) 2 (volume.restrict (Ioi t)))
  (hweighted : ∀ (u : E), MemLp (fun a =>
    let scale := h * Real.exp (-δ * a)
    lpNorm (fun x => (thresholdWeightOut (levels a) K (fun i => Δ i a) (100 * δ * a)
      C scale (japaneseBracket x) * thresholdD4 scale (japaneseBracket x)) • q u a x)
      2 volume) 2 (volume.restrict (Ioi t)))
  (hmass₂ : ∀ (u : E), lpNorm (fun a =>
    Real.exp (100 * δ * a) * (h * Real.exp (-δ * a)) ^ (20 : ℕ) *
      lpNorm (q u a) 1 volume) 2 (volume.restrict (Ioi t)) ≤ Cq * ‖u‖)
  (hweighted₂ : ∀ (u : E), lpNorm (fun a =>
    let scale := h * Real.exp (-δ * a)
    lpNorm (fun x => (thresholdWeightOut (levels a) K (fun i => Δ i a) (100 * δ * a)
      C scale (japaneseBracket x) * thresholdD4 scale (japaneseBracket x)) • q u a x)
      2 volume) 2 (volume.restrict (Ioi t)) ≤ Cq * ‖u‖)
  (hmassBound : ∀ (u : E), ∀ᵐ a ∂volume.restrict (Ioi t),
    Real.exp (100 * δ * a) * (h * Real.exp (-δ * a)) ^ (20 : ℕ) *
      lpNorm (q u a) 1 volume ≤ Cq * ‖u‖)
  (hcap : ∀ᵐ a ∂volume.restrict (Ioi t), ∀ i ∈ levels a,
    K i ≤ Real.log (h * Real.exp (-δ * a))⁻¹ ^ (1 / 16 : ℝ))

private theorem measurable_nonproductScale : Measurable H := by fun_prop

private theorem measurable_nonproductBase : Measurable F₀ := by fun_prop

include hh hh₁ hδ ht in
private theorem nonproduct_coordinates_pos : ∀ᵐ z ∂ρ, 0 < H z.1 ∧ H z.1 < 1 ∧ 0 < W z := by
  have hfst : QuasiMeasurePreserving Prod.fst ρ 𝓜 := Measure.quasiMeasurePreserving_fst
  have htime : ∀ᵐ a ∂𝓜, a ∈ Ioi t := ae_restrict_mem measurableSet_Ioi
  filter_upwards [hfst.ae htime] with z hz
  have ha : 0 < z.1 := ht.trans_lt hz
  have hexp : Real.exp (-δ * z.1) < 1 :=
    Real.exp_lt_one_iff.mpr (by rw [neg_mul]; exact neg_lt_zero.mpr (mul_pos hδ ha))
  exact ⟨mul_pos hh (Real.exp_pos _), (mul_lt_mul_of_pos_left hexp hh).trans_le
    (by rwa [mul_one]), Real.exp_pos _⟩

include hh hh₁ hδ ht hC hD hl hlp hK hgap hactive hc hq hΔ hcoeff hfields
  hmass hweighted hmass₂ hweighted₂ hmassBound hcap in
omit [NormedSpace ℝ E] in
private theorem nonproduct_profile_estimate (u : Fin l → E) :
    MemLp (sourceX0Profile H W (T u)) 2 ρ ∧
    MemLp (sourceHighProfile H f (T u)) 2 ρ ∧
    sourceX ρ H f W (T u) ≤ A * ∏ i, ‖u i‖ := by
  let fields : Fin l → ℝ → Space → ℂ := fun i => q (u i)
  have hmeas : ∀ i, Measurable (uncurry (fields i)) := fun i => hq (u i)
  have hresult := nonproduct_source_memLp_and_le (h := h) (δ := δ) (C := C) (t := t)
    (D := D) (p := p) (l := l) (levels := levels) (K := K) (Δ := Δ)
    (c := c) (q := fields) (B := fun i => Cq * ‖u i‖)
    hh hh₁ hδ ht hC hD hl hlp hK hgap hactive hc hmeas
  dsimp only [fields] at hresult
  obtain ⟨h0, _, hhigh, hbound⟩ := hresult hΔ hcoeff
    (fun i => hfields (u i)) (fun i => hmass (u i)) (fun i => hweighted (u i))
    (fun i => hmass₂ (u i)) (fun i => hweighted₂ (u i)) (fun i => hmassBound (u i)) hcap
  refine ⟨h0, hhigh, hbound.trans_eq ?_⟩
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

include hc hq hqAdd hcoeff hfields in
omit [NormedSpace ℝ E] in
private theorem nonproductProfile_update_add_ae (u : Fin l → E) (i : Fin l) (x y : E) :
    T (update u i (x + y)) =ᵐ[ρ] T (update u i x) + T (update u i y) := by
  have hcongr := fieldConvolution_update_congr_ae_prod (q := fun j => q (u j)) i hc
    (fun j => hq (u j)) (hq (x + y)) (show Measurable (uncurry (q x + q y)) from
      (hq x).add (hq y)) (hqAdd x y)
  have hlinear := fieldConvolution_update_add_ae_prod (q := fun j => q (u j)) i hc
    (fun j => hq (u j)) (hq x) (hq y) (hcoeff.mono fun _ ha => ha.1)
    (fun j => (hfields (u j)).mono fun _ ha => ha.1)
    ((hfields x).mono fun _ ha => ha.1) ((hfields y).mono fun _ ha => ha.1)
  refine (hcongr.trans hlinear).mono ?_
  intro z hz
  have hupdate (v : E) :
      (fun j => q (update u i v j) z.1) = update (fun j => q (u j) z.1) i (q v z.1) :=
    comp_update (fun v => q v z.1) u i v
  simp only [Pi.add_apply, nonproductProfile, hupdate, ← smul_add]
  exact congrArg (fun v : ℂ => H z.1 ^ (-2 : ℝ) • v) hz

include hc hq hqSmul in
private theorem nonproductProfile_update_smul_ae (u : Fin l → E) (i : Fin l) (r : ℝ) (x : E) :
    T (update u i (r • x)) =ᵐ[ρ] r • T (update u i x) := by
  have hcongr := fieldConvolution_update_congr_ae_prod (q := fun j => q (u j)) i hc
    (fun j => hq (u j)) (hq (r • x)) (show Measurable (uncurry (r • q x)) from
      (measurable_const (a := r)).smul (hq x)) (hqSmul r x)
  have hlinear := fieldConvolution_update_smul_ae_prod (μ := 𝓜)
    (q := fun j => q (u j)) (r := fun _ => r) i measurable_const hc (fun j => hq (u j)) (hq x)
  refine (hcongr.trans hlinear).mono ?_
  intro z hz
  have hupdate (v : E) :
      (fun j => q (update u i v j) z.1) = update (fun j => q (u j) z.1) i (q v z.1) :=
    comp_update (fun v => q v z.1) u i v
  simp only [Pi.smul_apply, nonproductProfile, hupdate]
  rw [smul_comm r (H z.1 ^ (-2 : ℝ))]
  exact congrArg (fun v : ℂ => H z.1 ^ (-2 : ℝ) • v) hz

/-- The continuous real multilinear operator for the fixed coefficient and the jointly measurable
fields of Section 9.4. The field estimates use a single bound proportional to the input norm for the
two time-L² norms and the essential bound for the mass. -/
noncomputable def nonproductOperator :
    ContinuousMultilinearMap ℝ (fun _ : Fin l => E) (Lp ℂ 2 ρ) :=
  sourceEncodedOperator T measurable_nonproductScale
    (measurable_sourceFullExponent levels hactive measurable_nonproductBase)
    (measurable_thresholdWeightPlus_schedule_of_finite_levels levels K C hactive
      measurable_nonproductBase measurable_nonproductScale)
    (nonproduct_coordinates_pos hh hh₁ hδ ht)
    (fun u => by
      obtain ⟨h0, hhigh, _⟩ := nonproduct_profile_estimate c q hh hh₁ hδ ht hC hD
        hl hlp hK hgap hactive hc hq hΔ hcoeff hfields hmass hweighted hmass₂ hweighted₂
        hmassBound hcap u
      exact ⟨h0, hhigh⟩)
    (nonproductProfile_update_add_ae c q hc hq hqAdd hcoeff hfields)
    (nonproductProfile_update_smul_ae c q hc hq hqSmul)
    (fun u => (nonproduct_profile_estimate c q hh hh₁ hδ ht hC hD hl hlp hK hgap
      hactive hc hq hΔ hcoeff hfields hmass hweighted hmass₂ hweighted₂ hmassBound hcap u).2.2)

local notation "operator" => nonproductOperator c q hh hh₁ hδ ht hC hD hl hlp hK hgap hactive
  hc hq hqAdd hqSmul hΔ hcoeff hfields hmass hweighted hmass₂ hweighted₂ hmassBound hcap

/-- The operator norm is bounded by the explicit convolution constant times the
supremum of the nonproduct weight on the time half-line. -/
theorem norm_nonproductOperator_le (hCq : 0 ≤ Cq) : ‖operator‖ ≤ A := by
  unfold nonproductOperator
  apply norm_sourceEncodedOperator_le
  have hS : 0 ≤ ⨆ a : Ioi t, nonproductWeight h δ l a := by
    apply Real.iSup_nonneg
    intro a
    have hHpos : 0 < H a := mul_pos hh (Real.exp_pos _)
    have hexp : Real.exp (-δ * a) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hδ.le) (ht.trans a.property.le))
    have hHle : H a ≤ 1 := (mul_le_of_le_one_right hh.le hexp).trans hh₁
    have hlog : 0 ≤ Real.log (1 / H a) :=
      Real.log_nonneg ((le_div_iff₀ hHpos).2 (by rwa [one_mul]))
    unfold nonproductWeight
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hlog _)
      (Real.rpow_nonneg hHpos.le _)) (Real.exp_pos _).le
  positivity

/-- Decoding the output recovers the inverse-square-scaled convolution almost
everywhere in the restricted time and frequency measure. -/
theorem sourceDecode_nonproductOperator_ae (u : Fin l → E) :
    sourceDecode H f W (operator u) =ᵐ[ρ] T u := by
  unfold nonproductOperator
  exact sourceDecode_sourceEncodedOperator_ae _ _ _ _ _ _ _ _ _ u

end

end NLW
