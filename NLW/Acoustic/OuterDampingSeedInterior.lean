module

public import NLW.Acoustic.OuterDampingSeedBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The interior family of the outer solution from the seeds

Proposition 6.1 and Corollary 6.4. Given a seed family and an undamped continuation, for small
dampings the interior phases near the first graph solve the scaled equation, converge to the
undamped outer solution and keep the pointwise bounds up to the height `K`.

The results summarized here hold under the hypotheses of `exists_interior`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Chart" => ℝ × ℝ × Space
local notation "Cover" => Angles × ℝ × Space
local notation "P" => AcousticPhysicalSectionPoint

namespace DampingSeedFamily

variable {α L K ε low₀ cap C : ℝ} {k N : ℕ} {Ω : Angles} {Gb : ℝ → ℝ} {Q : Cover → ℝ}
  {R : ℝ → Slow → ℝ}

/-- At heights `low₀ < κ < K`, a graph with two derivatives which agrees with the
seed on the unit sphere and has the pointwise bounds solves the equation of the
seed. -/
theorem equation_of_sphere (h : DampingSeedFamily α L K ε low₀ cap C k N Ω Gb Q R)
    {c₀ C₀ A : ℝ} {δ : ℝ} (hδ : δ ∈ Icc 0 cap) {F : P → ℝ} (θ : Angles) {κ : ℝ}
    (hκ : κ ∈ Ioo low₀ K) (y : UnitSphere) (hF : ContDiffAt ℝ 2 F (κ, θ, (y : Space)))
    (he : ∀ᶠ q in 𝓝 ((κ, θ, (y : Space)) : P), ‖q.2.2‖ = 1 →
      F q = dampingSeed α L K ε Gb Q (R δ) (q.2.1, q.1, q.2.2))
    (hb : DampingBudget ε α L c₀ C₀ A 0 Ω F θ κ y) :
    scaledAcousticGraphRhs α L δ (fun s ↦ F (dampingOrbit ε Ω θ s)) 0 κ y = 0 := by
  have hy : (y : Space) ≠ 0 := norm_ne_zero_iff.mp (by
    rw [mem_sphere_zero_iff_norm.mp y.property]
    exact one_ne_zero)
  let S : P → ℝ := fun q ↦ dampingSeed α L K ε Gb Q (R δ) (q.2.1, q.1, q.2.2)
  have hS : ContDiffAt ℝ 2 S (κ, θ, (y : Space)) :=
    ContDiffAt.comp (g := dampingSeed α L K ε Gb Q (R δ)) ((κ, θ, (y : Space)) : P)
      ((h.contDiffAt_seed hδ (q := (θ, κ, (y : Space))) hκ.1 hy).of_le
        (by exact_mod_cast h.order))
      (contDiffAt_snd.fst.prodMk (contDiffAt_fst.prodMk contDiffAt_snd.snd))
  obtain ⟨e, he0⟩ := exists_acoustic_orthonormalBasis_radial y
  have hden : ScaledAcousticJet.chartDenom α L κ ≠ 0 := by
    have h₁ := mul_lt_mul_of_pos_left hκ.2 (mul_pos h.alpha_pos h.scale_pos)
    have h₂ := h.scale_cut
    change 1 - α * L * κ ≠ 0
    linarith only [h₁, h₂]
  have hrhs := scaledAcousticGraphRhs_congr_sphere (α := α) (L := L) (δ := δ)
    (contDiffAt_dampingOrbit_comp (ε := ε) (Ω := Ω) hF (by simp))
    (contDiffAt_dampingOrbit_comp (ε := ε) (Ω := Ω) hS (by simp))
    (eventually_dampingOrbit_sphere he) e he0 hden (hb.slope_ne_zero h.alpha_pos.le)
  rw [hrhs]
  exact h.equation δ hδ θ κ hκ y

/-- Corollary 6.4, the limit `δ → 0`: the interior family of an exact undamped outer solution which
continues the undamped seed. On a smaller range of dampings the interior phases also have the
pointwise bounds for `low₀ ≤ κ ≤ K`. -/
theorem exists_interior (h : DampingSeedFamily α L K ε low₀ cap C k N Ω Gb Q R) {J a D : ℝ}
    {v : OuterDampingUndamped k ε α L J a D Ω} {c₀ C₀ A ς : ℝ}
    (hv : OuterDampingContinues v K low₀ c₀ C₀ A ς (dampingSeed α L K ε Gb Q (R 0))) :
    ∃ cap₁ > (0 : ℝ), cap₁ ≤ cap ∧
      OuterDampingInterior v low₀ (K / 2) cap₁ (dampingBase α L ε low₀ v.graph R) ∧
      ∀ δ ∈ Icc 0 cap₁, ∀ θ : Angles, ∀ κ ∈ Icc low₀ K, ∀ y : UnitSphere,
        DampingBudget ε α L c₀ C₀ A 0 Ω (dampingBase α L ε low₀ v.graph R δ) θ κ y := by
  obtain ⟨M, hM, hclose⟩ := h.exists_base_close v.graph
  have hK := h.cut_pos
  have hl := h.low_pos
  have hk2 : 2 ≤ k := h.order.trans h.order_le
  have h0 : (0 : ℝ) ∈ Icc 0 cap := ⟨le_rfl, h.cap_pos.le⟩
  let Z := 2 + 2 * |(nullSphereRadius (α * L))⁻¹| + α * ‖ε⁻¹ • Ω‖
  have hZ : 0 < Z := by
    have h₁ : 0 ≤ α * ‖ε⁻¹ • Ω‖ := mul_nonneg h.alpha_pos.le (norm_nonneg _)
    have h₂ := abs_nonneg (nullSphereRadius (α * L))⁻¹
    simp only [Z]
    linarith only [h₁, h₂]
  let cap₁ := min cap (ς / (Z * M + 1))
  have hZM : 0 ≤ Z * M := mul_nonneg hZ.le hM
  have hcap₁ : 0 < cap₁ := lt_min h.cap_pos (div_pos hv.gap_pos (by linarith only [hZM]))
  have hsub {δ : ℝ} (hδ : δ ∈ Icc 0 cap₁) : δ ∈ Icc 0 cap :=
    ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩
  have hsmall {δ : ℝ} (hδ : δ ∈ Icc 0 cap₁) : Z * (M * δ) ≤ ς := by
    have h₁ := hδ.2.trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith only [hZM])] at h₁
    linarith only [h₁, hδ.1, mul_assoc Z M δ, mul_comm (Z * M) δ, mul_add δ (Z * M) 1]
  have hbase2 {δ : ℝ} (hδ : δ ∈ Icc 0 cap₁) :
      ContDiff ℝ 2 (dampingBase α L ε low₀ v.graph R δ) :=
    (h.contDiff_base v.graph_smooth (hsub hδ)).of_le (by exact_mod_cast hk2)
  have hgraph2 : ContDiff ℝ 2 v.graph := v.graph_smooth.of_le (by exact_mod_cast hk2)
  have hbudget : ∀ δ ∈ Icc 0 cap₁, ∀ θ : Angles, ∀ κ ∈ Icc low₀ K, ∀ y : UnitSphere,
      DampingBudget ε α L c₀ C₀ A 0 Ω (dampingBase α L ε low₀ v.graph R δ) θ κ y := by
    intro δ hδ θ κ hκ y
    have d₁ := (hbase2 hδ).differentiable (by simp) (κ, θ, (y : Space))
    have d₂ := hgraph2.differentiable (by simp) (κ, θ, (y : Space))
    refine DampingBudget.of_close h.alpha_pos.le
      (hv.budget θ κ ⟨by linarith only [hκ.1, hl], hκ.2⟩ y) d₁ d₂ (ϱ := M * δ) ?_ (hsmall hδ)
    have hc := hclose δ (hsub hδ) θ κ ⟨hκ.1, by linarith only [hκ.2, hK]⟩ y 1 (by omega)
    rw [norm_iteratedFDeriv_one] at hc
    rw [← fderiv_fun_sub d₁ d₂]
    exact hc
  refine ⟨cap₁, hcap₁, min_le_left _ _, ?_, hbudget⟩
  refine
    { cap_pos := hcap₁
      low_lt := hv.start_low
      lt_high := hv.start_high
      smooth := fun δ hδ ↦ h.contDiff_base v.graph_smooth (hsub hδ)
      periodic := fun δ hδ ↦ h.base_periodic v.graph_periodic (hsub hδ)
      equation := fun δ hδ θ κ hκ y ↦ ?_
      zero := fun θ κ _ y ↦ by rw [base_zero]
      close := fun κ₁ κ₂ hκ₁ hκ₂ η hη ↦ ?_ }
  · have hκK : κ < K := by linarith only [hκ.2, hK]
    refine h.equation_of_sphere (hsub hδ) θ ⟨hκ.1, hκK⟩ y (hbase2 hδ).contDiffAt ?_
      (hbudget δ hδ θ κ ⟨hκ.1.le, hκK.le⟩ y)
    have hc : ∀ᶠ z : P in 𝓝 (κ, θ, (y : Space)), z.1 ∈ Ioo low₀ (2 * K) :=
      continuousAt_fst.eventually (isOpen_Ioo.mem_nhds ⟨hκ.1, by
        change κ < 2 * K
        linarith only [hκK, hK]⟩)
    filter_upwards [hc] with z hz hn
    exact h.base_eq_seed hv.agree δ hz hn
  · refine ⟨η / (M + 1), by positivity, fun δ hδ θ κ hκ y i hi ↦ ?_⟩
    have hδ' : δ ∈ Icc 0 cap := ⟨hδ.1, hδ.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
    rw [base_zero]
    refine (hclose δ hδ' θ κ ⟨hκ₁.le.trans hκ.1, by linarith only [hκ.2, hκ₂, hK]⟩ y i hi).trans ?_
    have h₁ := hδ.2.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h₁
    linarith only [h₁, hδ.1, mul_comm M δ, mul_add δ M 1]

end DampingSeedFamily

end NLW
