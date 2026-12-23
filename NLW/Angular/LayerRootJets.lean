module

public import NLW.Angular.LayerRoot
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Inward derivatives of the logarithmic layer

The root and its inward-normalized primitive retain the factor exp(r/Γ)
under arbitrary mixed differentiation on the nonpositive radial half-line.
-/

public section

open Filter MeasureTheory
open scoped Topology ContDiff

namespace NLW

private noncomputable abbrev root (p : ℝ × ℝ) : ℝ := layerRoot p.1 p.2

private noncomputable abbrev reciprocal (p : ℝ × ℝ) : ℝ := (p.1 + root p)⁻¹

private noncomputable abbrev logRoot (p : ℝ × ℝ) : ℝ := Real.log (root p)

private inductive LayerPolynomial : ((ℝ × ℝ) → ℝ) → Prop
  | const (c : ℝ) : LayerPolynomial (fun _ ↦ c)
  | coeff : LayerPolynomial Prod.fst
  | root : LayerPolynomial root
  | reciprocal : LayerPolynomial reciprocal
  | logRoot : LayerPolynomial logRoot
  | add {f g} : LayerPolynomial f → LayerPolynomial g →
      LayerPolynomial (fun p ↦ f p + g p)
  | mul {f g} : LayerPolynomial f → LayerPolynomial g →
      LayerPolynomial (fun p ↦ f p * g p)

private noncomputable abbrev slopeFactor (v p : ℝ × ℝ) : ℝ :=
  reciprocal p * (v.2 + (-v.1) * logRoot p)

private theorem layerPolynomial_slopeFactor (v : ℝ × ℝ) :
    LayerPolynomial (slopeFactor v) :=
  .mul .reciprocal (.add (.const _) (.mul (.const _) .logRoot))

private theorem hasDerivAt_layer_line (p v : ℝ × ℝ) :
    HasDerivAt (fun t : ℝ ↦ p + t • v) v 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p

private theorem hasDerivAt_root_along {p : ℝ × ℝ} (hp : 0 < p.1) (v : ℝ × ℝ) :
    HasDerivAt (fun t : ℝ ↦ root (p + t • v)) (root p * slopeFactor v p) 0 := by
  have hd := ((contDiffAt_layer_root (r := p.2) (n := 1) hp).differentiableAt
    one_ne_zero).hasFDerivAt
  have hx : p + (0 : ℝ) • v = (p.1, p.2) := by simp
  have h := hd.comp_hasDerivAt_of_eq 0 (hasDerivAt_layer_line p v) hx.symm
  apply h.congr_deriv
  rw [fderiv_layer_root_apply hp]
  change root p / (p.1 + root p) * (v.2 - logRoot p * v.1) = _
  simp only [slopeFactor, div_eq_mul_inv]
  ring

private theorem hasDerivAt_coeff_along (p v : ℝ × ℝ) :
    HasDerivAt (fun t : ℝ ↦ (p + t • v).1) v.1 0 := by
  have hd : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) (p + (0 : ℝ) • v) :=
    hasFDerivAt_fst
  exact hd.comp_hasDerivAt 0 (hasDerivAt_layer_line p v)

private theorem LayerPolynomial.hasDerivAt_along {f : (ℝ × ℝ) → ℝ}
    (hf : LayerPolynomial f) (v : ℝ × ℝ) :
    ∃ g, LayerPolynomial g ∧ ∀ p : ℝ × ℝ, 0 < p.1 →
      HasDerivAt (fun t : ℝ ↦ f (p + t • v)) (g p) 0 := by
  induction hf with
  | const c =>
    exact ⟨fun _ ↦ 0, .const 0, fun _ _ ↦ hasDerivAt_const 0 c⟩
  | coeff =>
    exact ⟨fun _ ↦ v.1, .const _, fun p _ ↦ hasDerivAt_coeff_along p v⟩
  | root =>
    exact ⟨_, .mul .root (layerPolynomial_slopeFactor v), fun _ hp ↦
      hasDerivAt_root_along hp v⟩
  | reciprocal =>
    refine ⟨_, .mul (.const (-1)) (.mul (.mul .reciprocal .reciprocal)
      (.add (.const v.1) (.mul .root (layerPolynomial_slopeFactor v)))), ?_⟩
    intro p hp
    have h := (hasDerivAt_coeff_along p v).fun_add (hasDerivAt_root_along hp v)
    have hden := (add_pos hp (layer_root_pos (r := p.2) hp)).ne'
    have hne : (p + (0 : ℝ) • v).1 + NLW.root (p + (0 : ℝ) • v) ≠ 0 := by
      simpa only [zero_smul, add_zero] using hden
    apply (h.fun_inv hne).congr_deriv
    simp only [zero_smul, add_zero]
    rw [div_eq_mul_inv, ← inv_pow, pow_two]
    ring
  | logRoot =>
    refine ⟨slopeFactor v, layerPolynomial_slopeFactor v, ?_⟩
    intro p hp
    have hu := (layer_root_pos (r := p.2) hp).ne'
    have hne : NLW.root (p + (0 : ℝ) • v) ≠ 0 := by
      simpa only [zero_smul, add_zero] using hu
    apply ((hasDerivAt_root_along hp v).log hne).congr_deriv
    simp only [zero_smul, add_zero]
    exact mul_div_cancel_left₀ _ hu
  | @add f g _ _ ihf ihg =>
    obtain ⟨f', hf', df⟩ := ihf
    obtain ⟨g', hg', dg⟩ := ihg
    exact ⟨_, .add hf' hg', fun p hp ↦ (df p hp).add (dg p hp)⟩
  | @mul f g _ _ ihf ihg =>
    obtain ⟨f', hf', df⟩ := ihf
    obtain ⟨g', hg', dg⟩ := ihg
    refine ⟨_, .add (.mul hf' ‹LayerPolynomial g›) (.mul ‹LayerPolynomial f› hg'), ?_⟩
    intro p hp
    simpa only [zero_smul, add_zero] using (df p hp).fun_mul (dg p hp)

private theorem iteratedFDeriv_eq_root_mul_layerPolynomial
    {f : (ℝ × ℝ) → ℝ}
    (hs : ∀ p : ℝ × ℝ, 0 < p.1 → ContDiffAt ℝ ∞ f p)
    {g : (ℝ × ℝ) → ℝ} (hg : LayerPolynomial g)
    (hfg : ∀ p : ℝ × ℝ, 0 < p.1 → f p = root p * g p)
    (n : ℕ) (v : Fin n → ℝ × ℝ) :
    ∃ a, LayerPolynomial a ∧ ∀ p : ℝ × ℝ, 0 < p.1 →
      iteratedFDeriv ℝ n f p v = root p * a p := by
  induction n with
  | zero =>
    exact ⟨g, hg, fun p hp ↦ (iteratedFDeriv_zero_apply v).trans (hfg p hp)⟩
  | succ n ih =>
    obtain ⟨a, ha, heq⟩ := ih (Fin.tail v)
    obtain ⟨a', ha', hder⟩ := ha.hasDerivAt_along (v 0)
    refine ⟨_, .add (.mul (layerPolynomial_slopeFactor (v 0)) ha) ha', ?_⟩
    intro p hp
    let F := fun q ↦ iteratedFDeriv ℝ n f q (Fin.tail v)
    have hd := (hs p hp).differentiableAt_iteratedFDeriv (m := n) (by simp)
    rw [hd.iteratedFDeriv_succ_apply_left']
    change fderiv ℝ F p (v 0) = _
    have hF : DifferentiableAt ℝ F p := hd.continuousMultilinear_apply_const _
    have hx : p = p + (0 : ℝ) • v 0 := by simp
    have hline := hasDerivAt_layer_line p (v 0)
    have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (p + t • v 0).1 :=
      (continuous_fst.continuousAt.comp hline.continuousAt).eventually
        (Ioi_mem_nhds (show 0 < (p + (0 : ℝ) • v 0).1 by simpa using hp))
    have hprod := (hasDerivAt_root_along hp (v 0)).fun_mul (hder p hp)
    have hevent : (fun t : ℝ ↦ F (p + t • v 0)) =ᶠ[𝓝 0]
        (fun t : ℝ ↦ root (p + t • v 0) * a (p + t • v 0)) :=
      hnear.mono fun t ht ↦ heq _ ht
    have h := (hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline hx).unique
      (hprod.congr_of_eventuallyEq hevent)
    rw [h]
    simp only [zero_smul, add_zero]
    ring

private theorem root_le_one {p : ℝ × ℝ} (hp : 0 < p.1) (hr : p.2 ≤ 0) :
    root p ≤ 1 :=
  (layer_root_le_exp hp).trans
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg hr hp.le))

private theorem LayerPolynomial.exists_bound {f : (ℝ × ℝ) → ℝ}
    (hf : LayerPolynomial f) {Γmin Γmax : ℝ} (hmin : 0 < Γmin) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ p : ℝ × ℝ,
      Γmin ≤ p.1 → p.1 ≤ Γmax → p.2 ≤ 0 → |f p| ≤ C * (1 + |p.2|) ^ N := by
  induction hf with
  | const c =>
    refine ⟨1 + |c|, by positivity, 0, fun _ _ _ _ ↦ ?_⟩
    simpa only [pow_zero, mul_one] using le_add_of_nonneg_left
      (a := |c|) (zero_le_one : (0 : ℝ) ≤ 1)
  | coeff =>
    refine ⟨1 + |Γmax|, by positivity, 0, ?_⟩
    intro p hlo hhi _
    rw [abs_of_pos (hmin.trans_le hlo), pow_zero, mul_one]
    have := le_abs_self Γmax
    linarith only [hhi, this]
  | root =>
    refine ⟨1, zero_lt_one, 0, ?_⟩
    intro p hlo _ hr
    have hp := hmin.trans_le hlo
    rw [abs_of_pos (layer_root_pos hp), pow_zero, mul_one]
    exact root_le_one hp hr
  | reciprocal =>
    refine ⟨Γmin⁻¹, inv_pos.mpr hmin, 0, ?_⟩
    intro p hlo _ _
    have hu : 0 < NLW.root p := layer_root_pos (hmin.trans_le hlo)
    change |(p.1 + NLW.root p)⁻¹| ≤ _
    rw [abs_of_pos (inv_pos.mpr (add_pos (hmin.trans_le hlo) hu)), pow_zero, mul_one]
    exact inv_anti₀ hmin (hlo.trans (le_add_of_nonneg_right hu.le))
  | logRoot =>
    refine ⟨Γmin⁻¹, inv_pos.mpr hmin, 1, ?_⟩
    intro p hlo _ hr
    have hp := hmin.trans_le hlo
    have hu : 0 < NLW.root p := layer_root_pos hp
    have hlog : NLW.logRoot p = (p.2 - NLW.root p) / p.1 := by
      apply (eq_div_iff hp.ne').2
      have h := layer_root_add_mul_log (r := p.2) hp
      change NLW.root p + p.1 * NLW.logRoot p = p.2 at h
      linarith only [h]
    rw [hlog, abs_div, abs_of_pos hp, pow_one, ← div_eq_inv_mul]
    calc
      |p.2 - NLW.root p| / p.1 ≤ (1 + |p.2|) / p.1 := by
        apply div_le_div_of_nonneg_right _ hp.le
        calc
          |p.2 - NLW.root p| ≤ |p.2| + |NLW.root p| := by
            simpa only [sub_eq_add_neg, abs_neg] using abs_add_le p.2 (-NLW.root p)
          _ ≤ 1 + |p.2| := by
            rw [abs_of_pos hu, add_comm 1]
            exact add_le_add le_rfl (root_le_one hp hr)
      _ ≤ (1 + |p.2|) / Γmin := div_le_div_of_nonneg_left (by positivity) hmin hlo
  | @add f g _ _ ihf ihg =>
    obtain ⟨C, hC, n, hf⟩ := ihf
    obtain ⟨D, hD, m, hg⟩ := ihg
    refine ⟨C + D, add_pos hC hD, max n m, ?_⟩
    intro p hlo hhi hr
    have hb : 1 ≤ (1 : ℝ) + |p.2| := le_add_of_nonneg_right (abs_nonneg _)
    calc
      |f p + g p| ≤ |f p| + |g p| := abs_add_le _ _
      _ ≤ C * (1 + |p.2|) ^ n + D * (1 + |p.2|) ^ m :=
        add_le_add (hf p hlo hhi hr) (hg p hlo hhi hr)
      _ ≤ C * (1 + |p.2|) ^ max n m + D * (1 + |p.2|) ^ max n m :=
        add_le_add
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (le_max_left _ _)) hC.le)
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (le_max_right _ _)) hD.le)
      _ = _ := (add_mul _ _ _).symm
  | @mul f g _ _ ihf ihg =>
    obtain ⟨C, hC, n, hf⟩ := ihf
    obtain ⟨D, hD, m, hg⟩ := ihg
    refine ⟨C * D, mul_pos hC hD, n + m, ?_⟩
    intro p hlo hhi hr
    change |f p * g p| ≤ _
    rw [abs_mul]
    calc
      |f p| * |g p| ≤ (C * (1 + |p.2|) ^ n) * (D * (1 + |p.2|) ^ m) :=
        mul_le_mul (hf p hlo hhi hr) (hg p hlo hhi hr) (abs_nonneg _) (by positivity)
      _ = _ := by rw [pow_add]; ring

private theorem iteratedFDeriv_left_bound_of_root_mul
    {f : (ℝ × ℝ) → ℝ}
    (hs : ∀ p : ℝ × ℝ, 0 < p.1 → ContDiffAt ℝ ∞ f p)
    {g : (ℝ × ℝ) → ℝ} (hg : LayerPolynomial g)
    (hfg : ∀ p : ℝ × ℝ, 0 < p.1 → f p = root p * g p)
    {Γmin Γmax : ℝ} (hmin : 0 < Γmin) (n : ℕ) (v : Fin n → ℝ × ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ Γ r : ℝ, Γmin ≤ Γ → Γ ≤ Γmax → r ≤ 0 →
      |iteratedFDeriv ℝ n f (Γ, r) v| ≤ C * (1 + |r|) ^ N * Real.exp (r / Γ) := by
  obtain ⟨a, ha, heq⟩ := iteratedFDeriv_eq_root_mul_layerPolynomial hs hg hfg n v
  obtain ⟨C, hC, N, hbound⟩ := ha.exists_bound (Γmax := Γmax) hmin
  refine ⟨C, hC, N, fun Γ r hlo hhi hr ↦ ?_⟩
  have hΓ := hmin.trans_le hlo
  rw [heq (Γ, r) hΓ, abs_mul, abs_of_pos (layer_root_pos hΓ)]
  calc
    layerRoot Γ r * |a (Γ, r)| ≤ Real.exp (r / Γ) * (C * (1 + |r|) ^ N) :=
      mul_le_mul (layer_root_le_exp hΓ) (hbound (Γ, r) hlo hhi hr)
        (abs_nonneg _) (Real.exp_pos _).le
    _ = _ := mul_comm _ _

/-- Every fixed evaluation of an iterated joint derivative of the layer root
has a polynomial times exponential bound, uniform on the coefficient interval.
Coordinate directions give all mixed coefficient and radial partial derivatives. -/
theorem iteratedFDeriv_layer_root_left_bound {Γmin Γmax : ℝ}
    (hmin : 0 < Γmin) (n : ℕ) (v : Fin n → ℝ × ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ Γ r : ℝ, Γmin ≤ Γ → Γ ≤ Γmax → r ≤ 0 →
      |iteratedFDeriv ℝ n (fun p : ℝ × ℝ ↦ layerRoot p.1 p.2) (Γ, r) v| ≤
        C * (1 + |r|) ^ N * Real.exp (r / Γ) :=
  iteratedFDeriv_left_bound_of_root_mul (fun p hp ↦ contDiffAt_layer_root (r := p.2) hp)
    (.const 1) (fun p _ ↦ (mul_one (root p)).symm) hmin n v

/-- The inward-normalized primitive is jointly smooth for positive coefficients. -/
theorem contDiffAt_layer_primitive {n : ℕ∞ω} {Γ r : ℝ} (hΓ : 0 < Γ) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ ↦ layerPrimitive p.1 p.2) (Γ, r) := by
  have hu := contDiffAt_layer_root (r := r) (n := n) hΓ
  exact ((hu.pow 2).div_const 4).add ((contDiffAt_fst.mul hu).div_const 2)

/-- Every mixed derivative of the inward-normalized primitive h₀ has
a polynomial times exponential bound, uniform on the coefficient interval. -/
theorem iteratedFDeriv_layer_primitive_left_bound {Γmin Γmax : ℝ}
    (hmin : 0 < Γmin) (n : ℕ) (v : Fin n → ℝ × ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ Γ r : ℝ, Γmin ≤ Γ → Γ ≤ Γmax → r ≤ 0 →
      |iteratedFDeriv ℝ n (fun p : ℝ × ℝ ↦ layerPrimitive p.1 p.2) (Γ, r) v| ≤
        C * (1 + |r|) ^ N * Real.exp (r / Γ) := by
  apply iteratedFDeriv_left_bound_of_root_mul
    (fun p hp ↦ contDiffAt_layer_primitive (r := p.2) hp)
    (.add (.mul .root (.const (1 / 4))) (.mul .coeff (.const (1 / 2)))) _ hmin n v
  intro p _
  unfold layerPrimitive
  ring

/-- The same inward jet bounds hold for the integral formula defining h₀. -/
theorem iteratedFDeriv_integral_half_layer_root_left_bound {Γmin Γmax : ℝ}
    (hmin : 0 < Γmin) (n : ℕ) (v : Fin n → ℝ × ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ Γ r : ℝ, Γmin ≤ Γ → Γ ≤ Γmax → r ≤ 0 →
      |iteratedFDeriv ℝ n (fun p : ℝ × ℝ ↦ ∫ t in Set.Iic p.2, layerRoot p.1 t / 2)
          (Γ, r) v| ≤ C * (1 + |r|) ^ N * Real.exp (r / Γ) := by
  obtain ⟨C, hC, N, hbound⟩ := iteratedFDeriv_layer_primitive_left_bound
    (Γmax := Γmax) hmin n v
  refine ⟨C, hC, N, fun Γ r hlo hhi hr ↦ ?_⟩
  have hnear : ∀ᶠ p : ℝ × ℝ in 𝓝 (Γ, r), 0 < p.1 :=
    continuous_fst.continuousAt (Ioi_mem_nhds (hmin.trans_le hlo))
  have heq : (fun p : ℝ × ℝ ↦ ∫ t in Set.Iic p.2, layerRoot p.1 t / 2) =ᶠ[𝓝 (Γ, r)]
      (fun p ↦ layerPrimitive p.1 p.2) :=
    hnear.mono fun _ hp ↦ integral_half_layer_root_Iic hp
  rw [(heq.iteratedFDeriv ℝ n).eq_of_nhds]
  exact hbound Γ r hlo hhi hr

end NLW
