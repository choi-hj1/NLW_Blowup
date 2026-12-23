module

public import NLW.Radial.JoinedPhysicalBudget

import NLW.Radial.OuterTrace
import NLW.Radial.OuterWeightGradient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Unweighted order-zero energy for the matched radial operator -/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Interval NNReal Topology

namespace NLW

local notation "Transverse" => OuterTorus × UnitSphere

private theorem half_le_inv_one_add_and_le_one {z : ℝ} (h₀ : 0 ≤ z) (h₁ : z ≤ 1) :
    (1 / 2 : ℝ) ≤ (1 + z)⁻¹ ∧ (1 + z)⁻¹ ≤ 1 := by
  have h : 0 < 1 + z := by linarith
  rw [← one_div]
  exact ⟨(le_div_iff₀ h).2 (by linarith), (div_le_iff₀ h).2 (by linarith)⟩

/-- For fixed physical parameters, both localization densities are between one half and one
for all sufficiently large localization exponents, uniformly over the ball and shell. -/
theorem eventually_radial_joined_weights_mem_Icc {ε rc : ℝ} {ψ ξ : ℝ → ℝ}
    (hε : 0 ≤ ε) (hε₁ : ε < 1) (hξ : Monotone ξ)
    (hψ : ∀ r, ψ r ∈ Icc (0 : ℝ) 1) (ystar : UnitSphere) :
    ∀ᶠ N : ℕ in atTop,
      (∀ y : UnitSphere, ballInterfaceRho ε N (ξ rc) (y : Space) ystar ∈ Icc (1 / 2 : ℝ) 1) ∧
      (∀ r ≤ rc, ∀ y : UnitSphere,
        radialWeightRho (radialWeightCutoff (ε ^ (2 * N) * ‖(y : Space) - ystar‖ ^ 2)
          ε ψ ξ) r ∈ Icc (1 / 2 : ℝ) 1) := by
  let E := Real.exp ((1 - ε ^ 3) * ξ rc)
  have hlim : Tendsto (fun N : ℕ => ε ^ N * E) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hε hε₁).mul_const E
  have hk : 0 ≤ 2 - 2 * ε ^ 3 := by
    linarith only [pow_le_one₀ hε hε₁.le (n := 3)]
  have hchord (y : UnitSphere) : ‖(y : Space) - ystar‖ ^ 2 ≤ 4 := by
    have hy := mem_sphere_zero_iff_norm.mp y.property
    have hs := mem_sphere_zero_iff_norm.mp ystar.property
    have h := norm_sub_le (y : Space) (ystar : Space)
    rw [hy, hs] at h
    nlinarith only [h, norm_nonneg ((y : Space) - ystar)]
  filter_upwards [hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with N hN
  have hN₀ : 0 ≤ ε ^ N * E := by dsimp only [E]; positivity
  have hsquare : (ε ^ N * E) ^ 2 ≤ 1 / 4 := by
    have hN' : ε ^ N * E < 1 / 2 := hN
    nlinarith only [hN', hN₀]
  constructor
  · intro y
    unfold ballInterfaceRho
    apply half_le_inv_one_add_and_le_one (by positivity)
    calc
      _ ≤ (1 / 4 : ℝ) * 4 := mul_le_mul hsquare (hchord y) (sq_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  · intro r hr y
    unfold radialWeightRho radialWeightCutoff
    apply half_le_inv_one_add_and_le_one (by positivity [ (hψ (ξ r)).1 ])
    have hexp : Real.exp ((2 - 2 * ε ^ 3) * ξ r) ≤ E ^ 2 := by
      dsimp only [E]
      rw [pow_two, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_left (hξ hr) hk,
        show (2 - 2 * ε ^ 3) * ξ rc =
          (1 - ε ^ 3) * ξ rc + (1 - ε ^ 3) * ξ rc by ring]
    calc
      _ ≤ ε ^ (2 * N) * ‖(y : Space) - ystar‖ ^ 2 * E ^ 2 := by
        gcongr
        exact (mul_le_of_le_one_left (Real.exp_pos _).le (hψ (ξ r)).2).trans hexp
      _ = (ε ^ N * E) ^ 2 * ‖(y : Space) - ystar‖ ^ 2 := by
        rw [Nat.mul_comm, pow_mul, mul_pow]
        ring
      _ ≤ (1 / 4 : ℝ) * 4 := mul_le_mul hsquare (hchord y) (sq_nonneg _) (by norm_num)
      _ = 1 := by norm_num

private theorem joined_strip_integrable (area : ℝ≥0) {a b : ℝ}
    {f : ℝ × Transverse → ℝ} (hf : ContinuousOn f (Icc a b ×ˢ univ)) :
    Integrable f ((volume.restrict (Ioc a b)).prod (area • outerTransverseMeasure)) := by
  let _ : CompactSpace UnitSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  rw [Measure.restrict_prod_eq_prod_univ]
  exact (hf.integrableOn_compact (isCompact_Icc.prod isCompact_univ)).mono_set
    (prod_mono Ioc_subset_Icc_self Subset.rfl)

private theorem joined_strip_integral_eq (area : ℝ≥0) {a b : ℝ} (hab : a ≤ b)
    {f : ℝ × Transverse → ℝ} (hf : ContinuousOn f (Icc a b ×ˢ univ)) :
    (∫ z, (∫ x in a..b, f (x, z)) ∂(area • outerTransverseMeasure)) =
      ∫ q, f q ∂((volume.restrict (Ioc a b)).prod (area • outerTransverseMeasure)) := by
  simp_rw [intervalIntegral.integral_of_le hab]
  exact (integral_prod_symm f (joined_strip_integrable area hf)).symm

private theorem joined_ball_unweighted_integral_le {R : ℝ} {μ : Measure (ℝ × Transverse)}
    {ρ ξ A e : ℝ × Transverse → ℝ}
    (hρm : AEMeasurable ρ μ)
    (h : ∀ᵐ z ∂μ, ρ z ∈ Icc (1 / 2 : ℝ) 1 ∧ 0 ≤ A z ∧ 0 ≤ e z)
    (hi : Integrable (fun z => ballPhysicalDensity R (ρ z) (ξ z) (A z) * e z) μ) :
    let q := fun z => ballPhysicalDensity R 1 (ξ z) (A z) * e z
    Integrable q μ ∧
      (∫ z, q z ∂μ) ≤ 2 * (∫ z, ballPhysicalDensity R (ρ z) (ξ z) (A z) * e z ∂μ) ∧
      (∫ z, ballPhysicalDensity R (ρ z) (ξ z) (A z) * e z ∂μ) ≤ ∫ z, q z ∂μ := by
  intro q
  let w := fun z => ballPhysicalDensity R (ρ z) (ξ z) (A z) * e z
  have heq : ∀ z, w z = ρ z * q z := by
    intro z
    dsimp only [w, q, ballPhysicalDensity]
    ring
  have hq₀ : ∀ᵐ z ∂μ, 0 ≤ q z := h.mono fun z hz => by
    dsimp only [q, ballPhysicalDensity]
    positivity [hz.2.1, hz.2.2]
  have hm : AEStronglyMeasurable q μ := by
    apply ((hρm.inv).mul hi.aemeasurable).aestronglyMeasurable.congr
    filter_upwards [h] with z hz
    change (ρ z)⁻¹ * w z = q z
    rw [heq, inv_mul_cancel_left₀ (show ρ z ≠ 0 by linarith only [hz.1.1])]
  have hb : ∀ᵐ z ∂μ, q z ≤ 2 * w z := by
    filter_upwards [h, hq₀] with z hz hq
    rw [heq]
    calc
      q z = 2 * ((1 / 2) * q z) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hz.1.1 hq) (by norm_num)
  have hqi : Integrable q μ := (hi.const_mul 2).mono' hm
    (by filter_upwards [hb, hq₀] with z hz hq; rwa [Real.norm_of_nonneg hq])
  refine ⟨hqi, ?_, ?_⟩
  · rw [← integral_const_mul]
    exact integral_mono_ae hqi (hi.const_mul 2) hb
  · apply integral_mono_ae hi hqi
    filter_upwards [h, hq₀] with z hz hq
    change w z ≤ q z
    rw [heq]
    exact mul_le_of_le_one_left hq hz.1.2

private theorem joined_strip_sq_poincare (area : ℝ≥0) {a b : ℝ} (hab : a ≤ b)
    {F U : ℝ × Transverse → ℝ}
    (hF : ContinuousOn F (Icc a b ×ˢ univ)) (hU : ContinuousOn U (Icc a b ×ˢ univ))
    (hzero : ∀ z, F (a, z) = 0)
    (hderiv : ∀ z x, x ∈ Ioo a b → HasDerivAt (fun t => F (t, z)) (U (x, z)) x) :
    let ν := (volume.restrict (Ioc a b)).prod (area • outerTransverseMeasure)
    (∫ q, F q ^ 2 ∂ν) ≤ (b - a) ^ 2 * (∫ q, U q ^ 2 ∂ν) := by
  intro ν
  let clip := fun t : ℝ => max a (min b t)
  have hclip : ∀ t, clip t ∈ Icc a b :=
    fun t => ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hclip_eq : ∀ t ∈ Icc a b, clip t = t := fun t ht => by
    simp only [clip, min_eq_right ht.2, max_eq_right ht.1]
  let f := fun (z : Transverse) t => F (clip t, z)
  have hf : Continuous (fun p : Transverse × ℝ => f p.1 p.2) :=
    hF.comp_continuous ((continuous_const.max (continuous_const.min continuous_snd)).prodMk
      continuous_fst) (fun p => ⟨hclip p.2, mem_univ _⟩)
  have hfzero (z : Transverse) : f z a = 0 := by
    dsimp only [f]
    rw [hclip_eq a ⟨le_rfl, hab⟩]
    exact hzero z
  have hfd (z : Transverse) (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (f z) (U (t, z)) t := by
    apply (hderiv z t ht).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    simp only [f, hclip_eq x (Ioo_subset_Icc_self hx)]
  have hslice (z : Transverse) : ContinuousOn (fun t => U (t, z)) (Icc a b) :=
    hU.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ ht => ⟨ht, mem_univ _⟩)
  have hUInt := joined_strip_integrable area (hU.pow 2)
  have hU' : Integrable (fun z => ∫ t in a..b, U (t, z) ^ 2) (area • outerTransverseMeasure) := by
    simp_rw [intervalIntegral.integral_of_le hab]
    exact hUInt.integral_prod_right
  have hp := (weighted_interval_poincare_and_trace (area • outerTransverseMeasure)
    (w := fun _ => 1) hab measurable_const (fun _ => zero_le_one) hf.measurable hfzero
    (fun z => (hf.comp (continuous_const.prodMk continuous_id)).continuousOn)
    hfd (fun z => (hslice z).intervalIntegrable_of_Icc hab)
    (fun z => ((hslice z).pow 2).intervalIntegrable_of_Icc hab)
    (by simpa only [one_mul] using hU')).1
  simp only [one_mul] at hp
  have hreplace (z : Transverse) : (∫ t in a..b, f z t ^ 2) = ∫ t in a..b, F (t, z) ^ 2 :=
    intervalIntegral.integral_congr fun t ht => by
      rw [uIcc_of_le hab] at ht
      simp only [f, hclip_eq t ht]
  simp_rw [hreplace] at hp
  change (∫ z, (∫ t in a..b, (F ^ 2) (t, z)) ∂(area • outerTransverseMeasure)) ≤
    (b - a) ^ 2 * (∫ z, (∫ t in a..b, (U ^ 2) (t, z)) ∂(area • outerTransverseMeasure)) at hp
  rw [joined_strip_integral_eq area hab (hF.pow 2),
    joined_strip_integral_eq area hab (hU.pow 2)] at hp
  exact hp

private theorem joined_strip_derivative_sq_le (area : ℝ≥0) {a b : ℝ}
    {f W : ℝ × Transverse → ℝ} {k : ℝ}
    (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b ×ˢ univ)) (hW : ContinuousOn W (Icc a b ×ˢ univ))
    (hle : ∀ x ∈ Ioc a b, ∀ z, k * f (x, z) ^ 2 ≤ 2 * W (x, z)) :
    let ν := (volume.restrict (Ioc a b)).prod (area • outerTransverseMeasure)
    k * (∫ q, f q ^ 2 ∂ν) ≤ 2 * (∫ z, (∫ x in a..b, W (x, z)) ∂(area • outerTransverseMeasure)) := by
  intro ν
  rw [joined_strip_integral_eq area hab hW, ← integral_const_mul, ← integral_const_mul]
  apply integral_mono_ae ((joined_strip_integrable area (hf.pow 2)).const_mul k)
    ((joined_strip_integrable area hW).const_mul 2)
  have hae : ∀ᵐ q ∂ν, q.1 ∈ Ioc a b := by
    dsimp only [ν]
    rw [Measure.restrict_prod_eq_prod_univ]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with q hq
    exact hq.1
  exact hae.mono fun q hq => hle q.1 hq q.2

private theorem sqrt_le_two_mul_of_sq_le {s B L : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L)
    (h : s ≤ 2 * (L * B) ^ 2) : √s ≤ 2 * (L * B) := by
  apply (Real.sqrt_le_iff).2
  refine ⟨by positivity, ?_⟩
  nlinarith only [h, sq_nonneg (L * B)]

/-- Unweighted shell (L^2) norm in the physical radial and transverse measures. -/
@[expose] noncomputable def joinedShellL2Norm (a b R : ℝ) (f : ℝ × Transverse → ℝ) : ℝ :=
  √(∫ q, f q ^ 2 ∂((volume.restrict (Ioc a b)).prod
    (joinedAngularArea R • outerTransverseMeasure)))

private theorem joined_shell_energy_le {a b R ε K lam B : ℝ} {ρ : Transverse → ℝ}
    {F U V G : ℝ × Transverse → ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hK : K ≤ ε⁻¹) (hK₀ : 0 < K)
    (hlam : ε ≤ lam) (hB : 0 ≤ B) (hab : a ≤ b) (hlength : b - a ≤ 4 * K / ε)
    (hρ : Continuous ρ) (hhalf : ∀ z, 1 / 2 ≤ ρ z)
    (hF : ContinuousOn F (Icc a b ×ˢ univ)) (hU : ContinuousOn U (Icc a b ×ˢ univ))
    (hV : ContinuousOn V (Icc a b ×ˢ univ)) (hG : ContinuousOn G (Icc a b ×ˢ univ))
    (hzero : ∀ z, F (a, z) = 0)
    (hderiv : ∀ z x, x ∈ Ioo a b → HasDerivAt (fun t => F (t, z)) (U (x, z)) x)
    (henergy : (∫ z, (∫ x in a..b, ρ z *
      (U (x, z) ^ 2 + lam / K * V (x, z) ^ 2 + lam * G (x, z) ^ 2))
      ∂(joinedAngularArea R • outerTransverseMeasure)) ≤ B ^ 2) :
    joinedShellL2Norm a b R F + joinedShellL2Norm a b R U +
      joinedShellL2Norm a b R V + joinedShellL2Norm a b R G ≤ 14 * (ε ^ 2)⁻¹ * B := by
  let area := joinedAngularArea R
  let ν := (volume.restrict (Ioc a b)).prod (area • outerTransverseMeasure)
  let W := fun q : ℝ × Transverse => ρ q.2 *
    (U q ^ 2 + lam / K * V q ^ 2 + lam * G q ^ 2)
  have hlam₀ := hε.trans_le hlam
  have hW : ContinuousOn W (Icc a b ×ˢ univ) :=
    (hρ.comp continuous_snd).continuousOn.mul
      (((hU.pow 2).add (continuousOn_const.mul (hV.pow 2))).add
        (continuousOn_const.mul (hG.pow 2)))
  have hvcoef : ε ^ 2 ≤ lam / K := by
    apply (le_div_iff₀ hK₀).2
    calc
      ε ^ 2 * K ≤ ε ^ 2 * ε⁻¹ := mul_le_mul_of_nonneg_left hK (sq_nonneg _)
      _ = ε := by field_simp
      _ ≤ lam := hlam
  have hsle : ε ^ 2 ≤ ε := by nlinarith only [mul_le_mul_of_nonneg_left hε₁ hε.le]
  have hWU (q : ℝ × Transverse) : U q ^ 2 ≤ 2 * W q := by
    have hv : 0 ≤ lam / K * V q ^ 2 := by positivity
    have hg : 0 ≤ lam * G q ^ 2 := by positivity
    have hUlo : U q ^ 2 ≤ U q ^ 2 + lam / K * V q ^ 2 + lam * G q ^ 2 := by
      linarith only [hv, hg]
    calc
      _ ≤ _ := hUlo
      _ ≤ 2 * W q := by
        dsimp only [W]
        have hm := mul_le_mul_of_nonneg_right (hhalf q.2)
          (show 0 ≤ U q ^ 2 + lam / K * V q ^ 2 + lam * G q ^ 2 by positivity)
        linarith only [hm]
  have hWV (q : ℝ × Transverse) : ε ^ 2 * V q ^ 2 ≤ 2 * W q := by
    have hVlo := mul_le_mul_of_nonneg_right hvcoef (sq_nonneg (V q))
    have hg : 0 ≤ lam * G q ^ 2 := by positivity
    have hm := mul_le_mul_of_nonneg_right (hhalf q.2)
      (show 0 ≤ U q ^ 2 + lam / K * V q ^ 2 + lam * G q ^ 2 by positivity)
    dsimp only [W]
    linarith only [hVlo, hm, hg, sq_nonneg (U q)]
  have hWG (q : ℝ × Transverse) : ε ^ 2 * G q ^ 2 ≤ 2 * W q := by
    have hGlo := mul_le_mul_of_nonneg_right (hsle.trans hlam) (sq_nonneg (G q))
    have hv : 0 ≤ lam / K * V q ^ 2 := by positivity
    have hm := mul_le_mul_of_nonneg_right (hhalf q.2)
      (show 0 ≤ U q ^ 2 + lam / K * V q ^ 2 + lam * G q ^ 2 by positivity)
    dsimp only [W]
    linarith only [hGlo, hm, hv, sq_nonneg (U q)]
  have hUs := (joined_strip_derivative_sq_le area (k := 1) hab hU hW
    (fun x _ z => by simpa only [one_mul] using hWU (x, z))).trans
    (mul_le_mul_of_nonneg_left henergy (by norm_num))
  have hUs' : (∫ q, U q ^ 2 ∂ν) ≤ 2 * B ^ 2 := by simpa only [one_mul] using hUs
  have hUbound : joinedShellL2Norm a b R U ≤ 2 * B := by
    simpa only [joinedShellL2Norm, one_mul] using sqrt_le_two_mul_of_sq_le hB zero_le_one
      (by simpa only [one_mul] using hUs' :
        (∫ q, U q ^ 2 ∂ν) ≤ 2 * (1 * B) ^ 2)
  have hsmall {f : ℝ × Transverse → ℝ} (hf : ContinuousOn f (Icc a b ×ˢ univ))
      (hfW : ∀ q, ε ^ 2 * f q ^ 2 ≤ 2 * W q) :
      joinedShellL2Norm a b R f ≤ 2 * (ε⁻¹ * B) := by
    have hs := (joined_strip_derivative_sq_le area hab hf hW
      (fun x _ z => hfW (x, z))).trans (mul_le_mul_of_nonneg_left henergy (by norm_num))
    change ε ^ 2 * (∫ q, f q ^ 2 ∂ν) ≤ 2 * B ^ 2 at hs
    apply sqrt_le_two_mul_of_sq_le hB (inv_nonneg.mpr hε.le)
    calc
      _ ≤ (2 * B ^ 2) / ε ^ 2 := (le_div_iff₀ (sq_pos_of_pos hε)).2 (by rwa [mul_comm])
      _ = _ := by rw [mul_pow, inv_pow]; ring
  have hFbound : joinedShellL2Norm a b R F ≤ 2 * ((b - a) * B) := by
    apply sqrt_le_two_mul_of_sq_le hB (sub_nonneg.mpr hab)
    calc
      _ ≤ (b - a) ^ 2 * (∫ q, U q ^ 2 ∂ν) :=
        joined_strip_sq_poincare area hab hF hU hzero hderiv
      _ ≤ (b - a) ^ 2 * (2 * B ^ 2) := mul_le_mul_of_nonneg_left hUs' (sq_nonneg _)
      _ = _ := by ring
  have hL : b - a ≤ 4 * (ε ^ 2)⁻¹ := by
    calc
      _ ≤ 4 * K / ε := hlength
      _ ≤ 4 * ε⁻¹ / ε := by gcongr
      _ = _ := by rw [div_eq_mul_inv, mul_assoc, ← pow_two, inv_pow]
  have hεinv : ε⁻¹ ≤ (ε ^ 2)⁻¹ := (inv_le_inv₀ hε (sq_pos_of_pos hε)).mpr hsle
  have hOne : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε₁
  have h₁ := mul_le_mul_of_nonneg_right hL hB
  have h₂ := mul_le_mul_of_nonneg_right (hOne.trans hεinv) hB
  have h₃ := mul_le_mul_of_nonneg_right hεinv hB
  linarith only [hFbound, hUbound, hsmall hV hWV, hsmall hG hWG, h₁, h₂, h₃]

private theorem joined_unweighted_power_bound {ε C L B Sb Sx : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hB : 0 ≤ B) (hSb : 0 ≤ Sb) (hSx : 0 ≤ Sx)
    (h : ε * B ≤ 8 * (L * ε ^ (-817 / 32 : ℝ) * Sb + 2 * Sx)) :
    (64 * (C / ε ^ 8) ^ 3) * B + 14 * (ε ^ 2)⁻¹ * B ≤
      (64 * C ^ 3 + 14) * (8 * (L + 2)) * ε ^ (-51 : ℝ) * (Sb + Sx) := by
  have hpow (t : ℝ) (ht : -27 ≤ t) : ε ^ t ≤ ε ^ (-27 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hε hε₁ ht
  have hB' : B ≤ 8 * (L + 2) * ε ^ (-27 : ℝ) * (Sb + Sx) := by
    have hp : ε ^ (-817 / 32 : ℝ) * ε⁻¹ ≤ ε ^ (-27 : ℝ) := by
      rw [show ε⁻¹ = ε ^ (-1 : ℝ) by rw [Real.rpow_neg hε.le, Real.rpow_one], ← Real.rpow_add hε]
      exact hpow (-817 / 32 + -1) (by norm_num)
    have hi : ε⁻¹ ≤ ε ^ (-27 : ℝ) := by
      rw [show ε⁻¹ = ε ^ (-1 : ℝ) by rw [Real.rpow_neg hε.le, Real.rpow_one] ]
      exact hpow (-1) (by norm_num)
    have hmul := mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hε.le)
    rw [mul_right_comm ε B ε⁻¹, mul_inv_cancel₀ hε.ne', one_mul] at hmul
    calc
      _ ≤ 8 * (L * (ε ^ (-817 / 32 : ℝ) * ε⁻¹) * Sb + 2 * ε⁻¹ * Sx) :=
        hmul.trans_eq (by ring)
      _ ≤ 8 * (L * ε ^ (-27 : ℝ) * Sb + 2 * ε ^ (-27 : ℝ) * Sx) := by gcongr
      _ ≤ _ := by
        have hcross₁ : 0 ≤ 8 * L * ε ^ (-27 : ℝ) * Sx := by positivity
        have hcross₂ : 0 ≤ 16 * ε ^ (-27 : ℝ) * Sb := by positivity
        linarith only [hcross₁, hcross₂]
  have hfactor : (C / ε ^ 8) ^ 3 = C ^ 3 * ε ^ (-24 : ℝ) := by
    rw [show (-24 : ℝ) = -(24 : ℝ) by norm_num, Real.rpow_neg hε.le,
      show ε ^ (24 : ℝ) = ε ^ (24 : ℕ) from Real.rpow_natCast ε 24, div_pow, ← pow_mul,
      div_eq_mul_inv]
  have h₂ : (ε ^ 2)⁻¹ ≤ ε ^ (-24 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hε.le]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
  calc
    _ ≤ (64 * C ^ 3 + 14) * ε ^ (-24 : ℝ) * B := by
      rw [hfactor]
      have hmul := mul_le_mul_of_nonneg_right h₂ hB
      linarith only [hmul]
    _ ≤ (64 * C ^ 3 + 14) * ε ^ (-24 : ℝ) *
        (8 * (L + 2) * ε ^ (-27 : ℝ) * (Sb + Sx)) :=
      mul_le_mul_of_nonneg_left hB' (by positivity)
    _ = (64 * C ^ 3 + 14) * (8 * (L + 2)) *
        (ε ^ (-24 : ℝ) * ε ^ (-27 : ℝ)) * (Sb + Sx) := by ring
    _ = _ := by
      rw [← Real.rpow_add hε]
      congr 2
      norm_num

/-- The unweighted order-zero estimate for smooth matched fields with left Dirichlet data.
The ball norm uses the physical hyperbolic Jacobian and the shell norms use angular area
at radius `R`. The ball source is the physical operator image after undoing the conjugation
and the radial Jacobian. The cutoff exponent is chosen at fixed parameters. Its value and
the cap center do not enter the displayed constant. -/
theorem exists_unweighted_joined_field_energy_le :
    ∃ D : ℝ, 0 ≤ D ∧
    ∀ (c : OuterCoefficients) (R rc : ℝ) (Ω : ℝ × ℝ) (ystar : UnitSphere)
    {Fb Ub Vb Fx Ux Vx : ℝ → OuterTorus → Space → ℝ}
    {a g α c₀ a₀ Cρ Lψ : ℝ} {ψ ξ A γ₀ : ℝ → ℝ}
    {d v : ℝ × Transverse → ℝ},
    let ε := c.eps
    let b := localizedBallCoefficients α ξ A
    0 < rc → a ≤ c.xc → 0 < ε → ε ≤ 1 / 2 → 4 ≤ Real.log ε⁻¹ →
    c.lam = ε ^ (3 / 64 : ℝ) → c.K = ε ^ (-1 / 32 : ℝ) →
    c.lam * c.K ≤ 1 / 250 → c.xc - a ≤ 4 * c.K / ε →
    (9 / 10 ≤ c.k ∧ c.k ≤ 11 / 10) → (9 / 10 ≤ c.B ∧ c.B ≤ 11 / 10) →
    (∀ x ∈ Icc a c.xc, 9 / 10 ≤ c.b x ∧ c.b x ≤ 11 / 10) →
    (∀ x ∈ Icc a c.xc, 0 ≤ c.P x ∧ c.P x ≤ c.K / 10) →
    (∀ x ∈ Icc a c.xc, |deriv c.P x| ≤ c.eps / 10) →
    (∀ x ∈ Icc a c.xc, |deriv c.b x| ≤ c.eps * c.lam / 10) →
    0 < g → (g ≤ c.eps * c.lam / (20 * c.K)) →
    (∀ x ∈ Icc a c.xc,
      |deriv c.q x| / 2 + c.eps * c.lam * |c.q x| + c.eps * c.lam * g / 6 ≤
        c.eps ^ 3 / (160 * c.K ^ 2)) →
    (∀ x ∈ Icc a c.xc, ∀ θ, ContDiff ℝ ∞ (Fx x θ)) →
    (∀ x ∈ Icc a c.xc, ∀ θ, ContDiff ℝ ∞ (Ux x θ)) →
    (∀ x ∈ Icc a c.xc, ∀ θ, ContDiff ℝ ∞ (Vx x θ)) →
    (∀ (θ : OuterTorus) (y : UnitSphere), Fx a θ y = 0) →
    (∀ x ∈ Icc a c.xc, ∀ (θ : OuterTorus) (y : UnitSphere),
      OuterHasDerivatives c (outerOrbitFields R Ω Fx Ux Vx θ y) x 0) →
    (∀ r ∈ Ioc 0 rc, ∀ θ, ContDiff ℝ ∞ (Fb r θ)) →
    (∀ r ∈ Ioc 0 rc, ∀ θ, ContDiff ℝ ∞ (Ub r θ)) →
    (∀ r ∈ Ioc 0 rc, ∀ θ, ContDiff ℝ ∞ (Vb r θ)) →
    (∀ r ∈ Ioc 0 rc, ∀ (θ : OuterTorus) (y : UnitSphere),
      BallHasDerivatives (ballOrbitFields (c.eps⁻¹ • Ω) Fb Ub Vb θ y) r 0) →
    b.s = c.k → b.B = c.B →
    (b.C rc * R ^ 2 * c.eps ^ 2 / c.P c.xc = c.b c.xc) →
    (c.q c.xc = c.eps ^ 2 * b.Q rc / (4 * c.P c.xc)) →
    0 ≤ α → α ≤ ε ^ 5 / 100 → 0 < c₀ → c₀ * ε ^ 2 ≤ c.P c.xc →
    ξ 0 = 0 → 2 ≤ ξ rc →
    (∀ r, HasDerivAt ξ (A r) r) → (∀ r, 0 < A r) → Differentiable ℝ A →
    (∀ r ∈ Ioc 0 rc, A r ≤ 1 ∧ deriv A r ≤ 0 ∧ |deriv A r| ≤ Lψ) →
    (∀ r ∈ Ioc 0 rc, ξ r ≤ 1 / 2 → 1 / 2 ≤ A r) →
    0 < a₀ → (∀ r ∈ Ioc 0 rc, a₀ * ε ^ 2 ≤ A r) →
    Differentiable ℝ ψ → Differentiable ℝ (deriv ψ) → Monotone ψ →
    (∀ x, ψ x ∈ Icc (0 : ℝ) 1) → (∀ x ≤ 1, ψ x = 0) → (∀ x ≥ 2, ψ x = 1) →
    1 ≤ Lψ → (∀ x, |deriv ψ x| ≤ Lψ) →
    (∀ x, |deriv (deriv ψ) x| ≤ Lψ) →
    Differentiable ℝ γ₀ → Antitone γ₀ → γ₀ 0 = 2 * b.B →
    (∀ x, 1 / 2 ≤ ξ x → γ₀ x = (2 - ε ^ 3) * A x + ε ^ 5) →
    (∀ r ∈ Ioc 0 rc, -2 * Real.log ε⁻¹ ^ 2 ≤ r - rc →
      1 ≤ ξ r ∧ ξ rc - ξ r ≤ 1 ∧
      -3 ≤ deriv A r / A r - 2 * A r * (Real.cosh (ξ r) / Real.sinh (ξ r)) ∧
      2 * A r * (Real.cosh (ξ r) / Real.sinh (ξ r)) ≤ 3) →
    4 * (24 * Real.exp 1) ^ 2 * ε ^ 2 ≤ 1 / 32 →
    (24 * Real.exp 1) * (2 * c₀)⁻¹ * ε ^ 2 ≤ 1 / 5 →
    D * (2 * c₀)⁻¹ * ε ≤ 1 / 20 →
    let f := fun z : Transverse => ballOrbitFields (c.eps⁻¹ • Ω) Fb Ub Vb z.1 z.2
    let j := fun z : Transverse => outerOrbitFields R Ω Fx Ux Vx z.1 z.2
    let μ := joinedAngularArea R • outerTransverseMeasure
    (∀ z, (f z).F rc 0 = (j z).F c.xc 0) →
    (∀ z, (f z).U rc 0 = -(2 * c.P c.xc / c.eps) * (j z).U c.xc 0) →
    (∀ z, (f z).V rc 0 = (j z).V c.xc 0 / c.eps) →
    (∀ z, ‖(f z).G rc 0‖ = R * ‖(j z).G c.xc 0‖) →
    ContinuousOn (uncurry fun x z => (j z).F x 0) (Icc a c.xc ×ˢ univ) →
    ContinuousOn (uncurry fun x z => (j z).U x 0) (Icc a c.xc ×ˢ univ) →
    ContinuousOn (uncurry fun x z => (j z).V x 0) (Icc a c.xc ×ˢ univ) →
    ContinuousOn (uncurry fun x z => (j z).G x 0) (Icc a c.xc ×ˢ univ) →
    ContinuousOn (fun q : ℝ × Transverse => (f q.2).F q.1 0) (Icc 0 rc ×ˢ univ) →
    ContinuousOn (fun q : ℝ × Transverse => (f q.2).U q.1 0) (Icc 0 rc ×ˢ univ) →
    ContinuousOn (fun q : ℝ × Transverse => (f q.2).V q.1 0) (Icc 0 rc ×ˢ univ) →
    (∀ z, (f z).F 0 0 = 0) → (∀ z, (f z).V 0 0 = 0) →
    (∀ z, ContDiffOn ℝ 1 (fun r => (f z).F r 0) {r ∈ Icc 0 rc | ξ r ≤ 1 / 2}) →
    let μb := (volume.restrict (Ioc 0 rc)).prod μ
    let base := fun z : ℝ × Transverse => ballPhysicalDensity R 1 (ξ z.1) (A z.1)
    let u := fun z : ℝ × Transverse => (f z.2).F z.1 0 / d z
    let Df := fun z : ℝ × Transverse => (f z.2).V z.1 0 / d z
    let fξ := fun z : ℝ × Transverse =>
      ((f z.2).U z.1 0 / d z - (b.s - b.s ^ 2 * v z) * Df z -
        (Real.coth (ξ z.1) - b.B) * u z) / A z.1
    let G := fun z : ℝ × Transverse =>
      ‖(f z.2).G z.1 0‖ / (|d z| * Real.sinh (ξ z.1))
    let e := fun z => fξ z ^ 2 + Df z ^ 2 + u z ^ 2 + G z ^ 2
    let sourceBall := fun z => b.operator (f z.2) z.1 0 / (d z * A z.1)
    let sourceOuter := fun z : ℝ × Transverse => c.operator (j z.2) z.1 0
    let T := fun z : ℝ × Transverse =>
      R ^ 2 * radialWeight (ε ^ (3 / 64 : ℝ) * ε ^ 2 / 2) rc (fun _ => 0) γ₀ z.1 *
        d z ^ 2 / Real.sinh (ξ z.1) ^ 2
    0 < R → 0 < Cρ →
    (∀ᵐ z ∂μb, |v z| ≤ 1 ∧
      1 ≤ Cρ / (c.lam * c.K) * T z ∧ T z ≤ Cρ * (c.lam * c.K)) →
    AEMeasurable d μb → AEMeasurable sourceBall μb →
    Integrable (fun z => base z * sourceBall z ^ 2) μb →
    Integrable (fun z => base z * e z) μb →
    ContinuousOn sourceOuter (Icc a c.xc ×ˢ univ) →
    (∀ᶠ N : ℕ in atTop,
      let w := localizedBallWeight ε rc N ψ ξ γ₀ ystar
      let a₁ := localizedBallRadialWeight ε (c.P c.xc) rc (ξ rc) N ystar
      let ρ := fun y : Space => ballInterfaceRho ε N (ξ rc) y ystar
      let p := fun y : UnitSphere => ballAngularWeights w a₁ y
      let fb := fun r (z : Transverse) => b.multiplierRadialFlux (f z) (p z.2) r 0
      let fx := fun x (z : Transverse) => c.radialFlux (j z) (ρ z.2) x 0
      let pairb := fun r (z : Transverse) => b.multiplierPairing (f z) (p z.2) r 0
      let bulkb := fun r (z : Transverse) => b.multiplierBulk (f z) (p z.2) r 0
      let bulkx := fun x (z : Transverse) =>
        c.bulk (j z) (ρ z.2) (outerLogWeightGradient R ρ z.2) x 0
      let radialDiv := fun r (z : Transverse) =>
        deriv (fun u => b.radialRadialFlux (f z) (p z.2).a u 0) r +
          deriv (fun u => b.temporalRadialFlux (f z) (p z.2).w u 0) r
      let ballTimeFlux := fun r (z : Transverse) τ =>
        b.radialTimeFlux (f z) (p z.2).a r τ + b.temporalTimeFlux (f z) (p z.2).w r τ
      let ballTimeDiv := fun r (z : Transverse) => deriv (b.radialTimeFlux (f z) (p z.2).a r) 0 +
        deriv (b.temporalTimeFlux (f z) (p z.2).w r) 0
      (∀ z, IntervalIntegrable (fun x => deriv (fx · z) x) volume a c.xc) ∧
      ContinuousOn (uncurry fun x z => deriv (c.timeFlux (j z) (ρ z.2) x) 0)
        (Icc a c.xc ×ˢ univ) ∧
      ContinuousOn (uncurry fun x z =>
        c.angularFluxDiv (j z) (ρ z.2) (outerLogWeightGradient R ρ z.2) x 0)
        (Icc a c.xc ×ˢ univ) ∧
      ContinuousOn (uncurry bulkx) (Icc a c.xc ×ˢ univ) ∧
      (∀ r ∈ Ioc 0 rc, Continuous (fun z => ballTimeFlux r z 0)) ∧
      (∀ r ∈ Ioc 0 rc, Continuous (ballTimeDiv r)) ∧
      (∀ r ∈ Ioc 0 rc, Integrable (fun z => b.radialAngularFluxDiv (f z) (p z.2) r 0)
        outerTransverseMeasure) ∧
      (∀ r ∈ Ioc 0 rc, Integrable (fun z => b.temporalAngularFluxDiv (f z) (p z.2) r 0)
        outerTransverseMeasure) ∧
      (∀ r ∈ Ioc 0 rc, Integrable (fb r) outerTransverseMeasure) ∧
      (∀ l ∈ Ioo 0 rc, Integrable (uncurry radialDiv)
        ((volume.restrict (Ioc l rc)).prod outerTransverseMeasure)) ∧
      Integrable (uncurry pairb) ((volume.restrict (Ioc 0 rc)).prod outerTransverseMeasure) ∧
      Integrable (uncurry bulkb) ((volume.restrict (Ioc 0 rc)).prod outerTransverseMeasure) ∧
      ContinuousOn (fun q : ℝ × Transverse => (p q.2.2).w q.1) (Icc 0 rc ×ˢ univ) ∧
      ContinuousOn (fun q : ℝ × Transverse => deriv (p q.2.2).w q.1) (Icc 0 rc ×ˢ univ) ∧
      AEMeasurable (fun z => ballMultiplier (f z.2) (p z.2.2) z.1 0) μb) →
    let C := 32 + Real.exp 2 + a₀⁻¹ + Cρ
    let L := 32 * Cρ * √3 * (9 * (2 * c₀)⁻¹ + 1) * C ^ 3
    let N₀ := √(∫ z, base z * e z ∂μb) +
      (joinedShellL2Norm a c.xc R (fun z => (j z.2).F z.1 0) +
        joinedShellL2Norm a c.xc R (fun z => (j z.2).U z.1 0) +
        joinedShellL2Norm a c.xc R (fun z => (j z.2).V z.1 0) +
        joinedShellL2Norm a c.xc R (fun z => ‖(j z.2).G z.1 0‖))
    let H₀ := √(∫ z, base z * sourceBall z ^ 2 ∂μb) + joinedShellL2Norm a c.xc R sourceOuter
    N₀ ≤ (64 * C ^ 3 + 14) * (8 * (L + 2)) * ε ^ (-51 : ℝ) * H₀ := by
  obtain ⟨D, hD, hlocal⟩ := exists_integral_joined_localized_field_source_le
  refine ⟨D, hD, ?_⟩
  intro c R rc Ω ystar Fb Ub Vb Fx Ux Vx a g α c₀ a₀ Cρ Lψ ψ ξ A γ₀ d v
    ε b hrc hab hε hε₂ hlog hlamEq hKEq hsmall hlength hk hB hb hP hP' hb' hg₀ hg hq
    hFx hUx hVx hzero hx hFb hUb hVb hr hs hBmatch hbmatch hqmatch
    hα hαsmall hc₀ hPmatch hξ₀ hξc hξ hA₀ hA hAb hcenter ha₀ hAlower
    hψ hψ₂ hψmono hψrange hψzero hψone hLψ hψL hψ₂L hγ₀ hγmono hγzero hγtail
    hstrip hsmallPot hsmallZ hsmallD f j μ hFm hUm hVm hGm hFxc hUxc hVxc hGxc
    hFbstrip hUbstrip hVbstrip hFzero hVzero hFcenter μb base u Df fξ G e sourceBall sourceOuter T
    hR hCρ hmeasure hd hSbmeas hSbInt henergy hSxContinuous hregular C L N₀ H₀
  have hε₁ : ε ≤ 1 := hε₂.trans (by norm_num)
  have hεlt : ε < 1 := hε₂.trans_lt (by norm_num)
  have hξstrict : StrictMono ξ := strictMono_of_deriv_pos fun r => by
    rw [(hξ r).deriv]
    exact hA₀ r
  have hξmono := hξstrict.monotone
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hε.le hεlt
  have hgradLim : Tendsto (fun N : ℕ =>
      6 * (ε ^ N * Real.exp ((1 - ε ^ 3) * ξ rc)) / R) atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero, zero_div] using
      ((hlim.mul_const (Real.exp ((1 - ε ^ 3) * ξ rc))).const_mul 6).div_const R
  have hangLim : Tendsto (fun N : ℕ =>
      48 * Real.exp 4 * Lψ ^ 2 * ε ^ (2 * N)) atTop (𝓝 0) := by
    simpa only [Nat.mul_comm 2, pow_mul, zero_pow (by decide : 2 ≠ 0), mul_zero] using
      (hlim.pow 2).const_mul (48 * Real.exp 4 * Lψ ^ 2)
  obtain ⟨N, hN, hgradN, hangN, ⟨hshell, hball⟩, hregularN⟩ :=
    ((eventually_ge_atTop (5 : ℕ)).and
      ((hgradLim.eventually (Iio_mem_nhds hg₀)).and
        ((hangLim.eventually (Iio_mem_nhds (by positivity : 0 < ε ^ 8 / 32))).and
          ((eventually_radial_joined_weights_mem_Icc (rc := rc) hε.le hεlt hξmono hψrange ystar).and
            hregular)))).exists
  let w := localizedBallWeight ε rc N ψ ξ γ₀ ystar
  let a₁ := localizedBallRadialWeight ε (c.P c.xc) rc (ξ rc) N ystar
  let p := fun y : UnitSphere => ballAngularWeights w a₁ y
  let ρ := fun y : Space => ballInterfaceRho ε N (ξ rc) y ystar
  let ρb := fun z : ℝ × Transverse =>
    radialWeightRho (radialWeightCutoff (ε ^ (2 * N) * ‖(z.2.2 : Space) - ystar‖ ^ 2)
      ε ψ ξ) z.1
  let density := fun z : ℝ × Transverse => ballPhysicalDensity R (ρb z) (ξ z.1) (A z.1)
  have hgrad : ∀ y : UnitSphere, ‖outerLogWeightGradient R ρ y‖ ≤ g := fun y =>
    (norm_outerLogWeightGradient_ballInterfaceRho_le hε.le hR N ystar y).trans (le_of_lt hgradN)
  have hshellCont : Continuous (fun z : Transverse => ρ z.2) := by
    dsimp only [ρ, ballInterfaceRho]
    exact (continuous_const.add (continuous_const.mul
      (((continuous_subtypeVal.comp continuous_snd).sub continuous_const).norm.pow 2))).inv₀
        (fun z => (show 0 < 1 + (ε ^ N * Real.exp ((1 - ε ^ 3) * ξ rc)) ^ 2 *
          ‖(z.2 : Space) - ystar‖ ^ 2 by positivity).ne')
  have hξCont : Continuous ξ := Differentiable.continuous fun r => (hξ r).differentiableAt
  have hballCont : Continuous ρb := by
    dsimp only [ρb, radialWeightRho, radialWeightCutoff]
    have harg := hξCont.comp (continuous_fst : Continuous (Prod.fst : ℝ × Transverse → ℝ))
    have hchord : Continuous (fun z : ℝ × Transverse => ‖(z.2.2 : Space) - ystar‖ ^ 2) :=
      (((continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)).sub
        continuous_const).norm.pow 2)
    exact (continuous_const.add ((continuous_const.mul hchord).mul
      ((hψ.continuous.comp harg).mul (Real.continuous_exp.comp
        (continuous_const.mul harg))))).inv₀ (fun z => by
      have hz := (hψrange (ξ z.1)).1
      change 1 + ε ^ (2 * N) * ‖(z.2.2 : Space) - ystar‖ ^ 2 *
        (ψ (ξ z.1) * Real.exp ((2 - 2 * ε ^ 3) * ξ z.1)) ≠ 0
      positivity)
  have hbaseCont : Continuous base := by
    dsimp only [base, ballPhysicalDensity]
    exact ((continuous_const.mul ((Real.continuous_sinh.comp
      (hξCont.comp continuous_fst)).pow 2)).mul
        (hA.continuous.comp continuous_fst)).div_const _
  have hdeq (z : ℝ × Transverse) : density z = ρb z * base z := by
    dsimp only [density, base, ballPhysicalDensity]
    ring
  have hdensity : AEMeasurable density μb := by
    rw [show density = (fun z => ρb z * base z) from funext hdeq]
    exact (hballCont.mul hbaseCont).measurable.aemeasurable
  have hrange : ∀ᵐ z ∂μb, z.1 ∈ Ioc 0 rc := by
    dsimp only [μb]
    rw [Measure.restrict_prod_eq_prod_univ]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with z hz
    exact hz.1
  have hballAE : ∀ᵐ z ∂μb, ρb z ∈ Icc (1 / 2 : ℝ) 1 :=
    hrange.mono fun z hz => hball z.1 hz.2 z.2.2
  have hweighted {s : ℝ × Transverse → ℝ}
      (hi : Integrable (fun z => base z * s z) μb) :
      Integrable (fun z => density z * s z) μb := by
    simp_rw [hdeq, mul_assoc]
    apply hi.norm.mono' (hballCont.measurable.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    filter_upwards [hballAE] with z hz
    change ‖ρb z * (base z * s z)‖ ≤ ‖base z * s z‖
    rw [norm_mul, Real.norm_of_nonneg (by linarith only [hz.1])]
    exact mul_le_of_le_one_left (norm_nonneg _) hz.2
  have hcompare (z : ℝ × Transverse) :
      R ^ 2 * (p z.2.2).w z.1 * d z ^ 2 / Real.sinh (ξ z.1) ^ 2 = ρb z * T z := by
    dsimp only [p, ballAngularWeights, w, localizedBallWeight, T, radialWeight]
    have hrzero : radialWeightRho (fun _ => 0) z.1 = 1 := by
      simp only [radialWeightRho, add_zero, inv_one]
    rw [hrzero]
    change R ^ 2 * (_ * ρb z * _) * d z ^ 2 / _ = _
    ring
  have hmeasure' : ∀ᵐ z ∂μb, |v z| ≤ 1 ∧
      ρb z ≤ Cρ / (c.lam * c.K) *
        (R ^ 2 * (p z.2.2).w z.1 * d z ^ 2 / Real.sinh (ξ z.1) ^ 2) ∧
      R ^ 2 * (p z.2.2).w z.1 * d z ^ 2 / Real.sinh (ξ z.1) ^ 2 ≤
        (Cρ * (c.lam * c.K)) * ρb z := by
    filter_upwards [hmeasure, hballAE] with z hz hρz
    rw [hcompare]
    have hnonneg : 0 ≤ ρb z := by linarith only [hρz.1]
    refine ⟨hz.1, ?_, ?_⟩
    · calc
        ρb z = 1 * ρb z := (one_mul _).symm
        _ ≤ (Cρ / (c.lam * c.K) * T z) * ρb z :=
          mul_le_mul_of_nonneg_right hz.2.1 hnonneg
        _ = _ := by ring
    · rw [mul_comm (ρb z)]
      exact mul_le_mul_of_nonneg_right hz.2.2 hnonneg
  have hdne : ∀ᵐ z ∂μb, d z ≠ 0 := hmeasure.mono fun z hz hn => by
    have hT : T z = 0 := by
      simp only [T, hn, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div]
    have hh := hz.2.1
    rw [hT, mul_zero] at hh
    exact (not_le_of_gt zero_lt_one) hh
  have hfields : ∀ᵐ z ∂μb, (f z.2).U z.1 0 = d z * (A z.1 * fξ z +
      (b.s - b.s ^ 2 * v z) * Df z + (Real.coth (ξ z.1) - b.B) * u z) ∧
      (f z.2).V z.1 0 = d z * Df z ∧ (f z.2).F z.1 0 = d z * u z ∧
      ‖(f z.2).G z.1 0‖ = |d z| * Real.sinh (ξ z.1) * G z := by
    filter_upwards [hdne, hrange] with z hdz hz
    have hξz : 0 < ξ z.1 := hξ₀ ▸ hξstrict hz.1
    have hAG : |d z| * Real.sinh (ξ z.1) ≠ 0 :=
      mul_ne_zero (abs_ne_zero.mpr hdz) (Real.sinh_pos_iff.mpr hξz).ne'
    have hfξ : A z.1 * fξ z =
        (f z.2).U z.1 0 / d z - (b.s - b.s ^ 2 * v z) * Df z -
          (Real.coth (ξ z.1) - b.B) * u z := by
      dsimp only [fξ]
      rw [mul_comm (A z.1), div_mul_cancel₀ _ (hA₀ _).ne']
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hfξ]
      rw [show (f z.2).U z.1 0 / d z - (b.s - b.s ^ 2 * v z) * Df z -
          (Real.coth (ξ z.1) - b.B) * u z + (b.s - b.s ^ 2 * v z) * Df z +
          (Real.coth (ξ z.1) - b.B) * u z = (f z.2).U z.1 0 / d z by ring,
        mul_comm (d z), div_mul_cancel₀ _ hdz]
    · dsimp only [Df]
      rw [mul_comm (d z), div_mul_cancel₀ _ hdz]
    · dsimp only [u]
      rw [mul_comm (d z), div_mul_cancel₀ _ hdz]
    · dsimp only [G]
      rw [mul_comm (|d z| * Real.sinh (ξ z.1)), div_mul_cancel₀ _ hAG]
  have hopBall : ∀ᵐ z ∂μb, b.operator (f z.2) z.1 0 = d z * A z.1 * sourceBall z := by
    filter_upwards [hdne] with z hdz
    dsimp only [sourceBall]
    rw [mul_comm (d z * A z.1), div_mul_cancel₀ _ (mul_ne_zero hdz (hA₀ _).ne')]
  obtain ⟨hradx, hxtd, hxad, hxbc, hbtf, hbtd, hradAng, htempAng, hbflux, hbdiv,
    hbpair, hbbulk, hwstrip, hdwstrip, hm⟩ := hregularN
  obtain ⟨hphysical, _, _, hjoined⟩ :=
    hlocal c R rc Ω ystar (N := N) hrc hab hε hε₂ hlog hlamEq hKEq hsmall hlength
      hk hB hb hP hP' hb' hgrad hg hq hFx hUx hVx hzero hx hFb hUb hVb hr hs hBmatch
      hbmatch hqmatch hα hαsmall hc₀ hPmatch hN hξ₀ hξc hξ hA₀ hA hAb hcenter ha₀ hAlower
      hψ hψ₂ hψmono hψrange hψzero hψone hLψ hψL hψ₂L hγ₀ hγmono hγzero hγtail
      hstrip (le_of_lt hangN) hsmallPot hsmallZ hsmallD hFm hUm hVm hGm hradx hxtd hxad hxbc
      hFxc hUxc hVxc hGxc hbtf hbtd hradAng htempAng hbflux hbdiv hbpair hbbulk
      hFbstrip hUbstrip hVbstrip hwstrip hdwstrip hFzero hVzero hFcenter hR.ne' hCρ
      hmeasure' hdensity hd (hA.continuous.comp continuous_fst).measurable.aemeasurable
      hSbmeas hm hfields hopBall (hweighted hSbInt) (hweighted henergy) hSxContinuous
      (fun _ _ _ => rfl)
  let Iball := ∫ r in 0..rc, ∫ z, b.multiplierBulk (f z) (p z.2) r 0 ∂μ
  let W := fun q : ℝ × Transverse => ρ q.2.2 *
    ((j q.2).U q.1 0 ^ 2 + c.lam / c.K * (j q.2).V q.1 0 ^ 2 + c.lam * ‖(j q.2).G q.1 0‖ ^ 2)
  let Ex := ∫ z, (∫ x in a..c.xc, W (x, z)) ∂μ
  let B := √(Iball + ε * Ex) / √ε
  let P := 32 * (C / ε ^ 8) ^ 3
  let Sb := √(∫ z, base z * sourceBall z ^ 2 ∂μb)
  let Sx := joinedShellL2Norm a c.xc R sourceOuter
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hP₀ : 0 < P := by dsimp only [P, C]; positivity
  have hB₀ : 0 ≤ B := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have he₀ (z : ℝ × Transverse) : 0 ≤ e z := by dsimp only [e]; positivity
  have hphysical' : (∫ z, density z * e z ∂μb) ≤ P ^ 2 * Iball := hphysical
  have hInt₀ : 0 ≤ ∫ z, density z * e z ∂μb := by
    apply integral_nonneg_of_ae
    filter_upwards [hballAE] with z hz
    have hh : 0 ≤ ρb z := by linarith only [hz.1]
    dsimp only [density, ballPhysicalDensity]
    positivity [hA₀ z.1, he₀ z]
  have hIb₀ : 0 ≤ Iball := nonneg_of_mul_nonneg_right (hInt₀.trans hphysical') (sq_pos_of_pos hP₀)
  have hlam : ε ≤ c.lam := by
    rw [hlamEq]
    calc
      ε = ε ^ (1 : ℝ) := (Real.rpow_one ε).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
  have hK : c.K ≤ ε⁻¹ := by
    rw [hKEq, show ε⁻¹ = ε ^ (-1 : ℝ) by rw [Real.rpow_neg hε.le, Real.rpow_one] ]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
  have hK₀ : 0 < c.K := hKEq.symm ▸ Real.rpow_pos_of_pos hε _
  have hlam₀ : 0 < c.lam := hε.trans_le hlam
  have hEx₀ : 0 ≤ Ex := by
    apply integral_nonneg
    intro z
    apply intervalIntegral.integral_nonneg_of_forall hab
    intro x
    have hρ₀ : 0 ≤ ρ z.2 := by linarith only [(hshell z.2).1]
    dsimp only [W]
    positivity
  have hBsq : ε * B ^ 2 = Iball + ε * Ex := by
    dsimp only [B]
    rw [div_pow, Real.sq_sqrt hε.le,
      Real.sq_sqrt (add_nonneg hIb₀ (mul_nonneg hε.le hEx₀))]
    field_simp
  have hExB : Ex ≤ B ^ 2 := by
    apply le_of_mul_le_mul_left _ hε
    rw [hBsq]
    linarith only [hIb₀]
  have hIbB : Iball ≤ B ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hε₁ (sq_nonneg B)
    rw [hBsq, one_mul] at h
    linarith only [h, mul_nonneg hε.le hEx₀]
  have hballEnergy : √(∫ z, base z * e z ∂μb) ≤ 2 * P * B := by
    have hcomp := joined_ball_unweighted_integral_le (R := R) (ξ := ξ ∘ Prod.fst)
      (A := A ∘ Prod.fst) (e := e) hballCont.measurable.aemeasurable
      (hballAE.mono fun z hz => ⟨hz, (hA₀ z.1).le, he₀ z⟩) (hweighted henergy)
    rw [mul_assoc]
    apply sqrt_le_two_mul_of_sq_le hB₀ hP₀.le
    calc
      _ ≤ 2 * (∫ z, density z * e z ∂μb) := hcomp.2.1
      _ ≤ 2 * (P ^ 2 * Iball) := mul_le_mul_of_nonneg_left hphysical' (by norm_num)
      _ ≤ 2 * (P ^ 2 * B ^ 2) := by gcongr
      _ = _ := by rw [mul_pow P B 2]
  have hshellEnergy := joined_shell_energy_le (R := R) hε hε₁ hK hK₀ hlam hB₀ hab hlength
    hshellCont (fun z => (hshell z.2).1) hFxc hUxc hVxc hGxc.norm
    (fun z => by
      have hz : outerPhaseShift Ω 0 = 0 := by simp [outerPhaseShift]
      change Fx a (z.1 + outerPhaseShift Ω 0) z.2 = 0
      rw [hz, add_zero]
      exact hzero z.1 z.2)
    (fun z x hxx => (hx x (Ioo_subset_Icc_self hxx) z.1 z.2).Fr) hExB
  have hSbBound : √(∫ z, density z * sourceBall z ^ 2 ∂μb) ≤ Sb := by
    apply Real.sqrt_le_sqrt
    exact (joined_ball_unweighted_integral_le (R := R) (ξ := ξ ∘ Prod.fst)
      (A := A ∘ Prod.fst) (e := fun z => sourceBall z ^ 2) hballCont.measurable.aemeasurable
      (hballAE.mono fun z hz => ⟨hz, (hA₀ z.1).le, sq_nonneg _⟩) (hweighted hSbInt)).2.2
  have hSxBound : outerWeightedL2Norm a c.xc μ ρ sourceOuter ≤ Sx := by
    have hweightedSource : ContinuousOn (fun q => ρ q.2.2 * sourceOuter q ^ 2)
        (Icc a c.xc ×ˢ univ) :=
      (hshellCont.comp continuous_snd).continuousOn.mul (hSxContinuous.pow 2)
    unfold outerWeightedL2Norm Sx joinedShellL2Norm
    apply Real.sqrt_le_sqrt
    rw [joined_strip_integral_eq (joinedAngularArea R) hab hweightedSource]
    apply integral_mono_ae (joined_strip_integrable (joinedAngularArea R) hweightedSource)
      (joined_strip_integrable (joinedAngularArea R) (hSxContinuous.pow 2))
    exact ae_of_all _ fun z => mul_le_of_le_one_left (sq_nonneg _) (hshell z.2.2).2
  have hbudget : ε * B ≤ 8 * (L * ε ^ (-817 / 32 : ℝ) * Sb + 2 * Sx) := by
    apply hjoined.trans
    gcongr
  have hpower := joined_unweighted_power_bound hε hε₁ hC hL hB₀
    (show 0 ≤ Sb from Real.sqrt_nonneg _) (show 0 ≤ Sx from Real.sqrt_nonneg _) hbudget
  apply le_trans _ hpower
  exact (add_le_add hballEnergy hshellEnergy).trans_eq (by
    dsimp only [P]
    ring)

end NLW
