module

public import NLW.Angular.LayerMeanBounds
import NLW.Oscillator.PulseMoment
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Inward layer potential

The radial primitive in Section 4.2 is normalized by its limit at the inward end. Translation to a
fixed half-line gives a formula for its full mixed jets.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

/-- Integration from the inward end. Applied to the product `d_B * u / 2`,
this gives the potential of the short layer. -/
@[expose] noncomputable def layerPotential {E V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : E × ℝ → V) (p : E × ℝ) : V :=
  ∫ t in Iic p.2, F (p.1, t)

private theorem preimage_add_Iic (r : ℝ) : (fun t : ℝ ↦ t + r) ⁻¹' Iic r = Iic 0 := by
  ext t
  change t + r ≤ r ↔ t ≤ 0
  constructor <;> intro h <;> linarith only [h]

private theorem integrableOn_translate_Iic_iff {V : Type*}
    [NormedAddCommGroup V] {f : ℝ → V} (r : ℝ) :
    IntegrableOn (fun t ↦ f (t + r)) (Iic 0) ↔ IntegrableOn f (Iic r) := by
  have h := MeasurePreserving.integrableOn_comp_preimage
    (measurePreserving_add_right (volume : Measure ℝ) r) (Homeomorph.addRight r).measurableEmbedding (f := f) (s := Iic r)
  simpa only [preimage_add_Iic, Function.comp_def] using h

private theorem integral_translate_Iic {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (f : ℝ → V) (r : ℝ) :
    (∫ t in Iic (0 : ℝ), f (t + r)) = ∫ t in Iic r, f t := by
  have he := (Homeomorph.addRight r).measurableEmbedding
  have h := MeasurePreserving.restrict_preimage_emb
    (measurePreserving_add_right (volume : Measure ℝ) r) he (Iic r)
  rw [preimage_add_Iic] at h
  exact h.integral_comp he f

/-- Translation expresses the potential as an integral over a fixed half-line. -/
theorem layerPotential_eq_integral_translate {E V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (F : E × ℝ → V) (p : E × ℝ) :
    layerPotential F p = ∫ t in Iic (0 : ℝ), F (p.1, p.2 + t) := by
  simpa only [layerPotential, add_comm p.2] using
    (integral_translate_Iic (fun t ↦ F (p.1, t)) p.2).symm

private noncomputable def layerMomentWeight (M : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  (1 + |t|) ^ N * Real.exp (t / M)

private theorem layerMomentWeight_nonneg (M : ℝ) (N : ℕ) (t : ℝ) :
    0 ≤ layerMomentWeight M N t := by
  unfold layerMomentWeight
  positivity

private theorem integrableOn_layerMomentWeight {M : ℝ} (hM : 0 < M) (N : ℕ) :
    IntegrableOn (layerMomentWeight M N) (Iic 0) := by
  let g : ℝ → ℝ := fun t ↦ (1 + |t / M|) ^ N * Real.exp (-|t / M|)
  have hg : Integrable g := by
    simpa only [g, div_eq_mul_inv, mul_comm] using
      (integrable_one_add_abs_pow_mul_exp_neg_abs N).comp_mul_left' (inv_ne_zero hM.ne')
  apply (hg.integrableOn.const_mul (max 1 M ^ N)).mono'
  · have hc : Continuous (layerMomentWeight M N) := by unfold layerMomentWeight; fun_prop
    exact hc.aestronglyMeasurable
  · apply ae_restrict_of_forall_mem measurableSet_Iic
    intro t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (layerMomentWeight_nonneg M N t)]
    have habs : |t| = M * |t / M| := by rw [abs_div, abs_of_pos hM, mul_div_cancel₀ _ hM.ne']
    have hbase : 1 + |t| ≤ max 1 M * (1 + |t / M|) := by
      rw [habs, mul_add, mul_one]
      exact add_le_add (le_max_left _ _)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))
    have he : -|t / M| = t / M := by
      rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (mem_Iic.mp ht) hM.le), neg_neg]
    change (1 + |t|) ^ N * Real.exp (t / M) ≤
      max 1 M ^ N * ((1 + |t / M|) ^ N * Real.exp (-|t / M|))
    rw [he, ← mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase _) (Real.exp_pos _).le

private theorem norm_translate_le_layerMomentWeight {V : Type*} [NormedAddCommGroup V]
    {f : ℝ → V} {A Γ M r : ℝ} {N : ℕ} (hA : 0 ≤ A) (hΓ : 0 < Γ) (hΓM : Γ ≤ M)
    (hf : ∀ s ≤ r, ‖f s‖ ≤ A * (1 + |s|) ^ N * Real.exp (s / Γ))
    {t : ℝ} (ht : t ≤ 0) :
    ‖f (r + t)‖ ≤ (A * (1 + |r|) ^ N * Real.exp (r / Γ)) * layerMomentWeight M N t := by
  have hM := hΓ.trans_le hΓM
  have hbase : 1 + |r + t| ≤ (1 + |r|) * (1 + |t|) := by
    have h := abs_add_le r t
    nlinarith only [h, mul_nonneg (abs_nonneg r) (abs_nonneg t)]
  have hrate : t / Γ ≤ t / M := by
    exact (div_le_div_iff₀ hΓ hM).mpr (mul_le_mul_of_nonpos_left hΓM ht)
  calc
    _ ≤ A * (1 + |r + t|) ^ N * Real.exp ((r + t) / Γ) := hf _ (by linarith only [ht])
    _ ≤ A * ((1 + |r|) * (1 + |t|)) ^ N * Real.exp (r / Γ + t / M) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase _) hA
      · exact Real.exp_le_exp.mpr (by rw [add_div]; exact add_le_add_right hrate _)
      · positivity
      · positivity
    _ = _ := by rw [mul_pow, Real.exp_add, layerMomentWeight]; ring

/-- The translated tail has an integrable majorant with the same polynomial degree. -/
theorem integrableOn_layerPotential_integrand {V : Type*} [NormedAddCommGroup V]
    {f : ℝ → V} {A Γ r : ℝ} {N : ℕ} (hA : 0 ≤ A) (hΓ : 0 < Γ)
    (hm : AEStronglyMeasurable f (volume.restrict (Iic r)))
    (hf : ∀ t ≤ r, ‖f t‖ ≤ A * (1 + |t|) ^ N * Real.exp (t / Γ)) :
    IntegrableOn f (Iic r) := by
  apply (integrableOn_translate_Iic_iff r).mp
  have he := (Homeomorph.addRight r).measurableEmbedding
  have h := MeasurePreserving.restrict_preimage_emb
    (measurePreserving_add_right (volume : Measure ℝ) r) he (Iic r)
  rw [preimage_add_Iic] at h
  refine ((integrableOn_layerMomentWeight hΓ N).const_mul
    (A * (1 + |r|) ^ N * Real.exp (r / Γ))).mono' (hm.comp_measurePreserving h) ?_
  apply ae_restrict_of_forall_mem measurableSet_Iic
  intro t ht
  simpa only [Real.norm_eq_abs, abs_of_nonneg (by exact mul_nonneg (by positivity) (layerMomentWeight_nonneg ..) : 0 ≤
    (A * (1 + |r|) ^ N * Real.exp (r / Γ)) * layerMomentWeight Γ N t),
    add_comm t r] using norm_translate_le_layerMomentWeight hA hΓ le_rfl hf (mem_Iic.mp ht)

/-- Uniform loss-free integration of a polynomial times an exponential.
The constant depends only on the upper rate bound and the polynomial degree. -/
theorem norm_integral_Iic_layer_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {M : ℝ} (hM : 0 < M) (N : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {f : ℝ → V} {A Γ r : ℝ}, 0 ≤ A → 0 < Γ → Γ ≤ M →
      AEStronglyMeasurable f (volume.restrict (Iic r)) →
      (∀ t ≤ r, ‖f t‖ ≤ A * (1 + |t|) ^ N * Real.exp (t / Γ)) →
      ‖∫ t in Iic r, f t‖ ≤ K * A * (1 + |r|) ^ N * Real.exp (r / Γ) := by
  have hnon : 0 ≤ ∫ t in Iic (0 : ℝ), layerMomentWeight M N t :=
    integral_nonneg (layerMomentWeight_nonneg M N)
  refine ⟨1 + ∫ t in Iic (0 : ℝ), layerMomentWeight M N t, by linarith only [hnon], ?_⟩
  intro f A Γ r hA hΓ hΓM hm hf
  have hi := (integrableOn_translate_Iic_iff r).mpr
    (integrableOn_layerPotential_integrand hA hΓ hm hf)
  let B := A * (1 + |r|) ^ N * Real.exp (r / Γ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  rw [← integral_translate_Iic f r]
  calc
    _ ≤ ∫ t in Iic (0 : ℝ), ‖f (t + r)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Iic (0 : ℝ), B * layerMomentWeight M N t := by
      apply integral_mono_ae hi.norm ((integrableOn_layerMomentWeight hM N).const_mul B)
      apply ae_restrict_of_forall_mem measurableSet_Iic
      intro t ht
      change ‖f (t + r)‖ ≤ B * layerMomentWeight M N t
      rw [add_comm t r]
      exact norm_translate_le_layerMomentWeight hA hΓ hΓM hf (mem_Iic.mp ht)
    _ = B * ∫ t in Iic (0 : ℝ), layerMomentWeight M N t := integral_const_mul B _
    _ ≤ B * (1 + ∫ t in Iic (0 : ℝ), layerMomentWeight M N t) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hB
    _ = _ := by dsimp [B]; ring

/-- Truncating the inward integral at a moving finite endpoint converges to the potential. -/
theorem tendsto_intervalIntegral_layerPotential {E : Type*} {F : E × ℝ → ℝ} {p : E × ℝ}
    (h : IntegrableOn (fun t ↦ F (p.1, t)) (Iic p.2)) :
    Tendsto (fun a : ℝ ↦ ∫ t in a..p.2, F (p.1, t)) atBot (𝓝 (layerPotential F p)) :=
  intervalIntegral_tendsto_integral_Iic p.2 h tendsto_id

/-- The normalized potential tends to zero at the inward end. -/
theorem tendsto_layerPotential_atBot {E : Type*} {F : E × ℝ → ℝ} {y : E} :
    Tendsto (fun r : ℝ ↦ layerPotential F (y, r)) atBot (𝓝 0) :=
  by
    change Tendsto (fun r : ℝ ↦ ∫ t in Iic r, F (y, t)) atBot (𝓝 0)
    exact tendsto_integral_Iic_zero (a := fun r : ℝ ↦ r) tendsto_id

/-- The radial derivative is the integrand, including the left derivative at the top
of the layer. -/
theorem hasDerivWithinAt_layerPotential {E : Type*} {F : E × ℝ → ℝ} {y : E} {R₀ r : ℝ}
    (hr : r ≤ R₀) (hi : IntegrableOn (fun t ↦ F (y, t)) (Iic R₀))
    (hc : Continuous (fun t : ℝ ↦ F (y, t))) :
    HasDerivWithinAt (fun s ↦ layerPotential F (y, s)) (F (y, r)) (Iic R₀) r := by
  apply (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable r r)
    (hc.stronglyMeasurable.stronglyMeasurableAtFilter)
    hc.continuousAt |>.const_add (layerPotential F (y, r))).hasDerivWithinAt.congr
  · intro s hs
    simp only [layerPotential]
    rw [← intervalIntegral.integral_Iic_sub_Iic
      (hi.mono_set (Iic_subset_Iic.mpr hr)) (hi.mono_set (Iic_subset_Iic.mpr hs))]
    ring
  · simp [intervalIntegral.integral_same]

/-- The potential is uniquely determined on the layer by its radial derivative
and its vanishing limit at the inward end. -/
theorem eq_layerPotential_of_hasDerivAt_of_tendsto {E : Type*} {F : E × ℝ → ℝ}
    {y : E} {H : ℝ → ℝ} {R₀ r : ℝ} (hr : r ≤ R₀)
    (hh : ∀ t ≤ R₀, HasDerivAt H (F (y, t)) t) (ht : Tendsto H atBot (𝓝 0))
    (hi : IntegrableOn (fun t ↦ F (y, t)) (Iic R₀)) :
    H r = layerPotential F (y, r) := by
  have h := integral_Iic_of_hasDerivAt_of_tendsto' (a := r) (fun t ht' ↦ hh t (ht'.trans hr))
    (hi.mono_set (Iic_subset_Iic.mpr hr)) ht
  simpa only [layerPotential, sub_zero] using h.symm

/-- The leading potential is the closed primitive of the positive logarithmic root. -/
theorem layerPotential_layerRoot {Γ r : ℝ} (hΓ : 0 < Γ) :
    layerPotential (fun p : ℝ × ℝ ↦ layerRoot p.1 p.2 / 2) (Γ, r) = layerPrimitive Γ r :=
  integral_half_layer_root_Iic hΓ


section Jets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {U : Set E} {F : E × ℝ → ℝ} {Γ : E → ℝ}
variable {a M R₀ : ℝ} {C : ℕ → ℝ} {N : ℕ → ℕ}

/-- The mixed Taylor coefficients are obtained by integrating the corresponding
coefficients of the source in the radial variable. For each base point and finite
order, this identity comes from a Taylor series on an open neighborhood. -/
theorem hasFTaylorSeriesUpToOn_layerPotential
    (hU : IsOpen U) (ha : 0 < a) (hM : 0 < M)
    (hΓ : ∀ y ∈ U, a ≤ Γ y ∧ Γ y ≤ M)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set ℝ)))
    (hC : ∀ n, 0 ≤ C n)
    (hb : ∀ n y, y ∈ U → ∀ r ≤ R₀,
      ‖iteratedFDeriv ℝ n F (y, r)‖ ≤ C n * (1 + |r|) ^ N n * Real.exp (r / Γ y))
    {p : E × ℝ} (hp : p.1 ∈ U) (hr : p.2 ≤ R₀) (n : ℕ) :
    ∃ W : Set (E × ℝ), IsOpen W ∧ p ∈ W ∧
      HasFTaylorSeriesUpToOn (n : ℕ∞ω) (layerPotential F)
        (fun q i ↦ ∫ t in Iic q.2, iteratedFDeriv ℝ i F (q.1, t)) W := by
  let S := U ×ˢ (univ : Set ℝ)
  have hS : IsOpen S := hU.prod isOpen_univ
  let J := fun (i : ℕ) (q : E × ℝ) ↦ iteratedFDeriv ℝ i F q
  have hJ (i : ℕ) : ContinuousOn (J i) S := by
    have h := hF.continuousOn_iteratedFDerivWithin (m := i) (by simp) hS.uniqueDiffOn
    exact h.congr fun q hq ↦ (iteratedFDerivWithin_of_isOpen _ hS hq).symm
  let D := fun i : ℕ ↦ ‖J i (p.1, R₀)‖ + 1
  have hD (i : ℕ) : 0 ≤ D i := by dsimp [D]; positivity
  have hlocal : ∀ᶠ z in 𝓝 (p.1, R₀), ∀ i ∈ Iic n, ‖J i z‖ ≤ D i := by
    apply (finite_Iic n).eventually_all.mpr
    intro i _
    have hc : ContinuousAt (fun z ↦ ‖J i z‖) (p.1, R₀) :=
      (((hJ i) (p.1, R₀) ⟨hp, mem_univ _⟩).continuousAt
        (hS.mem_nhds ⟨hp, mem_univ _⟩)).norm
    have hlt : ‖J i (p.1, R₀)‖ < D i := lt_add_of_pos_right _ zero_lt_one
    exact (hc.eventually (Iio_mem_nhds hlt)).mono fun _ hz ↦ (mem_Iio.mp hz).le
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hlocal
  let W := S ∩ Metric.ball p (min 1 δ)
  have hW : IsOpen W := hS.inter Metric.isOpen_ball
  have hpW : p ∈ W := ⟨⟨hp, mem_univ _⟩, Metric.mem_ball_self (lt_min zero_lt_one hδ)⟩
  let B := fun i : ℕ ↦ C i * (1 + (|p.2| + 1)) ^ N i * Real.exp ((|p.2| + 1) / a)
    + D i / Real.exp (-1 / M)
  have hBe (i : ℕ) : 0 ≤ D i / Real.exp (-1 / M) :=
    div_nonneg (hD i) (Real.exp_pos _).le
  have hBc (i : ℕ) :
      0 ≤ C i * (1 + (|p.2| + 1)) ^ N i * Real.exp ((|p.2| + 1) / a) := by
    have := hC i
    positivity
  have htranslate (q : E × ℝ) (hq : q ∈ W) (t : ℝ) (ht : t ≤ 0)
      (i : ℕ) (hi : i ≤ n) : ‖J i (q.1, q.2 + t)‖ ≤ B i * layerMomentWeight M (N i) t := by
    have hdist := Metric.mem_ball.mp hq.2
    rw [Prod.dist_eq] at hdist
    have hy := (le_max_left _ _).trans_lt hdist
    have hz := (le_max_right _ _).trans_lt hdist
    have hqrad : |q.2| ≤ |p.2| + 1 := by
      have htri := abs_add_le (q.2 - p.2) p.2
      rw [sub_add_cancel] at htri
      rw [Real.dist_eq] at hz
      linarith only [htri, hz.trans_le (min_le_left 1 δ)]
    have haΓ := (hΓ q.1 hq.1.1).1
    have hΓpos := ha.trans_le haΓ
    by_cases hs : q.2 + t ≤ R₀
    · have hbound := hb i q.1 hq.1.1 (q.2 + t) hs
      have hbase : 1 + |q.2 + t| ≤ (1 + |q.2|) * (1 + |t|) := by
        have h := abs_add_le q.2 t
        nlinarith only [h, mul_nonneg (abs_nonneg q.2) (abs_nonneg t)]
      have hexp : (q.2 + t) / Γ q.1 ≤ (|p.2| + 1) / a + t / M := by
        rw [add_div]
        apply add_le_add
        · exact (div_le_div_of_nonneg_right ((le_abs_self _).trans hqrad) hΓpos.le).trans
            (div_le_div_of_nonneg_left (by positivity) ha haΓ)
        · exact (div_le_div_iff₀ hΓpos hM).mpr
            (mul_le_mul_of_nonpos_left (hΓ q.1 hq.1.1).2 ht)
      have hbase' := hbase.trans (mul_le_mul_of_nonneg_right (add_le_add_right hqrad 1)
        (by positivity : 0 ≤ 1 + |t|))
      calc
        _ ≤ C i * (1 + |q.2 + t|) ^ N i * Real.exp ((q.2 + t) / Γ q.1) := hbound
        _ ≤ C i * ((1 + (|p.2| + 1)) * (1 + |t|)) ^ N i *
            Real.exp ((|p.2| + 1) / a + t / M) := by
          have := hC i
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase' _) (hC i))
            (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le (by positivity)
        _ = (C i * (1 + (|p.2| + 1)) ^ N i * Real.exp ((|p.2| + 1) / a)) *
            layerMomentWeight M (N i) t := by rw [mul_pow, Real.exp_add, layerMomentWeight]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hBe i))
          (layerMomentWeight_nonneg ..)
    · rw [Real.dist_eq] at hz
      have hpos : 0 < q.2 + t - R₀ := by linarith only [lt_of_not_ge hs]
      have habs := (abs_lt.mp hz).2
      have hsδ : |q.2 + t - R₀| < δ := by
        rw [abs_of_pos hpos]
        linarith only [habs.trans_le (min_le_right 1 δ), ht, hr]
      have ht1 : -1 ≤ t := by linarith only [habs.trans_le (min_le_left 1 δ), hr, hpos]
      have hzball : (q.1, q.2 + t) ∈ Metric.ball (p.1, R₀) δ := by
        apply Metric.mem_ball.mpr
        rw [Prod.dist_eq, Real.dist_eq]
        exact max_lt (hy.trans_le (min_le_right 1 δ)) hsδ
      have hWlo : Real.exp (-1 / M) ≤ layerMomentWeight M (N i) t := by
        apply (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ht1 hM.le)).trans
        exact le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg t)))
      calc
        _ ≤ D i := hball hzball i hi
        _ = (D i / Real.exp (-1 / M)) * Real.exp (-1 / M) :=
          (div_mul_cancel₀ _ (Real.exp_pos _).ne').symm
        _ ≤ B i * layerMomentWeight M (N i) t :=
          mul_le_mul (le_add_of_nonneg_left (hBc i)) hWlo (Real.exp_pos _).le
            (add_nonneg (hBc i) (hBe i))
  let G := fun (q : E × ℝ) (t : ℝ) ↦ F (q + (0, t))
  have hG (t : ℝ) : ContDiffOn ℝ ∞ (fun q ↦ G q t) W :=
    hF.comp (contDiffOn_id.add contDiffOn_const) (fun q hq ↦
      ⟨by simpa only [Prod.fst_add, add_zero] using hq.1.1, mem_univ _⟩)
  have hshift (t : ℝ) (q : E × ℝ) (i : ℕ) :
      iteratedFDeriv ℝ i (fun z ↦ G z t) q = J i (q.1, q.2 + t) := by
    rw [show (fun z ↦ G z t) = (fun z ↦ F (z + (0, t))) from rfl,
      iteratedFDeriv_comp_add_right]
    have hq : q + (0, t) = (q.1, q.2 + t) :=
      Prod.ext (by simp only [Prod.fst_add, add_zero]) rfl
    rw [hq]
  have hTaylor := hasFTaylorSeriesUpToOn_integral_of_le_bound
    (μ := volume.restrict (Iic (0 : ℝ))) (F := G) (n := (n : ℕ∞ω))
    (p := fun q t i ↦ J i (q.1, q.2 + t))
    (bound := fun i t ↦ B i * layerMomentWeight M (N i) t) hW
    (by
      intro q hq i _
      have hc : Continuous (fun t : ℝ ↦ J i (q.1, q.2 + t)) :=
        ContinuousOn.comp_continuous (hJ i) (by fun_prop) (fun _ ↦ ⟨hq.1.1, mem_univ _⟩)
      exact hc.aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Iic fun t ht q hq i hi ↦
      htranslate q hq t (mem_Iic.mp ht) i (by exact_mod_cast hi))
    (fun i _ ↦ (integrableOn_layerMomentWeight hM (N i)).const_mul (B i))
    (ae_of_all _ fun t ↦ by
      have hT := ((hG t).of_le (show (n : ℕ∞ω) ≤ ∞ by simp)).ftaylorSeriesWithin hW.uniqueDiffOn
      apply hT.congr_series
      intro i _ q hq
      change iteratedFDerivWithin ℝ i (fun z ↦ G z t) W q = _
      rw [iteratedFDerivWithin_of_isOpen _ hW hq, hshift])
  refine ⟨W, hW, hpW, ?_⟩
  have hfun : (fun q ↦ ∫ t in Iic (0 : ℝ), G q t) = layerPotential F := by
    funext q
    rw [layerPotential_eq_integral_translate]
    apply integral_congr_ae
    exact ae_of_all _ fun t ↦ congrArg F (Prod.ext (by simp only [Prod.fst_add, add_zero]) rfl)
  rw [hfun] at hTaylor
  apply hTaylor.congr_series
  intro i _ q _
  simpa only [add_comm q.2] using
    integral_translate_Iic (fun t ↦ J i (q.1, t)) q.2


/-- The potential is jointly smooth at every point of the layer, including its top. -/
theorem contDiffAt_layerPotential
    (hU : IsOpen U) (ha : 0 < a) (hM : 0 < M)
    (hΓ : ∀ y ∈ U, a ≤ Γ y ∧ Γ y ≤ M)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set ℝ)))
    (hC : ∀ n, 0 ≤ C n)
    (hb : ∀ n y, y ∈ U → ∀ r ≤ R₀,
      ‖iteratedFDeriv ℝ n F (y, r)‖ ≤ C n * (1 + |r|) ^ N n * Real.exp (r / Γ y))
    {p : E × ℝ} (hp : p.1 ∈ U) (hr : p.2 ≤ R₀) :
    ContDiffAt ℝ ∞ (layerPotential F) p := by
  apply contDiffAt_infty.mpr
  intro n
  obtain ⟨W, hW, hpW, hT⟩ := hasFTaylorSeriesUpToOn_layerPotential hU ha hM hΓ hF hC hb hp hr n
  exact hT.contDiffOn.contDiffAt (hW.mem_nhds hpW)

/-- Every mixed derivative of the primitive is the integral of the corresponding
mixed derivative of the integrand. -/
theorem iteratedFDeriv_layerPotential
    (hU : IsOpen U) (ha : 0 < a) (hM : 0 < M)
    (hΓ : ∀ y ∈ U, a ≤ Γ y ∧ Γ y ≤ M)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set ℝ)))
    (hC : ∀ n, 0 ≤ C n)
    (hb : ∀ n y, y ∈ U → ∀ r ≤ R₀,
      ‖iteratedFDeriv ℝ n F (y, r)‖ ≤ C n * (1 + |r|) ^ N n * Real.exp (r / Γ y))
    {p : E × ℝ} (hp : p.1 ∈ U) (hr : p.2 ≤ R₀) (n : ℕ) :
    iteratedFDeriv ℝ n (layerPotential F) p =
      ∫ t in Iic p.2, iteratedFDeriv ℝ n F (p.1, t) := by
  obtain ⟨W, hW, hpW, hT⟩ := hasFTaylorSeriesUpToOn_layerPotential hU ha hM hΓ hF hC hb hp hr n
  rw [← iteratedFDerivWithin_of_isOpen n hW hpW]
  exact (hT.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := n) le_rfl hW.uniqueDiffOn hpW).symm

/-- Mixed jets preserve the exponential rate and incur zero polynomial degree loss.
The multiplying constant only depends on the upper rate bound and the degree. -/
theorem norm_iteratedFDeriv_layerPotential_le
    (hU : IsOpen U) (ha : 0 < a) (hM : 0 < M)
    (hΓ : ∀ y ∈ U, a ≤ Γ y ∧ Γ y ≤ M)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ (univ : Set ℝ)))
    (hC : ∀ n, 0 ≤ C n)
    (hb : ∀ n y, y ∈ U → ∀ r ≤ R₀,
      ‖iteratedFDeriv ℝ n F (y, r)‖ ≤ C n * (1 + |r|) ^ N n * Real.exp (r / Γ y))
    (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ y ∈ U, ∀ r ≤ R₀,
      ‖iteratedFDeriv ℝ n (layerPotential F) (y, r)‖ ≤
        K * C n * (1 + |r|) ^ N n * Real.exp (r / Γ y) := by
  obtain ⟨K, hK, hbound⟩ :=
    norm_integral_Iic_layer_le (V := (E × ℝ) [×n]→L[ℝ] ℝ) hM (N n)
  refine ⟨K, hK, fun y hy r hr ↦ ?_⟩
  rw [iteratedFDeriv_layerPotential hU ha hM hΓ hF hC hb (p := (y, r)) hy hr n]
  let S := U ×ˢ (univ : Set ℝ)
  have hS : IsOpen S := hU.prod isOpen_univ
  have hc : ContinuousOn (iteratedFDeriv ℝ n F) S :=
    (hF.continuousOn_iteratedFDerivWithin (m := n) (by simp) hS.uniqueDiffOn).congr
      fun q hq ↦ (iteratedFDerivWithin_of_isOpen _ hS hq).symm
  have hv : Continuous (fun t : ℝ ↦ iteratedFDeriv ℝ n F (y, t)) :=
    hc.comp_continuous (continuous_const.prodMk continuous_id) (fun _ ↦ ⟨hy, mem_univ _⟩)
  exact hbound (hC n) (ha.trans_le (hΓ y hy).1) (hΓ y hy).2 hv.aestronglyMeasurable (fun t ht ↦ hb n y hy t (ht.trans hr))

end Jets

/-- Integrating the forced layer mean preserves all its inward mixed jet bounds
on the interior of the positive coefficient interval. -/
theorem norm_iteratedFDeriv_layerPotential_layerLinear_left_bound
    {F : ℝ × ℝ → ℝ} {a M : ℝ} (ha : 0 < a) (haM : a < M)
    (hF : ContDiffOn ℝ ∞ F {p | 0 < p.1})
    (hsource : ∀ (k : ℕ) (v : Fin k → ℝ × ℝ), ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ,
      ∀ Γ r, a ≤ Γ → Γ ≤ M → r ≤ 0 →
        |iteratedFDeriv ℝ k F (Γ, r) v| ≤ C * (1 + |r|) ^ N * Real.exp (r / Γ))
    (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ Γ ∈ Ioo a M, ∀ r ≤ 0,
      ‖iteratedFDeriv ℝ n (layerPotential (fun p : ℝ × ℝ ↦
        layerLinear p.1 (layerRoot p.1) (fun t ↦ F (p.1, t)) p.2)) (Γ, r)‖ ≤
        C * (1 + |r|) ^ N * Real.exp (r / Γ) := by
  have hs : Ioo a M ×ˢ (univ : Set ℝ) ⊆ {p : ℝ × ℝ | 0 < p.1} :=
    fun _ hp ↦ ha.trans hp.1.1
  have hroot : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ layerRoot p.1 p.2)
      (Ioo a M ×ˢ (univ : Set ℝ)) := contDiffOn_layer_root.mono hs
  have hL := contDiffOn_layerLinear isOpen_Ioo (γ := id) contDiffOn_id
    hroot (hF.mono hs) (fun _ hy ↦ ha.trans hy.1)
    (fun _ hp ↦ layer_root_pos (hs hp))
  have hex := fun i ↦ norm_iteratedFDeriv_layerLinear_left_bound ha hF hsource i
  choose C hC N hN using hex
  have hb (i : ℕ) (y : ℝ) (hy : y ∈ Ioo a M) (r : ℝ) (hr : r ≤ 0) :
      ‖iteratedFDeriv ℝ i (fun p : ℝ × ℝ ↦
        layerLinear p.1 (layerRoot p.1) (fun t ↦ F (p.1, t)) p.2) (y, r)‖ ≤
        C i * (1 + |r|) ^ N i * Real.exp (r / y) :=
    hN i y r hy.1.le hy.2.le hr
  obtain ⟨K, hK, hbound⟩ := norm_iteratedFDeriv_layerPotential_le isOpen_Ioo ha (ha.trans haM)
    (Γ := id) (fun _ hy ↦ ⟨hy.1.le, hy.2.le⟩) hL (fun i ↦ (hC i).le) hb n
  exact ⟨K * C n, mul_pos hK (hC n), N n, hbound⟩


/-- The error from replacing the inward endpoint by a finite lower endpoint is
the discarded tail. Its polynomial degree is evaluated at the lower endpoint. -/
theorem norm_layerPotential_sub_intervalIntegral_le {E : Type*} {F : E × ℝ → ℝ}
    {M : ℝ} (hM : 0 < M) (N : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {y : E} {A Γ s r : ℝ}, 0 ≤ A → 0 < Γ → Γ ≤ M → s ≤ r →
      AEStronglyMeasurable (fun t ↦ F (y, t)) (volume.restrict (Iic r)) →
      (∀ t ≤ r, ‖F (y, t)‖ ≤ A * (1 + |t|) ^ N * Real.exp (t / Γ)) →
      ‖layerPotential F (y, r) - (∫ t in s..r, F (y, t))‖ ≤
        K * A * (1 + |s|) ^ N * Real.exp (s / Γ) := by
  obtain ⟨K, hK, hbound⟩ := norm_integral_Iic_layer_le (V := ℝ) hM N
  refine ⟨K, hK, ?_⟩
  intro y A Γ s r hA hΓ hΓM hs hm hb
  have hi := integrableOn_layerPotential_integrand hA hΓ hm hb
  have hsub := Iic_subset_Iic.mpr hs
  rw [layerPotential, ← intervalIntegral.integral_Iic_sub_Iic (hi.mono_set hsub) hi,
    sub_sub_cancel]
  exact hbound hA hΓ hΓM (hm.mono_measure (Measure.restrict_mono hsub le_rfl))
    (fun t ht ↦ hb t (ht.trans hs))

/-- Exact radial differentiation for the product appearing in the layer equation. -/
theorem hasDerivWithinAt_layerPotential_mul_half {E : Type*} {dB u : E × ℝ → ℝ}
    {y : E} {R₀ r : ℝ} (hr : r ≤ R₀)
    (hd : Continuous (fun t : ℝ ↦ dB (y, t))) (hu : Continuous (fun t : ℝ ↦ u (y, t)))
    {A Γ : ℝ} {N : ℕ} (hA : 0 ≤ A) (hΓ : 0 < Γ)
    (hb : ∀ t ≤ R₀, ‖dB (y, t) * u (y, t) / 2‖ ≤
      A * (1 + |t|) ^ N * Real.exp (t / Γ)) :
    HasDerivWithinAt
      (fun s ↦ layerPotential (fun p ↦ dB p * u p / 2) (y, s))
      (dB (y, r) * u (y, r) / 2) (Iic R₀) r := by
  have hc := (hd.mul hu).div_const (2 : ℝ)
  exact hasDerivWithinAt_layerPotential hr
    (integrableOn_layerPotential_integrand hA hΓ hc.aestronglyMeasurable hb) hc

/-- Specialization of the radial identity to the leading potential. -/
theorem hasDerivAt_layerPotential_layerRoot {Γ r : ℝ} (hΓ : 0 < Γ) :
    HasDerivAt
      (fun s ↦ layerPotential (fun p : ℝ × ℝ ↦ layerRoot p.1 p.2 / 2) (Γ, s))
      (layerRoot Γ r / 2) r := by
  rw [show (fun s ↦ layerPotential (fun p : ℝ × ℝ ↦ layerRoot p.1 p.2 / 2) (Γ, s)) =
      layerPrimitive Γ from funext fun _ ↦ layerPotential_layerRoot hΓ]
  exact hasDerivAt_layer_primitive hΓ

/-- The mixed inward bounds for the leading potential in the integral notation. -/
theorem iteratedFDeriv_layerPotential_layerRoot_left_bound {a M : ℝ}
    (ha : 0 < a) (n : ℕ) (v : Fin n → ℝ × ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ Γ r, a ≤ Γ → Γ ≤ M → r ≤ 0 →
      |iteratedFDeriv ℝ n (layerPotential (fun p : ℝ × ℝ ↦ layerRoot p.1 p.2 / 2))
          (Γ, r) v| ≤ C * (1 + |r|) ^ N * Real.exp (r / Γ) :=
  iteratedFDeriv_integral_half_layer_root_left_bound ha n v

end NLW
