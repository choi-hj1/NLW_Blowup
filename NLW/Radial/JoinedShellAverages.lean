module

public import NLW.Radial.JoinedConcreteOperator

import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Topology.CompactOpen
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.Integral

/-! # Radial kernel averages on the joined shell

Extend each transverse `L²`-valued shell slot by zero, average translations on the
line, and restrict back to the shell. The integral is taken in `L²` itself.
-/

public section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ENNReal NNReal symmDiff

namespace NLW

section Line

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

local notation "H" => Lp V 2 (volume : Measure ℝ)

/-- Translation by `v`, acting by pullback along `x ↦ x + v`. -/
@[expose] noncomputable def shellLineTranslate (v : ℝ) : H →ₗᵢ[ℝ] H :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x : ℝ => x + v) (measurePreserving_add_right volume v)

theorem shellLineTranslate_zero (u : H) : shellLineTranslate 0 u = u := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right volume (0 : ℝ))]
    with x hx
  exact hx.trans (congrArg u (add_zero x))

/-- Group law for line translations. -/
theorem shellLineTranslate_add_apply (v w : ℝ) (u : H) :
    shellLineTranslate (v + w) u = shellLineTranslate v (shellLineTranslate w u) := by
  change _ = Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ u)
  rw [← Lp.compMeasurePreserving_comp_apply]
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right volume (v + w)),
    Lp.coeFn_compMeasurePreserving u
      ((measurePreserving_add_right volume w).comp (measurePreserving_add_right volume v))]
    with x h₁ h₂
  have h₃ : (⇑u ∘ fun x => x + (v + w)) x = (⇑u ∘ (fun x => x + w) ∘ fun x => x + v) x := by
    simp only [Function.comp_apply]
    exact congrArg (fun y => (u : ℝ → V) y) (by ring)
  exact h₁.trans (h₃.trans h₂.symm)

/-- Line translations are isometries. -/
@[simp] theorem norm_shellLineTranslate (v : ℝ) (u : H) : ‖shellLineTranslate v u‖ = ‖u‖ :=
  LinearIsometry.norm_map _ _

-- Specialization of Mathlib's ContinuousPreimage argument to Lebesgue translations.
private theorem tendsto_shellTranslate_symmDiff {g : ℝ → C(ℝ, ℝ)} (hg : Continuous g)
    (hm : ∀ v, MeasurePreserving (g v) volume volume) (v : ℝ)
    {s : Set ℝ} (hs : NullMeasurableSet s volume) (hfin : volume s ≠ ∞) :
    Tendsto (fun a => volume ((g a ⁻¹' s) ∆ (g v ⁻¹' s))) (𝓝 v) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  wlog hso : IsOpen s generalizing s ε
  · have hp : 0 < ε / 3 := ENNReal.div_pos hε.ne' ENNReal.coe_ne_top
    obtain ⟨U, hUo, hU, hUs⟩ := hs.exists_isOpen_symmDiff_lt hfin hp.ne'
    have hmU := hUo.measurableSet.nullMeasurableSet (μ := (volume : Measure ℝ))
    filter_upwards [this hmU hU.ne _ hp hUo] with a ha
    have h1 := measure_symmDiff_le (μ := volume) (g a ⁻¹' s) (g a ⁻¹' U) (g v ⁻¹' s)
    have h2 := measure_symmDiff_le (μ := volume) (g a ⁻¹' U) (g v ⁻¹' U) (g v ⁻¹' s)
    refine h1.trans ((add_le_add_right h2 _).trans ?_)
    rw [← preimage_symmDiff, (hm a).measure_preimage (hs.symmDiff hmU), symmDiff_comm s U,
      ← preimage_symmDiff, (hm v).measure_preimage (hmU.symmDiff hs)]
    exact (add_le_add hUs.le (add_le_add ha hUs.le)).trans (by simp [← add_assoc])
  have hfin' : volume (g v ⁻¹' s) ≠ ∞ := by rwa [(hm v).measure_preimage hs]
  obtain ⟨K, hK, hKco, hKcl, hKμ⟩ :=
    ((hm v).measurable hso.measurableSet).exists_isCompact_isClosed_sdiff_lt hfin'
      (show ε / 2 ≠ 0 by simp [hε.ne'])
  filter_upwards [ContinuousMap.tendsto_nhds_compactOpen.mp (hg.tendsto v) K hKco s hso hK] with a ha
  rw [← ENNReal.add_halves ε]
  refine (measure_symmDiff_le _ K _).trans ?_
  rw [symmDiff_of_ge ha.subset_preimage, symmDiff_of_le hK]
  refine add_le_add ?_ hKμ.le
  have hKt := ne_top_of_le_ne_top hfin' (measure_mono hK)
  rw [measure_sdiff_le_iff_le_add hKcl.nullMeasurableSet ha.subset_preimage hKt,
    (hm a).measure_preimage hs, ← (hm v).measure_preimage hs,
    ← measure_sdiff_le_iff_le_add hKcl.nullMeasurableSet hK hKt]
  exact hKμ.le

/-- Strong continuity of line translations. -/
theorem continuous_shellLineTranslate (u : H) :
    Continuous fun v : ℝ => shellLineTranslate v u := by
  let g (v : ℝ) : C(ℝ, ℝ) := ⟨fun x => x + v, continuous_id.add continuous_const⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry _ (by
    change Continuous fun p : ℝ × ℝ => p.2 + p.1
    exact continuous_snd.add continuous_fst)
  let F (p : H × ℝ) := shellLineTranslate p.2 p.1
  have hF : Continuous F := by
    refine continuous_prod_of_dense_continuous_lipschitzWith F 1
      (Lp.simpleFunc.dense (by norm_num : (2 : ℝ≥0∞) ≠ ∞)) ?_
      (fun v => (shellLineTranslate v).isometry.lipschitzWith)
    intro f hf
    lift f to Lp.simpleFunc V 2 (volume : Measure ℝ) using hf
    induction f using Lp.simpleFunc.induction (by norm_num : (2 : ℝ≥0∞) ≠ ∞) with
    | add hfp hgp _ ihf ihg =>
      simpa only [F, AddSubgroup.coe_add, map_add, Pi.add_def] using ihf.add ihg
    | @indicatorConst c s hs hνs =>
      change Continuous fun v : ℝ => Lp.compMeasurePreserving (fun x : ℝ => x + v)
        (measurePreserving_add_right volume v) (↑(Lp.simpleFunc.indicatorConst 2 hs hνs.ne c) : H)
      simp only [Lp.simpleFunc.coe_indicatorConst, Lp.indicatorConstLp_compMeasurePreserving]
      exact continuous_indicatorConstLp_set (p := 2) (by norm_num) fun v =>
        tendsto_shellTranslate_symmDiff hg (measurePreserving_add_right volume) v
          hs.nullMeasurableSet hνs.ne
  exact hF.comp (continuous_const.prodMk continuous_id)

theorem inner_shellLineTranslate (v : ℝ) (u w : H) :
    ⟪shellLineTranslate v u, w⟫_ℝ = ⟪u, shellLineTranslate (-v) w⟫_ℝ := by
  have he : shellLineTranslate v (shellLineTranslate (-v) w) = w := by
    change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ w) = w
    rw [← Lp.compMeasurePreserving_comp_apply]
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving w
      ((measurePreserving_add_right volume (-v)).comp (measurePreserving_add_right volume v))]
      with x hx
    simpa [Function.comp_def] using hx
  rw [← (shellLineTranslate v).inner_map_map u (shellLineTranslate (-v) w), he]

section Kernel

variable (k : ℝ → ℝ) (hk : Integrable k) (τ : ℝ)

include hk in
private theorem integrable_shellLineKernel (u : H) :
    Integrable (fun v : ℝ => k v • shellLineTranslate (τ * v) u) := by
  have hm := hk.aestronglyMeasurable.smul
    ((continuous_shellLineTranslate u).comp ((continuous_const (y := τ)).mul continuous_id)).aestronglyMeasurable
  refine (integrable_norm_iff hm).mp ?_
  change Integrable (fun v => ‖k v • shellLineTranslate (τ * v) u‖)
  simpa only [norm_smul, LinearIsometry.norm_map] using hk.norm.mul_const ‖u‖

/-- Appendix B.1, for the radial variable: the Bochner average of translates on the full line.
-/
@[expose] noncomputable def shellLineKernel : H →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun u => ∫ v : ℝ, k v • shellLineTranslate (τ * v) u
      map_add' := fun u w => by
        simp only [map_add, smul_add]
        exact integral_add (integrable_shellLineKernel k hk τ u)
          (integrable_shellLineKernel k hk τ w)
      map_smul' := fun c u => by
        simp only [RingHom.id_apply, map_smul, smul_comm (k _) c, integral_smul] }
    (∫ v : ℝ, ‖k v‖) fun u => calc
      ‖∫ v : ℝ, k v • shellLineTranslate (τ * v) u‖ ≤
          ∫ v : ℝ, ‖k v • shellLineTranslate (τ * v) u‖ := norm_integral_le_integral_norm _
      _ = (∫ v : ℝ, ‖k v‖) * ‖u‖ := by
        simp only [norm_smul, LinearIsometry.norm_map, integral_mul_const]

/-- Lemma B.1: Young's `L¹ → (L² → L²)` bound from the Bochner triangle inequality. -/
theorem norm_shellLineKernel_le : ‖shellLineKernel (V := V) k hk τ‖ ≤ ∫ v : ℝ, ‖k v‖ :=
  LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ => norm_nonneg _) _

private theorem inner_shellLineKernel (u w : H) :
    ⟪shellLineKernel k hk τ u, w⟫_ℝ = ∫ v : ℝ, k v * ⟪u, shellLineTranslate (-(τ * v)) w⟫_ℝ := by
  rw [real_inner_comm w (shellLineKernel k hk τ u)]
  change (innerSL ℝ w) (∫ v : ℝ, k v • shellLineTranslate (τ * v) u) = _
  rw [← (innerSL ℝ w).integral_comp_comm (integrable_shellLineKernel k hk τ u)]
  congr 1
  funext v
  change ⟪w, k v • shellLineTranslate (τ * v) u⟫_ℝ = _
  rw [real_inner_comm (k v • shellLineTranslate (τ * v) u) w,
    real_inner_smul_left, inner_shellLineTranslate]

private theorem shellMeasurePreserving_neg :
    MeasurePreserving (fun v : ℝ => -v) volume volume := by
  refine ⟨measurable_neg, ?_⟩
  simpa using Real.map_volume_mul_left (a := -1) (by norm_num)

/-- Reflection preserves integrability of the line kernel. -/
theorem integrable_shellKernel_reflect {k : ℝ → ℝ} (hk : Integrable k) :
    Integrable (fun v => k (-v)) := shellMeasurePreserving_neg.integrable_comp_of_integrable hk

/-- Reflection of the kernel gives the adjoint. -/
theorem inner_shellLineKernel_reflect (u w : H) :
    ⟪shellLineKernel k hk τ u, w⟫_ℝ =
      ⟪u, shellLineKernel (fun v => k (-v))
        (integrable_shellKernel_reflect hk) τ w⟫_ℝ := by
  let f : ℝ → H := fun v => k (-v) • shellLineTranslate (τ * v) w
  have hf : Integrable f := integrable_shellLineKernel _ (integrable_shellKernel_reflect hk) τ w
  change ⟪shellLineKernel k hk τ u, w⟫_ℝ = (innerSL ℝ u) (∫ v, f v)
  rw [inner_shellLineKernel, ← (innerSL ℝ u).integral_comp_comm hf]
  have he := measurableEmbedding_neg.integral_map (μ := (volume : Measure ℝ))
    (fun v => (innerSL ℝ u) (f v))
  rw [shellMeasurePreserving_neg.map_eq] at he
  rw [he]
  simp only [f, neg_neg, mul_neg, map_smul, innerSL_apply_apply, smul_eq_mul]

/-- A mass-one kernel converges strongly to the identity as its width goes to zero. -/
theorem tendsto_shellLineKernel (hmass : ∫ v : ℝ, k v = 1) (u : H) :
    Tendsto (fun τ : ℝ => shellLineKernel k hk τ u) (𝓝 0) (𝓝 u) := by
  have ht := tendsto_integral_filter_of_dominated_convergence
    (l := 𝓝 (0 : ℝ)) (F := fun τ v : ℝ => k v • shellLineTranslate (τ * v) u)
    (f := fun v : ℝ => k v • u) (fun v => ‖k v‖ * ‖u‖)
    (Eventually.of_forall fun τ => (integrable_shellLineKernel k hk τ u).aestronglyMeasurable)
    (Eventually.of_forall fun τ => Eventually.of_forall fun v => by
      rw [norm_smul, LinearIsometry.norm_map])
    (hk.norm.mul_const _)
    (Eventually.of_forall fun v => by
      have hh := ((continuous_shellLineTranslate u).comp (continuous_id.mul (continuous_const (y := v)))).const_smul
        (k v)
      change Continuous (fun t : ℝ => k v • shellLineTranslate (t * v) u) at hh
      have h := hh.tendsto 0
      rwa [zero_mul, shellLineTranslate_zero] at h)
  change Tendsto (fun τ : ℝ => ∫ v : ℝ, k v • shellLineTranslate (τ * v) u) (𝓝 0) (𝓝 u)
  rwa [integral_smul_const, hmass, one_smul] at ht

end Kernel

section Restrict

variable (s : Set ℝ) (hs : MeasurableSet s)

local notation "Hs" => Lp V 2 (Measure.restrict (volume : Measure ℝ) s)

include hs in
theorem memLp_shellZeroExtend (u : Hs) :
    MemLp (s.indicator u) 2 (volume : Measure ℝ) :=
  (memLp_indicator_iff_restrict hs.nullMeasurableSet).2 (Lp.memLp u)

include hs in
theorem shellZeroExtend_ae (u : Hs) :
    (memLp_shellZeroExtend s hs u).toLp (s.indicator u) =ᵐ[volume] s.indicator u :=
  MemLp.coeFn_toLp _

/-- Zero extension of a restricted `L²` space, preserving the norm. -/
@[expose] noncomputable def shellZeroExtend : Hs →ₗᵢ[ℝ] H where
  toFun u := (memLp_shellZeroExtend s hs u).toLp (s.indicator u)
  map_add' u w := by
    apply Lp.ext
    filter_upwards [shellZeroExtend_ae s hs (u + w), shellZeroExtend_ae s hs u,
      shellZeroExtend_ae s hs w, Lp.coeFn_add ((memLp_shellZeroExtend s hs u).toLp _)
        ((memLp_shellZeroExtend s hs w).toLp _),
      (ae_restrict_iff' hs).1 (Lp.coeFn_add u w)] with x h₁ h₂ h₃ h₄ h₅
    change _ = _ at h₄
    rw [h₁, h₄, Pi.add_apply, h₂, h₃]
    by_cases hx : x ∈ s
    · simp only [indicator_of_mem hx]
      exact h₅ hx
    · simp [hx]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [shellZeroExtend_ae s hs (c • u), shellZeroExtend_ae s hs u,
      Lp.coeFn_smul c ((memLp_shellZeroExtend s hs u).toLp _),
      (ae_restrict_iff' hs).1 (Lp.coeFn_smul c u)] with x h₁ h₂ h₃ h₄
    rw [RingHom.id_apply, h₁, h₃, Pi.smul_apply, h₂]
    by_cases hx : x ∈ s
    · simp only [indicator_of_mem hx]
      exact h₄ hx
    · simp [hx]
  norm_map' u := by
    change ‖(memLp_shellZeroExtend s hs u).toLp _‖ = ‖u‖
    rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet, Lp.norm_def]

local notation "Res" => LpToLpRestrictCLM ℝ V ℝ (volume : Measure ℝ) 2 s

include hs in
/-- Restriction after zero extension is the identity. -/
theorem shellRestrict_zeroExtend (u : Hs) : Res (shellZeroExtend s hs u) = u := by
  apply Lp.ext
  filter_upwards [LpToLpRestrictCLM_coeFn ℝ s (shellZeroExtend s hs u),
    ae_mono (Measure.restrict_le_self) (shellZeroExtend_ae s hs u), ae_restrict_mem hs]
    with x h₁ h₂ hx
  exact h₁.trans (h₂.trans (indicator_of_mem hx _))

include hs in
/-- Zero extension and restriction are adjoint. -/
theorem inner_shellRestrict (u : H) (w : Hs) :
    ⟪Res u, w⟫_ℝ = ⟪u, shellZeroExtend s hs w⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' hs).1 (LpToLpRestrictCLM_coeFn ℝ s u),
    shellZeroExtend_ae s hs w] with x h₁ h₂
  rw [show shellZeroExtend s hs w x = _ from h₂]
  by_cases hx : x ∈ s
  · simp only [indicator_of_mem hx, h₁ hx]
  · simp [hx]

/-- Compress the line kernel to the slab by restriction after zero extension. -/
@[expose] noncomputable def shellRestrictedKernel (k : ℝ → ℝ) (hk : Integrable k) (τ : ℝ) : Hs →L[ℝ] Hs :=
  (Res).comp ((shellLineKernel k hk τ).comp (shellZeroExtend s hs).toContinuousLinearMap)

/-- Compression preserves the Young bound. -/
theorem norm_shellRestrictedKernel_le (k : ℝ → ℝ) (hk : Integrable k) (τ : ℝ) :
    ‖shellRestrictedKernel (V := V) s hs k hk τ‖ ≤ ∫ v : ℝ, ‖k v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun _ => norm_nonneg _) fun u => ?_
  change ‖Res (shellLineKernel k hk τ (shellZeroExtend s hs u))‖ ≤ _
  apply (norm_Lp_toLp_restrict_le s _).trans
  have hb := (shellLineKernel (V := V) k hk τ).le_of_opNorm_le
    (norm_shellLineKernel_le (V := V) k hk τ) (shellZeroExtend s hs u)
  rwa [LinearIsometry.norm_map] at hb

/-- Compression preserves the adjoint reflection law. -/
theorem inner_shellRestrictedKernel_reflect (k : ℝ → ℝ) (hk : Integrable k) (τ : ℝ) (u w : Hs) :
    ⟪shellRestrictedKernel s hs k hk τ u, w⟫_ℝ =
      ⟪u, shellRestrictedKernel s hs (fun v => k (-v))
        (integrable_shellKernel_reflect hk) τ w⟫_ℝ := by
  let x := shellLineKernel k hk τ (shellZeroExtend s hs u)
  let y := shellLineKernel (fun v => k (-v)) (integrable_shellKernel_reflect hk) τ (shellZeroExtend s hs w)
  change ⟪Res x, w⟫_ℝ = ⟪u, Res y⟫_ℝ
  calc
    _ = ⟪x, shellZeroExtend s hs w⟫_ℝ := inner_shellRestrict s hs x w
    _ = ⟪shellZeroExtend s hs u, y⟫_ℝ := inner_shellLineKernel_reflect k hk τ _ _
    _ = ⟪u, Res y⟫_ℝ := by rw [real_inner_comm (Res y) u, inner_shellRestrict s hs, real_inner_comm y]

/-- Compression preserves strong convergence to the identity. -/
theorem tendsto_shellRestrictedKernel (k : ℝ → ℝ) (hk : Integrable k)
    (hmass : ∫ v : ℝ, k v = 1) (u : Hs) :
    Tendsto (fun τ : ℝ => shellRestrictedKernel s hs k hk τ u) (𝓝 0) (𝓝 u) := by
  have ht := ((Res).continuous.tendsto (shellZeroExtend s hs u)).comp
    (tendsto_shellLineKernel k hk hmass (shellZeroExtend s hs u))
  rw [shellRestrict_zeroExtend s hs] at ht
  exact ht

private theorem shellLineKernel_const_mul (k : ℝ → ℝ) (hk : Integrable k) (c τ : ℝ) :
    shellLineKernel (V := V) (fun v => c * k v) (hk.const_mul c) τ = c • shellLineKernel k hk τ := by
  ext1 u
  change (∫ v : ℝ, (c * k v) • shellLineTranslate (τ * v) u) =
    c • (∫ v : ℝ, k v • shellLineTranslate (τ * v) u)
  simp only [mul_smul, integral_smul]

private theorem shellRestrictedKernel_congr {k l : ℝ → ℝ} (hk : Integrable k) (hl : Integrable l)
    (h : k = l) (τ : ℝ) : shellRestrictedKernel (V := V) s hs k hk τ = shellRestrictedKernel s hs l hl τ := by
  subst l
  rfl

/-- An even kernel induces a symmetric compressed operator. -/
theorem shellRestrictedKernel_symm (k : ℝ → ℝ) (hk : Integrable k) (he : ∀ v, k (-v) = k v)
    (τ : ℝ) (u w : Hs) :
    ⟪shellRestrictedKernel s hs k hk τ u, w⟫_ℝ = ⟪u, shellRestrictedKernel s hs k hk τ w⟫_ℝ := by
  have h := inner_shellRestrictedKernel_reflect s hs k hk τ u w
  rwa [shellRestrictedKernel_congr s hs _ hk (funext he) τ] at h

/-- An odd kernel induces a skew compressed operator. -/
theorem shellRestrictedKernel_skew (k : ℝ → ℝ) (hk : Integrable k) (ho : ∀ v, k (-v) = -k v)
    (τ : ℝ) (u w : Hs) :
    ⟪shellRestrictedKernel s hs k hk τ u, w⟫_ℝ = -⟪u, shellRestrictedKernel s hs k hk τ w⟫_ℝ := by
  have h := inner_shellRestrictedKernel_reflect s hs k hk τ u w
  have he : (fun v => k (-v)) = (fun v => (-1 : ℝ) * k v) := funext fun v => by rw [ho, neg_one_mul]
  rw [shellRestrictedKernel_congr s hs _ (hk.const_mul (-1)) he τ] at h
  change ⟪shellRestrictedKernel s hs k hk τ u, w⟫_ℝ =
    ⟪u, Res (shellLineKernel (fun v => (-1 : ℝ) * k v) (hk.const_mul (-1)) τ
      (shellZeroExtend s hs w))⟫_ℝ at h
  rw [shellLineKernel_const_mul] at h
  change ⟪shellRestrictedKernel s hs k hk τ u, w⟫_ℝ =
    ⟪u, Res ((-1 : ℝ) • shellLineKernel k hk τ (shellZeroExtend s hs w))⟫_ℝ at h
  rw [map_smul, real_inner_smul_right, neg_one_mul] at h
  exact h

/-- A radial translation on the interval, reading zero outside it. -/
@[expose] noncomputable def shellRestrictedTranslate (v : ℝ) : Hs →L[ℝ] Hs :=
  (Res).comp ((shellLineTranslate v).toContinuousLinearMap.comp (shellZeroExtend s hs).toContinuousLinearMap)

private theorem shellRestrictedTranslate_ae (v : ℝ) (u : Hs) :
    shellRestrictedTranslate s hs v u =ᵐ[volume.restrict s] fun x => s.indicator u (x + v) := by
  let e := shellZeroExtend s hs u
  let T := shellLineTranslate v e
  have hT : T =ᵐ[volume] fun x => e (x + v) :=
    Lp.coeFn_compMeasurePreserving e (measurePreserving_add_right volume v)
  have he := (measurePreserving_add_right volume v).quasiMeasurePreserving.ae (shellZeroExtend_ae s hs u)
  exact (LpToLpRestrictCLM_coeFn ℝ s T).trans (ae_mono Measure.restrict_le_self (hT.trans he))

/-- The commutator with one translation is controlled by the Lipschitz bound of the
operator-valued multiplier on the transverse fibres. -/
theorem norm_shellRestrictedTranslate_comm_le (v : ℝ) (M : Hs →L[ℝ] Hs) (m : ℝ → V →L[ℝ] V)
    {L : ℝ≥0} (hm : LipschitzWith L m)
    (hM : ∀ u : Hs, M u =ᵐ[volume.restrict s] fun x => m x (u x)) (u : Hs) :
    ‖shellRestrictedTranslate s hs v (M u) - M (shellRestrictedTranslate s hs v u)‖ ≤
      (L : ℝ) * |v| * ‖u‖ := by
  let U := shellRestrictedTranslate s hs v u
  let C : ℝ := (L : ℝ) * |v|
  have hU : ‖U‖ ≤ ‖u‖ := (norm_Lp_toLp_restrict_le s _).trans_eq (by
    change ‖shellLineTranslate v (shellZeroExtend s hs u)‖ = ‖u‖
    rw [LinearIsometry.norm_map, LinearIsometry.norm_map])
  have hm' := (measurePreserving_add_right volume v).quasiMeasurePreserving.ae
    ((ae_restrict_iff' hs).1 (hM u))
  have hb : ‖shellRestrictedTranslate s hs v (M u) - M U‖ ≤ ‖C • U‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub (shellRestrictedTranslate s hs v (M u)) (M U),
      Lp.coeFn_smul C U, hM U, shellRestrictedTranslate_ae s hs v (M u),
      shellRestrictedTranslate_ae s hs v u, ae_mono Measure.restrict_le_self hm'] with x h₁ h₂ h₃ h₄ h₅ h₆
    simp only [Pi.sub_apply] at h₁
    simp only [Pi.smul_apply] at h₂
    rw [h₁, h₂, h₃, h₄, h₅]
    by_cases hx : x + v ∈ s
    · simp only [indicator_of_mem hx]
      rw [h₆ hx, norm_smul, Real.norm_of_nonneg (by dsimp [C]; positivity)]
      change ‖(m (x + v) - m x) (u (x + v))‖ ≤ C * ‖u (x + v)‖
      refine ((m (x + v) - m x).le_opNorm (u (x + v))).trans ?_
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa only [C, add_sub_cancel_left, Real.norm_eq_abs] using hm.norm_sub_le (x + v) x
    · simp [hx]
  exact hb.trans (by rw [norm_smul, Real.norm_of_nonneg (by dsimp [C]; positivity)]; gcongr)

private theorem shellRestrictedKernel_apply_integral (k : ℝ → ℝ) (hk : Integrable k) (τ : ℝ) (u : Hs) :
    shellRestrictedKernel s hs k hk τ u = ∫ v : ℝ, k v • shellRestrictedTranslate s hs (τ * v) u := by
  change Res (∫ v : ℝ, k v • shellLineTranslate (τ * v) (shellZeroExtend s hs u)) = _
  rw [← (Res).integral_comp_comm (integrable_shellLineKernel k hk τ (shellZeroExtend s hs u))]
  simp only [map_smul]
  rfl

private theorem integrable_shellRestrictedKernel (k : ℝ → ℝ) (hk : Integrable k) (τ : ℝ) (u : Hs) :
    Integrable (fun v : ℝ => k v • shellRestrictedTranslate s hs (τ * v) u) := by
  have h := (Res).integrable_comp (integrable_shellLineKernel k hk τ (shellZeroExtend s hs u))
  simp only [map_smul] at h
  exact h

/-- Lemma B.1: a Lipschitz translation commutator costs one first kernel moment. This also applies
to operators which are not fibrewise multipliers. -/
theorem norm_shellRestrictedKernel_comm_le_of_translate (k : ℝ → ℝ) (hk : Integrable k)
    (hki : Integrable fun v : ℝ => ‖k v‖ * |v|) (τ : ℝ)
    (M : Hs →L[ℝ] Hs) {L : ℝ≥0}
    (hshift : ∀ v : ℝ, ∀ u : Hs,
      ‖shellRestrictedTranslate s hs v (M u) - M (shellRestrictedTranslate s hs v u)‖ ≤
        (L : ℝ) * |v| * ‖u‖) :
    ‖(shellRestrictedKernel s hs k hk τ).comp M - M.comp (shellRestrictedKernel s hs k hk τ)‖ ≤
      ((L : ℝ) * |τ|) * ∫ v : ℝ, ‖k v‖ * |v| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity)
    (integral_nonneg fun _ => by positivity)) fun u => ?_
  change ‖shellRestrictedKernel s hs k hk τ (M u) - M (shellRestrictedKernel s hs k hk τ u)‖ ≤ _
  rw [shellRestrictedKernel_apply_integral, shellRestrictedKernel_apply_integral,
    ← M.integral_comp_comm (integrable_shellRestrictedKernel s hs k hk τ u)]
  let f := fun v : ℝ => k v • shellRestrictedTranslate s hs (τ * v) (M u)
  let g := fun v : ℝ => M (k v • shellRestrictedTranslate s hs (τ * v) u)
  have hf : Integrable f := integrable_shellRestrictedKernel s hs k hk τ (M u)
  have hg : Integrable g := M.integrable_comp (integrable_shellRestrictedKernel s hs k hk τ u)
  change ‖(∫ v, f v) - (∫ v, g v)‖ ≤ _
  rw [← integral_sub hf hg]
  apply (norm_integral_le_integral_norm _).trans
  rw [← integral_const_mul, ← integral_mul_const]
  refine integral_mono ((hf.sub hg).norm) ((hki.const_mul _).mul_const _) fun v => ?_
  change ‖f v - g v‖ ≤ _
  simp only [f, g, map_smul, ← smul_sub, norm_smul]
  refine (mul_le_mul_of_nonneg_left (hshift (τ * v) u) (norm_nonneg _)).trans ?_
  rw [abs_mul]
  exact le_of_eq (by ring)

/-- Lemma B.1: first moment bound for a fibrewise Lipschitz multiplier. -/
theorem norm_shellRestrictedKernel_comm_le (k : ℝ → ℝ) (hk : Integrable k)
    (hki : Integrable fun v : ℝ => ‖k v‖ * |v|) (τ : ℝ)
    (M : Hs →L[ℝ] Hs) (m : ℝ → V →L[ℝ] V) {L : ℝ≥0} (hm : LipschitzWith L m)
    (hM : ∀ u : Hs, M u =ᵐ[volume.restrict s] fun x => m x (u x)) :
    ‖(shellRestrictedKernel s hs k hk τ).comp M - M.comp (shellRestrictedKernel s hs k hk τ)‖ ≤
      ((L : ℝ) * |τ|) * ∫ v : ℝ, ‖k v‖ * |v| :=
  norm_shellRestrictedKernel_comm_le_of_translate s hs k hk hki τ M
    (fun v => norm_shellRestrictedTranslate_comm_le s hs v M m hm hM)

end Restrict
end Line

/-- The bump function used to build the radial profile. -/
@[expose] noncomputable def joinedShellBump : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The fixed even mass-one profile for radial averaging in Appendix B.1. -/
@[expose] noncomputable def joinedShellKernel (v : ℝ) : ℝ := joinedShellBump v / ∫ x, joinedShellBump x

private theorem integrable_joinedShellBump : Integrable joinedShellBump :=
  joinedShellBump.continuous.integrable_of_hasCompactSupport joinedShellBump.hasCompactSupport

private theorem joinedShellBump_integral_pos : 0 < ∫ x, joinedShellBump x := by
  refine integral_pos_of_integrable_nonneg_ne_zero (x := (0 : ℝ)) joinedShellBump.continuous
    integrable_joinedShellBump (fun x => joinedShellBump.nonneg) ?_
  rw [joinedShellBump.one_of_mem_closedBall
    (Metric.mem_closedBall_self joinedShellBump.rIn_pos.le)]
  exact one_ne_zero

/-- The fixed radial profile is integrable. -/
theorem integrable_joinedShellKernel : Integrable joinedShellKernel :=
  integrable_joinedShellBump.div_const _

private theorem integral_joinedShellKernel : ∫ x, joinedShellKernel x = 1 := by
  simp only [joinedShellKernel, integral_div, div_self joinedShellBump_integral_pos.ne']

private theorem joinedShellKernel_nonneg (v : ℝ) : 0 ≤ joinedShellKernel v :=
  div_nonneg joinedShellBump.nonneg joinedShellBump_integral_pos.le

private theorem hasCompactSupport_joinedShellKernel : HasCompactSupport joinedShellKernel :=
  joinedShellBump.hasCompactSupport.comp_left (g := fun y : ℝ => y / ∫ x, joinedShellBump x) (zero_div _)

private theorem contDiff_joinedShellKernel : ContDiff ℝ 2 joinedShellKernel :=
  joinedShellBump.contDiff.div_const _

theorem integrable_deriv_joinedShellKernel : Integrable (deriv joinedShellKernel) :=
  (contDiff_joinedShellKernel.continuous_deriv (by norm_num)).integrable_of_hasCompactSupport
    hasCompactSupport_joinedShellKernel.deriv

private theorem joinedShellKernel_even (v : ℝ) : joinedShellKernel (-v) = joinedShellKernel v :=
  congrArg (fun x : ℝ => x / ∫ y, joinedShellBump y) (joinedShellBump.neg v)

private theorem deriv_joinedShellKernel_odd (v : ℝ) :
    deriv joinedShellKernel (-v) = -deriv joinedShellKernel v := by
  have h := deriv_comp_neg (f := joinedShellKernel) (x := v)
  rw [show (fun v => joinedShellKernel (-v)) = joinedShellKernel from funext joinedShellKernel_even] at h
  rw [h, neg_neg]

/-- Section 5.4: the radial component of `Π_τ` on the actual `joinedFluxSlot` codomain, using zero
extension. -/
@[expose] noncomputable def joinedShellAverage (a b S τ : ℝ) :
    JoinedPhysicalShellScalarL2 a b S →L[ℝ] JoinedPhysicalShellScalarL2 a b S :=
  shellRestrictedKernel (Ioc a b) measurableSet_Ioc joinedShellKernel integrable_joinedShellKernel τ

/-- Lemma B.1: the differentiated radial average, with kernel `-k'(v)/τ` in the rescaled translation
parameter. -/
@[expose] noncomputable def joinedShellAverageDeriv (a b S τ : ℝ) :
    JoinedPhysicalShellScalarL2 a b S →L[ℝ] JoinedPhysicalShellScalarL2 a b S :=
  shellRestrictedKernel (Ioc a b) measurableSet_Ioc (fun v => (-τ⁻¹) * deriv joinedShellKernel v)
    (integrable_deriv_joinedShellKernel.const_mul _) τ

/-- The radial average is symmetric. -/
theorem joinedShellAverage_symm (a b S τ : ℝ) (u w : JoinedPhysicalShellScalarL2 a b S) :
    ⟪joinedShellAverage a b S τ u, w⟫_ℝ = ⟪u, joinedShellAverage a b S τ w⟫_ℝ :=
  shellRestrictedKernel_symm _ _ _ _ joinedShellKernel_even _ _ _

/-- The radial average is a contraction. -/
theorem norm_joinedShellAverage_le (a b S τ : ℝ) : ‖joinedShellAverage a b S τ‖ ≤ 1 := by
  refine (norm_shellRestrictedKernel_le (Ioc a b) measurableSet_Ioc
    joinedShellKernel integrable_joinedShellKernel τ).trans ?_
  simp_rw [Real.norm_of_nonneg (joinedShellKernel_nonneg _)]
  exact integral_joinedShellKernel.le

/-- The differentiated radial average is skew. -/
theorem joinedShellAverageDeriv_skew (a b S τ : ℝ) (u w : JoinedPhysicalShellScalarL2 a b S) :
    ⟪joinedShellAverageDeriv a b S τ u, w⟫_ℝ = -⟪u, joinedShellAverageDeriv a b S τ w⟫_ℝ := by
  unfold joinedShellAverageDeriv
  exact shellRestrictedKernel_skew _ _ _ _
    (fun v => by rw [deriv_joinedShellKernel_odd, mul_neg]) _ u w

/-- The differentiated radial average costs at most a fixed kernel constant divided by `|τ|`. -/
theorem norm_joinedShellAverageDeriv_le (a b S τ : ℝ) :
    ‖joinedShellAverageDeriv a b S τ‖ ≤ |τ|⁻¹ * (∫ v : ℝ, ‖deriv joinedShellKernel v‖) := by
  refine (norm_shellRestrictedKernel_le (Ioc a b) measurableSet_Ioc _ _ τ).trans ?_
  simp only [norm_mul, norm_neg, norm_inv, Real.norm_eq_abs τ, integral_const_mul, le_refl]

/-- Lemma B.1: strong convergence of the radial average to the identity on the flux slot. -/
theorem tendsto_joinedShellAverage (a b S : ℝ) (u : JoinedPhysicalShellScalarL2 a b S) :
    Tendsto (fun τ : ℝ => joinedShellAverage a b S τ u) (𝓝 0) (𝓝 u) :=
  tendsto_shellRestrictedKernel _ _ _ _ integral_joinedShellKernel u

section Derivative

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

local notation "H" => Lp V 2 (volume : Measure ℝ)

private theorem shellLineTranslate_add (u : H) (t v : ℝ) :
    shellLineTranslate t (shellLineTranslate v u) = shellLineTranslate (t + v) u := by
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ u) = _
  rw [← Lp.compMeasurePreserving_comp_apply]
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving u
    ((measurePreserving_add_right volume v).comp (measurePreserving_add_right volume t)),
    Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right volume (t + v))] with x h₁ h₂
  exact h₁.trans ((congrArg u (add_assoc x t v)).trans h₂.symm)

private theorem shellLineTranslate_kernel_comm (k : ℝ → ℝ) (hk : Integrable k) (τ t : ℝ) (u : H) :
    shellLineTranslate t (shellLineKernel k hk τ u) = shellLineKernel k hk τ (shellLineTranslate t u) := by
  change (shellLineTranslate t).toContinuousLinearMap (∫ v : ℝ, k v • shellLineTranslate (τ * v) u) =
    ∫ v : ℝ, k v • shellLineTranslate (τ * v) (shellLineTranslate t u)
  rw [← (shellLineTranslate t).toContinuousLinearMap.integral_comp_comm (integrable_shellLineKernel k hk τ u)]
  congr 1
  funext v
  change shellLineTranslate t (k v • shellLineTranslate (τ * v) u) = _
  rw [map_smul, shellLineTranslate_add, shellLineTranslate_add, add_comm t]

private theorem joinedShellKernel_tsupport : tsupport joinedShellKernel ⊆ Metric.closedBall 0 1 := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro v hv
  apply Metric.ball_subset_closedBall
  change v ∈ Metric.ball (0 : ℝ) joinedShellBump.rOut
  rw [← joinedShellBump.support_eq]
  exact fun h => hv (show joinedShellKernel v = 0 from by rw [joinedShellKernel, h, zero_div])

private theorem hasDerivAt_shellLineKernel_shift (τ : ℝ) (u : H) :
    HasDerivAt (fun t : ℝ => shellLineTranslate (τ * t)
      (shellLineKernel joinedShellKernel integrable_joinedShellKernel τ u))
      (-(shellLineKernel (deriv joinedShellKernel) integrable_deriv_joinedShellKernel τ u)) 0 := by
  let F (t v : ℝ) := joinedShellKernel (v - t) • shellLineTranslate (τ * v) u
  let G (t v : ℝ) := (-deriv joinedShellKernel (v - t)) • shellLineTranslate (τ * v) u
  have hcont : Continuous (deriv joinedShellKernel) := contDiff_joinedShellKernel.continuous_deriv (by norm_num)
  obtain ⟨B, hB⟩ := hasCompactSupport_joinedShellKernel.deriv.exists_bound_of_continuous hcont
  have hBn := (norm_nonneg _).trans (hB 0)
  let K := Metric.closedBall (0 : ℝ) 2
  let bound := K.indicator (fun _ => B * ‖u‖)
  have hbound : Integrable bound := (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
    (integrableOn_const ((isCompact_closedBall (0 : ℝ) 2).measure_lt_top.ne))
  have hF (t : ℝ) : Continuous (F t) :=
    (contDiff_joinedShellKernel.continuous.comp (continuous_id.sub continuous_const)).smul
      ((continuous_shellLineTranslate u).comp ((continuous_const (y := τ)).mul continuous_id))
  have hG (t : ℝ) : Continuous (G t) :=
    (hcont.comp (continuous_id.sub continuous_const)).neg.smul
      ((continuous_shellLineTranslate u).comp ((continuous_const (y := τ)).mul continuous_id))
  have hd (v t : ℝ) : HasDerivAt (fun t => F t v) (G t v) t := by
    have h := ((contDiff_joinedShellKernel.differentiable (by norm_num) (v - t)).hasDerivAt.comp t
      ((hasDerivAt_const t v).sub (hasDerivAt_id t))).smul_const (shellLineTranslate (τ * v) u)
    simpa only [F, G, Function.comp_apply, zero_sub, mul_neg, mul_one] using h
  have hb (v : ℝ) (t : ℝ) (ht : t ∈ Metric.ball (0 : ℝ) 1) : ‖G t v‖ ≤ bound v := by
    by_cases hv : v ∈ K
    · change ‖G t v‖ ≤ K.indicator (fun _ => B * ‖u‖) v
      rw [indicator_of_mem hv]
      simp only [G, norm_smul, norm_neg, LinearIsometry.norm_map]
      exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
    · have hzero : deriv joinedShellKernel (v - t) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro h
        have h1 := joinedShellKernel_tsupport (tsupport_deriv_subset h)
        have hv' : ‖v‖ ≤ 2 := calc
          ‖v‖ = ‖v - t + t‖ := by rw [sub_add_cancel]
          _ ≤ ‖v - t‖ + ‖t‖ := norm_add_le _ _
          _ ≤ 1 + 1 := add_le_add (by simpa [Metric.mem_closedBall, dist_zero_right] using h1)
            (by simpa [Metric.mem_ball, dist_zero_right] using (show dist t 0 < 1 from ht).le)
          _ = 2 := by norm_num
        exact hv (by simpa [K, Metric.mem_closedBall, dist_zero_right] using hv')
      simp [G, hzero, bound, hv]
  have hi : Integrable (F 0) := by
    simpa only [F, sub_zero] using integrable_shellLineKernel joinedShellKernel integrable_joinedShellKernel τ u
  have hh := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (bound := bound) (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    (Eventually.of_forall fun t => (hF t).aestronglyMeasurable) hi (hG 0).aestronglyMeasurable
    (Eventually.of_forall hb) hbound (Eventually.of_forall fun v t _ => hd v t)).2
  have he (t : ℝ) : (∫ v, F t v) = shellLineTranslate (τ * t)
      (shellLineKernel joinedShellKernel integrable_joinedShellKernel τ u) := by
    change (∫ v, F t v) = (shellLineTranslate (τ * t)).toContinuousLinearMap
      (∫ v : ℝ, joinedShellKernel v • shellLineTranslate (τ * v) u)
    rw [← (shellLineTranslate (τ * t)).toContinuousLinearMap.integral_comp_comm
      (integrable_shellLineKernel joinedShellKernel integrable_joinedShellKernel τ u)]
    rw [← integral_add_right_eq_self (F t) t]
    congr 1
    funext v
    change F t (v + t) = shellLineTranslate (τ * t) (joinedShellKernel v • shellLineTranslate (τ * v) u)
    rw [map_smul, shellLineTranslate_add, ← mul_add, add_comm t v]
    simp [F]
  have he' : (∫ v, G 0 v) = -(shellLineKernel (deriv joinedShellKernel) integrable_deriv_joinedShellKernel τ u) := by
    change (∫ v, G 0 v) = -(∫ v : ℝ, deriv joinedShellKernel v • shellLineTranslate (τ * v) u)
    simp only [G, sub_zero, neg_smul, integral_neg]
  rw [funext he, he'] at hh
  exact hh

private theorem hasDerivAt_shellLineAverage (τ : ℝ) (hτ : τ ≠ 0) (e : H) :
    HasDerivAt (fun t : ℝ => shellLineTranslate t
      (shellLineKernel joinedShellKernel integrable_joinedShellKernel τ e))
      (shellLineKernel (fun v => -τ⁻¹ * deriv joinedShellKernel v)
        (integrable_deriv_joinedShellKernel.const_mul _) τ e) 0 := by
  have h := (hasDerivAt_shellLineKernel_shift τ e).scomp_of_eq 0
    ((hasDerivAt_id (0 : ℝ)).div_const τ) (by simp)
  have hf (t : ℝ) : τ * (id t / τ) = t := by
    change τ * (t / τ) = t
    field_simp
  change HasDerivAt (fun t : ℝ => shellLineTranslate (τ * (id t / τ))
    (shellLineKernel joinedShellKernel integrable_joinedShellKernel τ e)) _ 0 at h
  rw [shellLineKernel_const_mul (deriv joinedShellKernel) integrable_deriv_joinedShellKernel]
  change HasDerivAt _ ((-τ⁻¹ : ℝ) • shellLineKernel (deriv joinedShellKernel)
    integrable_deriv_joinedShellKernel τ e) 0
  simpa only [hf, one_div, smul_neg, neg_smul] using h

/-- Lemma B.1: the differentiated average is the strong derivative of the averaged zero extension,
taken before restriction to the shell. -/
theorem hasDerivAt_joinedShellAverage (a b S τ : ℝ) (hτ : τ ≠ 0)
    (u : JoinedPhysicalShellScalarL2 a b S) :
    HasDerivAt (fun t : ℝ =>
      LpToLpRestrictCLM ℝ _ ℝ (volume : Measure ℝ) 2 (Ioc a b)
        (shellLineTranslate t (shellLineKernel joinedShellKernel integrable_joinedShellKernel τ
          (shellZeroExtend (Ioc a b) measurableSet_Ioc u))))
      (joinedShellAverageDeriv a b S τ u) 0 := by
  let e := shellZeroExtend (Ioc a b) measurableSet_Ioc u
  let R := LpToLpRestrictCLM ℝ (Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure)) ℝ
    (volume : Measure ℝ) 2 (Ioc a b)
  have h := (hasDerivAt_shellLineKernel_shift τ e).scomp_of_eq 0
    ((hasDerivAt_id (0 : ℝ)).div_const τ) (by simp)
  have hh := R.hasFDerivAt.comp_hasDerivAt 0 h
  have hf (t : ℝ) : τ * (id t / τ) = t := by
    change τ * (t / τ) = t
    field_simp
  change HasDerivAt (fun t : ℝ => R (shellLineTranslate (τ * (id t / τ))
    (shellLineKernel joinedShellKernel integrable_joinedShellKernel τ e)))
    (R ((1 / τ : ℝ) • -(shellLineKernel (deriv joinedShellKernel) integrable_deriv_joinedShellKernel τ e))) 0 at hh
  simp only [hf, one_div, smul_neg] at hh
  change HasDerivAt _
    (R (shellLineKernel (fun v => -τ⁻¹ * deriv joinedShellKernel v)
      (integrable_deriv_joinedShellKernel.const_mul _) τ e)) 0
  rw [shellLineKernel_const_mul (deriv joinedShellKernel) integrable_deriv_joinedShellKernel]
  change HasDerivAt _ (R ((-τ⁻¹ : ℝ) • shellLineKernel (deriv joinedShellKernel)
    integrable_deriv_joinedShellKernel τ e)) 0
  rwa [neg_smul]

private theorem hasDerivAt_shellLineTranslate_mul (M M' : H →L[ℝ] H)
    (hM : HasDerivAt (fun t : ℝ => (shellLineTranslate t).toContinuousLinearMap.comp
      (M.comp (shellLineTranslate (-t)).toContinuousLinearMap)) M' 0)
    (u u' : H) (hu : HasDerivAt (fun t : ℝ => shellLineTranslate t u) u' 0) :
    HasDerivAt (fun t : ℝ => shellLineTranslate t (M u)) (M' u + M u') 0 := by
  have h := hM.clm_apply hu
  have he (t : ℝ) : shellLineTranslate (-t) (shellLineTranslate t u) = u := by
    rw [shellLineTranslate_add, neg_add_cancel, shellLineTranslate_zero]
  have hfun : (fun t : ℝ => ((shellLineTranslate t).toContinuousLinearMap.comp
      (M.comp (shellLineTranslate (-t)).toContinuousLinearMap)) (shellLineTranslate t u)) =
      (fun t : ℝ => shellLineTranslate t (M u)) := by
    funext t
    change shellLineTranslate t (M (shellLineTranslate (-t) (shellLineTranslate t u))) = _
    rw [he]
  rw [hfun] at h
  simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    neg_zero, shellLineTranslate_zero] using h

/-- Section 5.4, (5.37), Leibniz rule: if the zero-supported coefficient has an operator-norm
translation derivative, the exact two-average Leibniz identity holds on the shell. The hypothesis
concerns only translations of the coefficient, not the smoothing. -/
theorem joinedShellAverage_leibniz_of_hasDerivAt (a b S τ : ℝ) (hτ : τ ≠ 0)
    (P P' : JoinedPhysicalShellScalarL2 a b S →L[ℝ] JoinedPhysicalShellScalarL2 a b S)
    (hP : let E := (shellZeroExtend (V := Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure))
        (Ioc a b) measurableSet_Ioc).toContinuousLinearMap
      let R := LpToLpRestrictCLM ℝ _ ℝ (volume : Measure ℝ) 2 (Ioc a b)
      HasDerivAt (fun t : ℝ => (shellLineTranslate t).toContinuousLinearMap.comp
        ((E.comp (P.comp R)).comp (shellLineTranslate (-t)).toContinuousLinearMap))
        (E.comp (P'.comp R)) 0) :
    (joinedShellAverageDeriv a b S τ).comp (P.comp (joinedShellAverage a b S τ)) =
      (joinedShellAverage a b S τ).comp (P'.comp (joinedShellAverage a b S τ)) +
        (joinedShellAverage a b S τ).comp (P.comp (joinedShellAverageDeriv a b S τ)) := by
  let E := (shellZeroExtend (V := Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure))
    (Ioc a b) measurableSet_Ioc).toContinuousLinearMap
  let R := LpToLpRestrictCLM ℝ (Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure)) ℝ
    (volume : Measure ℝ) 2 (Ioc a b)
  let K := shellLineKernel (V := Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure))
    joinedShellKernel integrable_joinedShellKernel τ
  let D := shellLineKernel (V := Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure))
    (fun v => -τ⁻¹ * deriv joinedShellKernel v) (integrable_deriv_joinedShellKernel.const_mul _) τ
  ext1 u
  change R (D (E (P (R (K (E u)))))) = R (K (E (P' (R (K (E u)))))) + R (K (E (P (R (D (E u))))))
  have h₁ := hasDerivAt_shellLineAverage τ hτ (E (P (R (K (E u)))))
  have h₂ := hasDerivAt_shellLineTranslate_mul (E.comp (P.comp R)) (E.comp (P'.comp R)) hP
    (K (E u)) (D (E u)) (hasDerivAt_shellLineAverage τ hτ (E u))
  have heq : (fun t : ℝ => shellLineTranslate t (K (E (P (R (K (E u))))))) =
      (fun t : ℝ => K (shellLineTranslate t (E (P (R (K (E u))))))) :=
    funext fun t => shellLineTranslate_kernel_comm _ _ τ t _
  change HasDerivAt (fun t : ℝ => shellLineTranslate t (K (E (P (R (K (E u))))))) _ 0 at h₁
  rw [heq] at h₁
  have he := h₁.unique (K.hasFDerivAt.comp_hasDerivAt 0 h₂)
  change D (E (P (R (K (E u))))) = K (E (P' (R (K (E u)))) + E (P (R (D (E u))))) at he
  rw [he, map_add, map_add]

end Derivative

section Commutator

variable {a b S : ℝ}

local notation "Vx" => Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure)
local notation "Hx" => JoinedPhysicalShellScalarL2 a b S

private theorem integrable_shellKernel_moment {k : ℝ → ℝ} (hc : Continuous k)
    (hs : HasCompactSupport k) : Integrable (fun v : ℝ => ‖k v‖ * |v|) :=
  (hc.norm.mul continuous_abs).integrable_of_hasCompactSupport hs.norm.mul_right

/-- Lemma B.1(ii): commuting a Lipschitz radial multiplier past `Π_τ` gains one power of the width.
-/
theorem norm_joinedShellAverage_comm_le (τ : ℝ) (M : Hx →L[ℝ] Hx) (m : ℝ → Vx →L[ℝ] Vx)
    {L : ℝ≥0} (hm : LipschitzWith L m)
    (hM : ∀ u : Hx, M u =ᵐ[shellIntervalMeasure a b] fun x => m x (u x)) :
    ‖(joinedShellAverage a b S τ).comp M - M.comp (joinedShellAverage a b S τ)‖ ≤
      ((L : ℝ) * |τ|) * ∫ v : ℝ, ‖joinedShellKernel v‖ * |v| :=
  norm_shellRestrictedKernel_comm_le (Ioc a b) measurableSet_Ioc _ _
    (integrable_shellKernel_moment contDiff_joinedShellKernel.continuous hasCompactSupport_joinedShellKernel)
    τ M m hm hM

/-- The commutator with the differentiated kernel is uniformly bounded. -/
theorem norm_joinedShellAverageDeriv_comm_le (τ : ℝ) (M : Hx →L[ℝ] Hx) (m : ℝ → Vx →L[ℝ] Vx)
    {L : ℝ≥0} (hm : LipschitzWith L m)
    (hM : ∀ u : Hx, M u =ᵐ[shellIntervalMeasure a b] fun x => m x (u x)) :
    ‖(joinedShellAverageDeriv a b S τ).comp M - M.comp (joinedShellAverageDeriv a b S τ)‖ ≤
      (L : ℝ) * ∫ v : ℝ, ‖deriv joinedShellKernel v‖ * |v| := by
  have h := norm_shellRestrictedKernel_comm_le (Ioc a b) measurableSet_Ioc
    (fun v => -τ⁻¹ * deriv joinedShellKernel v) (integrable_deriv_joinedShellKernel.const_mul _)
    (integrable_shellKernel_moment (continuous_const.mul (contDiff_joinedShellKernel.continuous_deriv (by norm_num)))
      hasCompactSupport_joinedShellKernel.deriv.mul_left) τ M m hm hM
  simp only [norm_mul, norm_neg, norm_inv, Real.norm_eq_abs τ,
    mul_assoc |τ|⁻¹, integral_const_mul] at h
  refine h.trans ?_
  have hi : |τ| * |τ|⁻¹ ≤ 1 := by by_cases ht : τ = 0 <;> simp [ht]
  rw [mul_assoc, ← mul_assoc |τ|]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (integral_nonneg fun _ => by positivity) hi) (by positivity)

/-- The first moment gain pays for a differentiated average on the right,
uniformly for nonzero widths. This is the *smoothed* derivative bound. -/
theorem norm_joinedShellAverage_comm_comp_deriv_le (τ : ℝ) (hτ : τ ≠ 0)
    (M : Hx →L[ℝ] Hx) (m : ℝ → Vx →L[ℝ] Vx) {L : ℝ≥0} (hm : LipschitzWith L m)
    (hM : ∀ u : Hx, M u =ᵐ[shellIntervalMeasure a b] fun x => m x (u x)) :
    ‖((joinedShellAverage a b S τ).comp M - M.comp (joinedShellAverage a b S τ)).comp
      (joinedShellAverageDeriv a b S τ)‖ ≤
      (L : ℝ) * (∫ v : ℝ, ‖joinedShellKernel v‖ * |v|) * (∫ v : ℝ, ‖deriv joinedShellKernel v‖) := by
  let P := joinedShellAverage a b S τ
  let D := joinedShellAverageDeriv a b S τ
  let K₁ : ℝ := ∫ v : ℝ, ‖joinedShellKernel v‖ * |v|
  let K₂ : ℝ := ∫ v : ℝ, ‖deriv joinedShellKernel v‖
  calc
    ‖(P.comp M - M.comp P).comp D‖ ≤ ‖P.comp M - M.comp P‖ * ‖D‖ :=
      (P.comp M - M.comp P).opNorm_comp_le D
    _ ≤ ((L : ℝ) * |τ| * K₁) * (|τ|⁻¹ * K₂) :=
      mul_le_mul (norm_joinedShellAverage_comm_le τ M m hm hM) (norm_joinedShellAverageDeriv_le a b S τ)
        (norm_nonneg _) (mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity))
    _ = (L : ℝ) * K₁ * K₂ := by
      rw [show (L : ℝ) * |τ| * K₁ * (|τ|⁻¹ * K₂) = (|τ| * |τ|⁻¹) * (L * K₁ * K₂) by ring,
        mul_inv_cancel₀ (abs_ne_zero.mpr hτ), one_mul]

/-- Section 5.4, (5.36), on the domain of the derivative of the zero extension: the unsmoothed
derivative is allowed on the right. The coefficient is supported in the shell and its translation
derivative is represented by `M'`. -/
theorem norm_joinedShellAverage_comm_on_derivative_le (τ : ℝ) (hτ : τ ≠ 0)
    (M M' : Hx →L[ℝ] Hx) (m : ℝ → Vx →L[ℝ] Vx) {L : ℝ≥0} (hm : LipschitzWith L m)
    (hM : ∀ u : Hx, M u =ᵐ[shellIntervalMeasure a b] fun x => m x (u x))
    (hM' : ‖M'‖ ≤ L)
    (hdM : let E := (shellZeroExtend (V := Vx) (Ioc a b) measurableSet_Ioc).toContinuousLinearMap
      let R := LpToLpRestrictCLM ℝ Vx ℝ (volume : Measure ℝ) 2 (Ioc a b)
      HasDerivAt (fun t : ℝ => (shellLineTranslate t).toContinuousLinearMap.comp
        ((E.comp (M.comp R)).comp (shellLineTranslate (-t)).toContinuousLinearMap))
        (E.comp (M'.comp R)) 0)
    (u u' : Hx)
    (hu : HasDerivAt (fun t : ℝ => shellLineTranslate t (shellZeroExtend (Ioc a b) measurableSet_Ioc u))
      (shellZeroExtend (Ioc a b) measurableSet_Ioc u') 0) :
    ‖joinedShellAverage a b S τ (M u') - M (joinedShellAverage a b S τ u')‖ ≤
      ((L : ℝ) * (1 + ∫ v : ℝ, ‖deriv joinedShellKernel v‖ * |v|)) * ‖u‖ := by
  let E := (shellZeroExtend (V := Vx) (Ioc a b) measurableSet_Ioc).toContinuousLinearMap
  let R := LpToLpRestrictCLM ℝ Vx ℝ (volume : Measure ℝ) 2 (Ioc a b)
  let K := shellLineKernel (V := Vx) joinedShellKernel integrable_joinedShellKernel τ
  let Pi := joinedShellAverage a b S τ
  let D := joinedShellAverageDeriv a b S τ
  have hder (w w' : Hx) (hw : HasDerivAt (fun t : ℝ => shellLineTranslate t (E w)) (E w') 0) :
      D w = Pi w' := by
    have h := hasDerivAt_joinedShellAverage a b S τ hτ w
    change HasDerivAt (fun t : ℝ => R (shellLineTranslate t (K (E w)))) (D w) 0 at h
    have heq : (fun t : ℝ => R (shellLineTranslate t (K (E w)))) =
        (fun t : ℝ => R (K (shellLineTranslate t (E w)))) :=
      funext fun t => congrArg R (shellLineTranslate_kernel_comm _ _ τ t _)
    rw [heq] at h
    exact h.unique ((R.comp K).hasFDerivAt.comp_hasDerivAt 0 hw)
  have huv := hasDerivAt_shellLineTranslate_mul (E.comp (M.comp R)) (E.comp (M'.comp R)) hdM
    (E u) (E u') hu
  change HasDerivAt (fun t : ℝ => shellLineTranslate t (E (M (R (E u)))))
    (E (M' (R (E u))) + E (M (R (E u')))) 0 at huv
  have hRE (w : Hx) : R (E w) = w := shellRestrict_zeroExtend (Ioc a b) measurableSet_Ioc w
  rw [hRE, hRE, ← E.map_add (M' u) (M u')] at huv
  have h1 := hder (M u) (M' u + M u') huv
  have h2 := hder u u' hu
  have hid : Pi (M u') - M (Pi u') = (D.comp M - M.comp D) u - Pi (M' u) := by
    change _ = D (M u) - M (D u) - Pi (M' u)
    rw [h1, h2, map_add]
    abel
  rw [hid]
  refine (norm_sub_le _ _).trans ?_
  have hD := (D.comp M - M.comp D).le_of_opNorm_le
    (norm_joinedShellAverageDeriv_comm_le τ M m hm hM) u
  have hP₁ := (Pi.le_of_opNorm_le (norm_joinedShellAverage_le a b S τ) (M' u))
  rw [one_mul] at hP₁
  have hP₂ := hP₁.trans (M'.le_of_opNorm_le hM' u)
  refine (add_le_add hD hP₂).trans ?_
  exact le_of_eq (by ring)

/-- Section 5.4, (5.36): a uniform bound for the exact `hcomm` expression in
`exists_joinedPerturbedSolution_of_smoothedDivergence`, when the undifferentiated principal
coefficient commutes with the pairing multiplier. -/
theorem norm_joinedSmoothedDivergence_shell_comm_le (τ : ℝ) (hτ : τ ≠ 0) (j₀ : ℝ)
    (P P' M : Hx →L[ℝ] Hx) (m : ℝ → Vx →L[ℝ] Vx) {L : ℝ≥0} (hm : LipschitzWith L m)
    (hM : ∀ u : Hx, M u =ᵐ[shellIntervalMeasure a b] fun x => m x (u x))
    (hPM : P.comp M = M.comp P) :
    let A := joinedSmoothedDivergence j₀ (joinedShellAverage a b S τ) (joinedShellAverageDeriv a b S τ) P P'
    ‖A.comp M - M.comp A‖ ≤
      (L : ℝ) * ‖P‖ * ((∫ v : ℝ, ‖joinedShellKernel v‖ * |v|) * (∫ v : ℝ, ‖deriv joinedShellKernel v‖) +
        ∫ v : ℝ, ‖deriv joinedShellKernel v‖ * |v|) + |j₀| * (2 * ‖P'‖ * ‖M‖) := by
  let Pi := joinedShellAverage a b S τ
  let D := joinedShellAverageDeriv a b S τ
  let B := joinedSmoothedDefect Pi P'
  let A := joinedSmoothedDivergence j₀ Pi D P P'
  let C := Pi.comp M - M.comp Pi
  let F := D.comp M - M.comp D
  let K₁ : ℝ := ∫ v : ℝ, ‖joinedShellKernel v‖ * |v|
  let K₂ : ℝ := ∫ v : ℝ, ‖deriv joinedShellKernel v‖
  let K₃ : ℝ := ∫ v : ℝ, ‖deriv joinedShellKernel v‖ * |v|
  change ‖A.comp M - M.comp A‖ ≤ (L : ℝ) * ‖P‖ * (K₁ * K₂ + K₃) + |j₀| * (2 * ‖P'‖ * ‖M‖)
  have he : A.comp M - M.comp A = D.comp (P.comp C) + F.comp (P.comp Pi) +
      j₀ • (B.comp M - M.comp B) := by
    ext1 u
    have h (w : Hx) : P (M w) = M (P w) := congrArg (fun T : Hx →L[ℝ] Hx => T w) hPM
    change D (P (Pi (M u))) + j₀ • B (M u) - M (D (P (Pi u)) + j₀ • B u) =
      D (P (Pi (M u) - M (Pi u))) + (D (M (P (Pi u))) - M (D (P (Pi u)))) +
        j₀ • (B (M u) - M (B u))
    rw [M.map_add, M.map_smul, P.map_sub, D.map_sub, h, smul_sub]
    abel
  have hK₁ : 0 ≤ K₁ := integral_nonneg fun _ => by positivity
  have hCn : ‖C‖ ≤ (L : ℝ) * |τ| * K₁ := norm_joinedShellAverage_comm_le τ M m hm hM
  have hDn : ‖D‖ ≤ |τ|⁻¹ * K₂ := norm_joinedShellAverageDeriv_le _ _ _ _
  have hFn : ‖F‖ ≤ (L : ℝ) * K₃ := norm_joinedShellAverageDeriv_comm_le τ M m hm hM
  have hPi : ‖Pi‖ ≤ 1 := norm_joinedShellAverage_le _ _ _ _
  have h₁ : ‖D.comp (P.comp C)‖ ≤ (L : ℝ) * ‖P‖ * (K₁ * K₂) := calc
    _ ≤ ‖D‖ * (‖P‖ * ‖C‖) := (D.opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_left (P.opNorm_comp_le C) (norm_nonneg _))
    _ ≤ (|τ|⁻¹ * K₂) * (‖P‖ * ((L : ℝ) * |τ| * K₁)) := by gcongr
    _ = _ := by
      rw [show |τ|⁻¹ * K₂ * (‖P‖ * ((L : ℝ) * |τ| * K₁)) =
        (|τ| * |τ|⁻¹) * (L * ‖P‖ * (K₁ * K₂)) by ring,
        mul_inv_cancel₀ (abs_ne_zero.mpr hτ), one_mul]
  have h₂ : ‖F.comp (P.comp Pi)‖ ≤ (L : ℝ) * ‖P‖ * K₃ := calc
    _ ≤ ‖F‖ * (‖P‖ * ‖Pi‖) := (F.opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_left (P.opNorm_comp_le Pi) (norm_nonneg _))
    _ ≤ (L * K₃) * (‖P‖ * 1) := by gcongr
    _ = _ := by ring
  have h₃ : ‖B.comp M - M.comp B‖ ≤ 2 * ‖P'‖ * ‖M‖ := calc
    _ ≤ ‖B.comp M‖ + ‖M.comp B‖ := norm_sub_le _ _
    _ ≤ ‖B‖ * ‖M‖ + ‖M‖ * ‖B‖ := add_le_add (B.opNorm_comp_le _) (M.opNorm_comp_le _)
    _ ≤ ‖P'‖ * ‖M‖ + ‖M‖ * ‖P'‖ := by
      have hB : ‖B‖ ≤ ‖P'‖ := norm_joinedSmoothedDefect_le hPi
      gcongr
    _ = _ := by ring
  rw [he]
  have h₄ : ‖j₀ • (B.comp M - M.comp B)‖ ≤ |j₀| * (2 * ‖P'‖ * ‖M‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left h₃ (abs_nonneg _)
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₄).trans ?_)
  exact le_of_eq (by ring)

end Commutator

end NLW
