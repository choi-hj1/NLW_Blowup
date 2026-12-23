module

public import NLW.Angular.HigherHeatSolution

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Normed.Operator.Prod

/-! # Regularity of the patched higher inward heat source

The closed-slab formula uses smooth representatives of the joint coefficients
in the rapid profile algebra. A compact spatial cutoff and a Borel series in
time then give a smooth source on the whole ambient spacetime.
-/

public section

open Filter Set
open scoped ContDiff BigOperators Topology

namespace NLW

open SlowProfile

variable {a : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem contDiffOn_time_derivWithin {g : ℝ × E → ℂ}
    (hg : ContDiffOn ℝ ∞ g (Ici a ×ˢ (univ : Set E))) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E ↦ derivWithin (fun t ↦ g (t, z.2)) (Ici a) z.1)
      (Ici a ×ˢ (univ : Set E)) := by
  have hs : UniqueDiffOn ℝ (Ici a ×ˢ (univ : Set E)) :=
    UniqueDiffOn.prod (uniqueDiffOn_Ici a) uniqueDiffOn_univ
  refine ((hg.fderivWithin hs (m := ∞) (by simp)).clm_apply
    (contDiffOn_const (c := ((1, 0) : ℝ × E)))).congr ?_
  intro z hz
  have hline : HasDerivAt (fun t : ℝ ↦ (t, z.2)) (1, 0) z.1 :=
    (hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2)
  have hd := ((hg.differentiableOn (by simp)) z hz).hasFDerivWithinAt
  have hmaps : MapsTo (fun t : ℝ ↦ (t, z.2)) (Ici a) (Ici a ×ˢ (univ : Set E)) :=
    fun _ ht ↦ ⟨ht, mem_univ _⟩
  exact (hd.comp_hasDerivWithinAt z.1 hline.hasDerivWithinAt
    hmaps).derivWithin (uniqueDiffOn_Ici a z.1 hz.1)

private theorem contDiffOn_cauchyPowCoeff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : Set X} {R : ℕ → X → ℂ} (hR : ∀ j, ContDiffOn ℝ ∞ (R j) s) (l n : ℕ) :
    ContDiffOn ℝ ∞ (fun z ↦ cauchyPowCoeff (fun j ↦ R j z) l n) s := by
  induction l generalizing n with
  | zero =>
    simp only [cauchyPowCoeff_zero]
    exact contDiffOn_const
  | succ l ih =>
    simp only [cauchyPowCoeff_succ]
    exact ContDiffOn.sum fun j _ ↦ (hR j).mul (ih (n - j))

private theorem contDiffOn_logCoeff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : Set X} {κ : X → ℂ} {R : ℕ → X → ℂ} (hκ : ContDiffOn ℝ ∞ κ s)
    (hR : ∀ j, ContDiffOn ℝ ∞ (R j) s) (i : ℕ) :
    ContDiffOn ℝ ∞ (fun z ↦ logCoeff (κ z) (fun j ↦ R j z) i) s := by
  simp only [logCoeff]
  exact ContDiffOn.sum fun l _ ↦
    contDiffOn_const.mul (contDiffOn_cauchyPowCoeff (fun j ↦ hκ.mul (hR j)) l i)

private theorem contDiffOn_truncated_logCoeff {R : ℕ → ℝ × E → ℂ}
    (hR : ∀ j, ContDiffOn ℝ ∞ (R j) (Ici a ×ˢ (univ : Set E))) (i : ℕ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E ↦ logCoeff (z.1 : ℂ)
      (truncateProfile i (fun j ↦ R j z)) i) (Ici a ×ˢ (univ : Set E)) := by
  apply contDiffOn_logCoeff (Complex.ofRealCLM.contDiff.comp contDiff_fst).contDiffOn
  intro j
  by_cases hj : j < i
  · simpa only [truncateProfile, ite_eq_left hj] using hR j
  · simp only [truncateProfile, ite_eq_right hj]
    exact contDiffOn_const

/-- The scalar source is jointly smooth on the closed time slab. Both logarithmic
coefficients and the time derivatives are those of the radial subtraction formula. -/
theorem contDiffOn_inwardSlowHeatSource (c : ℕ → ℝ) (ℓ : ℝ) {H : ℕ → ℝ × E → ℂ}
    (hH : ∀ j, ContDiffOn ℝ ∞ (H j) (Ici a ×ˢ (univ : Set E))) (i : ℕ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E ↦ inwardSlowHeatSource a c ℓ H i z.1 z.2)
      (Ici a ×ˢ (univ : Set E)) := by
  have hrad (j : ℕ) : ContDiffOn ℝ ∞ (fun z : ℝ × E ↦
      (radialProfileVelocity c ℓ z.1 j : ℂ)) (Ici a ×ˢ (univ : Set E)) :=
    (Complex.ofRealCLM.contDiff.comp
      ((contDiff_radialProfileVelocity c ℓ j).comp contDiff_fst)).contDiffOn
  have hvel (j : ℕ) : ContDiffOn ℝ ∞ (fun z : ℝ × E ↦
      inwardScalarSlowVelocity a c ℓ H j z.1 z.2) (Ici a ×ˢ (univ : Set E)) := by
    unfold inwardScalarSlowVelocity
    by_cases hj : 2 ≤ j
    · simp only [ite_eq_left hj]
      exact (hrad j).add (contDiffOn_const.mul (contDiffOn_time_derivWithin (hH (j - 2))))
    · simp only [ite_eq_right hj, add_zero]
      exact hrad j
  unfold inwardSlowHeatSource
  exact (contDiffOn_time_derivWithin
    ((contDiffOn_truncated_logCoeff hvel i).sub
      (contDiffOn_truncated_logCoeff hrad i))).div_const 2

/-- A representative of the joint-mode oscillatory source on the full chart
space. Its restriction to the time slab is independent of the representative
used by the rapid profile algebra. -/
@[expose] noncomputable def inwardOscillatoryHeatSourceAmbient (P d Λ : ℕ)
    (c : ℕ → ℝ) (ℓ : ℝ) (F : ℕ → SlowProfile a)
    (K : ℕ → ProfilePoint → ℂ) (hK : ∀ j, ContDiffOn ℝ ∞ (K j) (profileDomain a))
    (i : ℕ) (z : ProfilePoint) : ℂ :=
  let D := inwardProfileOperators a P d Λ
  let Gb := radialPotentialCoeff a c ℓ
  let H₀ := fun j ↦ zeroMode (K j) (hK j)
  (kappaDerivation a
    (logCoeff (kappa a) (truncateProfile i (profileVelocity D F H₀ Gb)) i -
     logCoeff (kappa a) (truncateProfile i (profileVelocity D 0 H₀ Gb)) i)).representative z 0 / 2

/-- The chart representative recovers the actual oscillatory source at every
point of the closed time slab. -/
theorem inwardOscillatoryHeatSourceAmbient_apply (P d Λ : ℕ)
    (c : ℕ → ℝ) (ℓ : ℝ) (F : ℕ → SlowProfile a)
    (K : ℕ → ProfilePoint → ℂ) (hK : ∀ j, ContDiffOn ℝ ∞ (K j) (profileDomain a))
    (i : ℕ) (z : profileDomain a) :
    inwardOscillatoryHeatSourceAmbient P d Λ c ℓ F K hK i z =
      inwardOscillatoryHeatSource P d Λ c ℓ F K hK i z := by
  simp only [inwardOscillatoryHeatSourceAmbient, inwardOscillatoryHeatSource, inwardJointHeatSource,
    representative_apply]

/-- The chart source inherits smoothness of its joint coefficient from the
rapid profile algebra, including the differentiated logarithmic difference. -/
theorem contDiffOn_inwardOscillatoryHeatSourceAmbient (P d Λ : ℕ)
    (c : ℕ → ℝ) (ℓ : ℝ) (F : ℕ → SlowProfile a)
    (K : ℕ → ProfilePoint → ℂ) (hK : ∀ j, ContDiffOn ℝ ∞ (K j) (profileDomain a))
    (i : ℕ) :
    ContDiffOn ℝ ∞ (inwardOscillatoryHeatSourceAmbient P d Λ c ℓ F K hK i) (profileDomain a) := by
  unfold inwardOscillatoryHeatSourceAmbient
  exact (locallyRapid_representative _).contDiffOn 0 |>.div_const 2

/-- The ambient realization of the patched source, using the same scalar
subtraction, chart projections and finite sum as the source on the slab. -/
@[expose] noncomputable def globalInwardHeatSourceAmbient {ι : Type*} [Fintype ι]
    (P d Λ : ℕ) (c : ℕ → ℝ) (ℓ : ℝ) (H : ℕ → ℝ × E → ℂ)
    (F : ι → ℕ → SlowProfile a) (K : ι → ℕ → ProfilePoint → ℂ)
    (hK : ∀ k j, ContDiffOn ℝ ∞ (K k j) (profileDomain a))
    (project : ι → E → ℝ × ℝ) (taper : ι → E → ℝ) (i : ℕ) (z : ℝ × E) : ℂ :=
  inwardSlowHeatSource a c ℓ H i z.1 z.2 +
    ∑ k, (taper k z.2 : ℂ) *
      inwardOscillatoryHeatSourceAmbient P d Λ c ℓ (F k) (K k) (hK k) i (z.1, project k z.2)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The ambient realization restricts to the original finite patch formula. -/
theorem globalInwardHeatSourceAmbient_apply {ι : Type*} [Fintype ι]
    (P d Λ : ℕ) (c : ℕ → ℝ) (ℓ : ℝ) (H : ℕ → ℝ × E → ℂ)
    (F : ι → ℕ → SlowProfile a) (K : ι → ℕ → ProfilePoint → ℂ)
    (hK : ∀ k j, ContDiffOn ℝ ∞ (K k j) (profileDomain a))
    (project : ι → E → ℝ × ℝ) (taper : ι → E → ℝ) (i : ℕ) (t : Ici a) (y : E) :
    globalInwardHeatSourceAmbient P d Λ c ℓ H F K hK project taper i (t, y) =
      globalInwardHeatSource P d Λ c ℓ H F K hK project taper i t y := by
  unfold globalInwardHeatSourceAmbient globalInwardHeatSource
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ congrArg (_ * ·)
    (inwardOscillatoryHeatSourceAmbient_apply P d Λ c ℓ (F k) (K k) (hK k) i
      ⟨(t, project k y), t.property, mem_univ _⟩)

/-- The finite patched source is jointly smooth in ambient coordinates on the
closed time slab for smooth scalar inputs, projections and tapers. -/
theorem contDiffOn_globalInwardHeatSourceAmbient {ι : Type*} [Fintype ι]
    (P d Λ : ℕ) (c : ℕ → ℝ) (ℓ : ℝ) {H : ℕ → ℝ × E → ℂ}
    (hH : ∀ j, ContDiffOn ℝ ∞ (H j) (Ici a ×ˢ (univ : Set E)))
    (F : ι → ℕ → SlowProfile a) (K : ι → ℕ → ProfilePoint → ℂ)
    (hK : ∀ k j, ContDiffOn ℝ ∞ (K k j) (profileDomain a))
    {project : ι → E → ℝ × ℝ} {taper : ι → E → ℝ}
    (hproject : ∀ k, ContDiff ℝ ∞ (project k)) (htaper : ∀ k, ContDiff ℝ ∞ (taper k))
    (i : ℕ) :
    ContDiffOn ℝ ∞ (globalInwardHeatSourceAmbient P d Λ c ℓ H F K hK project taper i)
      (Ici a ×ˢ (univ : Set E)) := by
  unfold globalInwardHeatSourceAmbient
  refine (contDiffOn_inwardSlowHeatSource c ℓ hH i).add (ContDiffOn.sum fun k _ ↦ ?_)
  refine (Complex.ofRealCLM.contDiff.comp ((htaper k).comp contDiff_snd)).contDiffOn.mul ?_
  exact (contDiffOn_inwardOscillatoryHeatSourceAmbient P d Λ c ℓ (F k) (K k) (hK k) i)
    |>.comp (contDiff_fst.prodMk ((hproject k).comp contDiff_snd)).contDiffOn
      (fun _ hz ↦ ⟨hz.1, mem_univ _⟩)

/-- The projection-packet source used by the higher heat solution has a jointly
smooth ambient realization through and including the initial time. -/
theorem exists_contDiffOn_inwardPacketHeatSource {ι : Type*} [Fintype ι]
    {J r R B C : ℝ} (P d Λ : ℕ) (c : ℕ → ℝ) (ℓ : ℝ)
    (H : ℕ → ℝ × Space → ℂ)
    (hH : ∀ j, ContDiffOn ℝ ∞ (H j) (Ici a ×ˢ (univ : Set Space)))
    (F : ι → ℕ → SlowProfile a) (p : ι → UnitSphere)
    (hr : 0 < r) (hrR : r < R) (hB : 0 < B) (hBC : B < C) (hCJ : C < J)
    (i : ℕ) :
    ∃ G : ℝ × Space → ℂ, ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space)) ∧
      ∀ (t : Ici a) (y : UnitSphere),
        G (t, y) = inwardPacketHeatSource P d Λ c ℓ H hH F p hr hrR hB hBC hCJ i t y := by
  let K := fun k j ↦ inwardChartSlowPotential (p k) J hB hBC (H j)
  let hK := fun k j ↦ contDiffOn_inwardChartSlowPotential (p k) hB hBC hCJ (hH j)
  let project := fun k (x : Space) ↦ frameProjection (p k) (J • x)
  let taper := fun k (x : Space) ↦ radialCutoff hr hrR (x - (p k : Space))
  refine ⟨globalInwardHeatSourceAmbient P d Λ c ℓ H F K hK project taper i,
    contDiffOn_globalInwardHeatSourceAmbient P d Λ c ℓ hH F K hK
      (fun k ↦ (contDiff_frameProjection (p k)).comp (contDiff_id.const_smul J))
      (fun _ ↦ (contDiff_radialCutoff hr hrR).comp (contDiff_id.sub contDiff_const)) i, ?_⟩
  intro t y
  rw [globalInwardHeatSourceAmbient_apply, inwardPacketHeatSource, globalInwardHeatSource,
    globalInwardHeatSource, inward_slow_heat_source_comp_chart a c ℓ H (fun y : UnitSphere ↦
      (y : Space))]
  rfl


/-! ## Extension across the initial time -/

private abbrev rightSlab (E : Type*) : Set (ℝ × E) :=
  Ici (0 : ℝ) ×ˢ (univ : Set E)

private theorem uniqueDiffOn_rightSlab : UniqueDiffOn ℝ (rightSlab E) :=
  UniqueDiffOn.prod (uniqueDiffOn_Ici 0) uniqueDiffOn_univ

private noncomputable def slabPartial (v : ℝ × E) (f : ℝ × E → ℂ) (x : ℝ × E) : ℂ :=
  fderivWithin ℝ f (rightSlab E) x v

private theorem contDiffOn_slabPartial (v : ℝ × E) {f : ℝ × E → ℂ}
    (hf : ContDiffOn ℝ ∞ f (rightSlab E)) :
    ContDiffOn ℝ ∞ (slabPartial v f) (rightSlab E) :=
  (hf.fderivWithin uniqueDiffOn_rightSlab (m := ∞) (by simp)).clm_apply contDiffOn_const

omit [NormedSpace ℝ E] in
private theorem snoc_normal {n : ℕ} :
    Fin.snoc (fun _ : Fin n ↦ ((1, 0) : ℝ × E)) (1, 0) = fun _ ↦ (1, 0) := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [Fin.snoc_last]
  · rw [Fin.snoc_castSucc]

private theorem iteratedFDerivWithin_slabPartial (v : ℝ × E) {f : ℝ × E → ℂ}
    (hf : ContDiffOn ℝ ∞ f (rightSlab E)) (n : ℕ) {z : ℝ × E} (hz : z ∈ rightSlab E)
    (w : Fin n → ℝ × E) :
    iteratedFDerivWithin ℝ n (slabPartial v f) (rightSlab E) z w =
      iteratedFDerivWithin ℝ (n + 1) f (rightSlab E) z (Fin.snoc w v) := by
  rw [iteratedFDerivWithin_succ_apply_right uniqueDiffOn_rightSlab hz, Fin.init_snoc,
    Fin.snoc_last]
  exact iteratedFDerivWithin_clm_apply_const_apply uniqueDiffOn_rightSlab
    (hf.fderivWithin uniqueDiffOn_rightSlab (m := ∞) (by simp)) (by simp) hz

private theorem slabPartial_comm (v w : ℝ × E) {f : ℝ × E → ℂ}
    (hf : ContDiffOn ℝ ∞ f (rightSlab E)) :
    EqOn (slabPartial v (slabPartial w f)) (slabPartial w (slabPartial v f)) (rightSlab E) := by
  intro z hz
  have hi : z ∈ closure (interior (rightSlab E)) := by
    simpa only [rightSlab, interior_prod_eq, interior_Ici, interior_univ, closure_prod_eq,
      closure_Ioi, closure_univ] using hz
  have hsym := (hf z hz).isSymmSndFDerivWithinAt (by simp) uniqueDiffOn_rightSlab hi hz
  have hd := (hf.fderivWithin uniqueDiffOn_rightSlab (m := ∞) (by simp)).differentiableOn
    (by simp) z hz
  change fderivWithin ℝ (fun z ↦ fderivWithin ℝ f (rightSlab E) z w) (rightSlab E) z v =
    fderivWithin ℝ (fun z ↦ fderivWithin ℝ f (rightSlab E) z v) (rightSlab E) z w
  simp only [fderivWithin_clm_apply (uniqueDiffOn_rightSlab z hz) hd
    (differentiableWithinAt_const _), fderivWithin_const_apply, ContinuousLinearMap.comp_zero,
    zero_add, ContinuousLinearMap.flip_apply]
  exact hsym v w

private theorem slabPartial_spatial_eq_zero {f : ℝ × E → ℂ}
    (hf : ContDiffOn ℝ ∞ f (rightSlab E)) (h : ∀ y, f (0, y) = 0) (y v : E) :
    slabPartial (0, v) f (0, y) = 0 := by
  let g := fun x : E ↦ ((0 : ℝ), x)
  have hg : HasFDerivAt g (ContinuousLinearMap.inr ℝ ℝ E) y :=
    (ContinuousLinearMap.inr ℝ ℝ E).hasFDerivAt
  have hz : ((0 : ℝ), y) ∈ rightSlab E := ⟨le_rfl, mem_univ _⟩
  have hmap : MapsTo g univ (rightSlab E) := fun _ _ ↦ ⟨le_rfl, mem_univ _⟩
  have hd := ((hf.differentiableOn (by simp)) _ hz).hasFDerivWithinAt
  have hcomp := (hd.comp y hg.hasFDerivWithinAt hmap).hasFDerivAt (by simp)
  have hzero : f ∘ g = fun _ ↦ 0 := funext h
  rw [hzero] at hcomp
  exact congrFun (congrArg DFunLike.coe (hcomp.unique (hasFDerivAt_const (0 : ℂ) y))) v

/-- A vanishing normal jet on the whole initial face also has vanishing mixed
jets. Tangential differentiation of the trace vanishes, and the partial
derivatives commute on the closed slab. -/
private theorem all_slabJets_zero_of_normalJets_zero {f : ℝ × E → ℂ}
    (hf : ContDiffOn ℝ ∞ f (rightSlab E))
    (h : ∀ n y, iteratedFDerivWithin ℝ n f (rightSlab E) (0, y)
      (fun _ ↦ (1, 0)) = 0) (n : ℕ) (y : E) :
    iteratedFDerivWithin ℝ n f (rightSlab E) (0, y) = 0 := by
  have hpartial {f : ℝ × E → ℂ} (hf : ContDiffOn ℝ ∞ f (rightSlab E)) (v : ℝ × E)
      (m : ℕ) (x : E) :
      iteratedFDerivWithin ℝ (m + 1) f (rightSlab E) (0, x) (Fin.snoc (fun _ ↦ (1, 0)) v) =
        iteratedFDerivWithin ℝ m (slabPartial v f) (rightSlab E) (0, x) (fun _ ↦ (1, 0)) :=
    (iteratedFDerivWithin_slabPartial v hf m ⟨le_rfl, mem_univ _⟩ _).symm
  have htime {f : ℝ × E → ℂ} (hf : ContDiffOn ℝ ∞ f (rightSlab E))
      (h : ∀ n y, iteratedFDerivWithin ℝ n f (rightSlab E) (0, y) (fun _ ↦ (1, 0)) = 0)
      (m : ℕ) (x : E) :
      iteratedFDerivWithin ℝ m (slabPartial (1, 0) f) (rightSlab E) (0, x)
        (fun _ ↦ (1, 0)) = 0 := by
    rw [← hpartial hf]
    rw [snoc_normal, h]
  have hspatial {f : ℝ × E → ℂ} (hf : ContDiffOn ℝ ∞ f (rightSlab E))
      (h : ∀ n y, iteratedFDerivWithin ℝ n f (rightSlab E) (0, y) (fun _ ↦ (1, 0)) = 0)
      (v : E) (m : ℕ) (x : E) :
      iteratedFDerivWithin ℝ m (slabPartial (0, v) f) (rightSlab E) (0, x)
        (fun _ ↦ (1, 0)) = 0 := by
    induction m generalizing f with
    | zero =>
      simp only [iteratedFDerivWithin_zero_apply]
      exact slabPartial_spatial_eq_zero hf
        (fun y ↦ by simpa only [iteratedFDerivWithin_zero_apply] using h 0 y) x v
    | succ m ih =>
      rw [← snoc_normal, hpartial (contDiffOn_slabPartial (0, v) hf)]
      rw [iteratedFDerivWithin_congr (slabPartial_comm (1, 0) (0, v) hf) ⟨le_rfl, mem_univ _⟩]
      exact ih (contDiffOn_slabPartial (1, 0) hf) (htime (f := f) hf h)
  induction n generalizing f with
  | zero =>
    ext w
    simpa only [iteratedFDerivWithin_zero_apply, _root_.zero_apply] using h 0 y
  | succ n ih =>
    have hz : ((0 : ℝ), y) ∈ rightSlab E := ⟨le_rfl, mem_univ _⟩
    have ht := ih (contDiffOn_slabPartial (1, 0) hf) (htime hf h)
    ext w
    have hw : (w (Fin.last n)) = ((w (Fin.last n)).1 : ℝ) • ((1, 0) : ℝ × E) +
        (0, (w (Fin.last n)).2) := by ext <;> simp
    rw [iteratedFDerivWithin_succ_apply_right uniqueDiffOn_rightSlab hz,
      show (w (Fin.last n)) = _ from hw, map_add, map_smul]
    have hv := ih (contDiffOn_slabPartial (0, (w (Fin.last n)).2) hf)
      (hspatial hf h (w (Fin.last n)).2)
    rw [← iteratedFDerivWithin_clm_apply_const_apply uniqueDiffOn_rightSlab
      (hf.fderivWithin uniqueDiffOn_rightSlab (m := ∞) (by simp)) (by simp) hz (u := (1, 0)),
      ← iteratedFDerivWithin_clm_apply_const_apply uniqueDiffOn_rightSlab
      (hf.fderivWithin uniqueDiffOn_rightSlab (m := ∞) (by simp)) (by simp) hz
      (u := (0, (w (Fin.last n)).2))]
    change (w (Fin.last n)).1 • iteratedFDerivWithin ℝ n (slabPartial (1, 0) f)
      (rightSlab E) (0, y) (Fin.init w) +
      iteratedFDerivWithin ℝ n (slabPartial (0, (w (Fin.last n)).2) f)
      (rightSlab E) (0, y) (Fin.init w) = 0
    rw [ht, hv]
    simp only [_root_.zero_apply, smul_zero, add_zero]

/-- Glue the within Taylor series to the zero Taylor series on the other
closed half-space. Their common values let the within derivatives glue at
the initial face. -/
private theorem contDiff_piecewise_zero_of_slabJets_zero {f : ℝ × E → ℂ}
    (hf : ContDiffOn ℝ ∞ f (rightSlab E))
    (h : ∀ n y, iteratedFDerivWithin ℝ n f (rightSlab E) (0, y) = 0) :
    ContDiff ℝ ∞ ((rightSlab E).piecewise f 0) := by
  classical
  let S := rightSlab E
  let T := Iic (0 : ℝ) ×ˢ (univ : Set E)
  have hS : IsClosed S := isClosed_Ici.prod isClosed_univ
  have hu : S ∪ T = univ := by rw [← union_prod, Ici_union_Iic, univ_prod_univ]
  let p : ℝ × E → FormalMultilinearSeries ℝ (ℝ × E) ℂ :=
    fun z n ↦ S.piecewise (iteratedFDerivWithin ℝ n f S) 0 z
  have hpS (n : ℕ) : EqOn (p · n) (iteratedFDerivWithin ℝ n f S) S :=
    fun z hz ↦ piecewise_eq_of_mem S _ _ hz
  have hpT (n : ℕ) : EqOn (p · n) 0 T := by
    intro z hz
    by_cases hzs : z ∈ S
    · have hz0 := le_antisymm hz.1 hzs.1
      rw [hpS n hzs]
      exact (show (0, z.2) = z from Prod.ext hz0.symm rfl) ▸ h n z.2
    · exact piecewise_eq_of_notMem S _ _ hzs
  have ht := hf.ftaylorSeriesWithin uniqueDiffOn_rightSlab
  have hcur (n : ℕ) : (0 : (ℝ × E) [×(n + 1)]→L[ℝ] ℂ).curryLeft = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousMultilinearMap.ext
    intro w
    simp only [ContinuousMultilinearMap.curryLeft_apply, _root_.zero_apply]
  refine contDiffOn_univ.mp (HasFTaylorSeriesUpToOn.contDiffOn
    (f' := p) (n := ⊤) ?_)
  refine ⟨?_, ?_, ?_⟩
  · intro z _
    by_cases hz : z ∈ S
    · rw [piecewise_eq_of_mem S f 0 hz, (show p z 0 = _ from hpS 0 hz)]
      exact ht.zero_eq z hz
    · rw [piecewise_eq_of_notMem S f 0 hz]
      change (S.piecewise (iteratedFDerivWithin ℝ 0 f S) 0 z).curry0 = 0
      rw [piecewise_eq_of_notMem S _ _ hz]
      rfl
  · intro n hn z _
    by_cases hs : z ∈ S
    · have hdS := (ht.fderivWithin n hn z hs).congr (hpS n) (hpS n hs)
      change HasFDerivWithinAt (p · n) (iteratedFDerivWithin ℝ (n + 1) f S z).curryLeft S z at hdS
      rw [← (show p z (n + 1) = _ from hpS (n + 1) hs)] at hdS
      by_cases hTz : z ∈ T
      · have hdT : HasFDerivWithinAt (p · n) 0 T z :=
          (hasFDerivWithinAt_const (𝕜 := ℝ) (0 : (ℝ × E) [×n]→L[ℝ] ℂ) z T).congr
            (hpT n) (hpT n hTz)
        rw [show p z (n + 1) = 0 from hpT (n + 1) hTz] at hdS ⊢
        rw [hcur n] at hdS ⊢
        rw [← hu]
        exact hdS.union hdT
      · have hmem : S ∈ 𝓝 z := by
          apply mem_of_superset ((isOpen_lt continuous_const continuous_fst).mem_nhds
            (show 0 < z.1 from lt_of_not_ge fun hle ↦ hTz ⟨hle, mem_univ _⟩))
          exact fun _ hx ↦ ⟨le_of_lt hx, mem_univ _⟩
        exact (hdS.hasFDerivAt hmem).hasFDerivWithinAt
    · have hzT : z ∈ T := ⟨le_of_lt (lt_of_not_ge fun hle ↦ hs ⟨hle, mem_univ _⟩), mem_univ _⟩
      have hmem : T ∈ 𝓝 z := by
        apply mem_of_superset (hS.isOpen_compl.mem_nhds hs)
        exact fun x hx ↦ ⟨le_of_lt (lt_of_not_ge fun hle ↦ hx ⟨hle, mem_univ _⟩), mem_univ _⟩
      rw [show p z (n + 1) = 0 from hpT (n + 1) hzT, hcur n]
      have hdT : HasFDerivWithinAt (p · n) 0 T z :=
        (hasFDerivWithinAt_const (𝕜 := ℝ) (0 : (ℝ × E) [×n]→L[ℝ] ℂ) z T).congr
          (hpT n) (hpT n hzT)
      exact (hdT.hasFDerivAt hmem).hasFDerivWithinAt
  · intro n hn
    refine (continuous_piecewise (s := S) (f := iteratedFDerivWithin ℝ n f S) (g := 0)
      ?_ ?_ continuousOn_const).continuousOn
    · intro z hz
      have hz0 : z.1 = 0 := by
        simpa only [S, rightSlab, frontier_prod_univ_eq, frontier_Ici, mem_prod,
          mem_singleton_iff, mem_univ, and_true] using hz
      exact (show (0, z.2) = z from Prod.ext hz0.symm rfl) ▸ h n z.2
    · rw [hS.closure_eq]
      exact ht.cont n hn

private noncomputable def timeBorelBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

private noncomputable def timeBorelMonomial (n : ℕ) (t : ℝ) : ℝ :=
  timeBorelBump t * t ^ n / n.factorial

private theorem contDiff_timeBorelMonomial (n : ℕ) :
    ContDiff ℝ ∞ (timeBorelMonomial n) :=
  (timeBorelBump.contDiff.mul (contDiff_id.pow n)).div_const _

private theorem hasCompactSupport_timeBorelMonomial (n : ℕ) :
    HasCompactSupport (timeBorelMonomial n) :=
  by
    have he : timeBorelMonomial n =
        ((timeBorelBump : ℝ → ℝ) * (fun t : ℝ ↦ t ^ n)) * fun _ ↦ ((n.factorial : ℝ)⁻¹) := by
      funext t
      exact div_eq_mul_inv _ _
    rw [he]
    exact (timeBorelBump.hasCompactSupport.mul_right).mul_right

private noncomputable def timeBorelTerm (u : E → ℂ) (n : ℕ) (δ : ℝ) (z : ℝ × E) : ℂ :=
  δ ^ n • (timeBorelMonomial n (δ⁻¹ * z.1) • u z.2)

private theorem contDiff_timeBorelTerm {u : E → ℂ} (hu : ContDiff ℝ ∞ u) (n : ℕ) (δ : ℝ) :
    ContDiff ℝ ∞ (timeBorelTerm u n δ) := by
  exact (((contDiff_timeBorelMonomial n).comp (contDiff_const.mul contDiff_fst)).smul
    (hu.comp contDiff_snd)).const_smul _

private theorem norm_iteratedFDeriv_comp_linear_le {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {g : Y → Z} (hg : ContDiff ℝ ∞ g)
    (L : X →L[ℝ] Y) (i : ℕ) (x : X) :
    ‖iteratedFDeriv ℝ i (g ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ i g (L x)‖ * ‖L‖ ^ i := by
  rw [L.iteratedFDeriv_comp_right hg x (by simp)]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (iteratedFDeriv ℝ i g (L x)).norm_compContinuousLinearMap_le (fun _ ↦ L)

private theorem exists_timeBorelTerm_bound {u : E → ℂ} (hu : ContDiff ℝ ∞ u)
    (hcu : HasCompactSupport u) (n k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ i ≤ k, ∀ z,
      ‖iteratedFDeriv ℝ i (timeBorelTerm u n δ) z‖ ≤ δ ^ n * (δ⁻¹ ^ i * C) := by
  obtain ⟨A, hA0, hA⟩ := (hasCompactSupport_timeBorelMonomial n).exists_bound_iteratedFDeriv
    (contDiff_timeBorelMonomial n) k
  obtain ⟨B, hB0, hB⟩ := hcu.exists_bound_iteratedFDeriv hu k
  let C (i : ℕ) : ℝ := ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * A * B
  let M := ∑ i ∈ Finset.range (k + 1), C i
  have hC (i : ℕ) : 0 ≤ C i := Finset.sum_nonneg fun _ _ ↦ by positivity
  refine ⟨M, Finset.sum_nonneg fun i _ ↦ hC i, ?_⟩
  intro δ hδ i hi z
  let L := δ⁻¹ • ContinuousLinearMap.fst ℝ ℝ E
  let S := ContinuousLinearMap.snd ℝ ℝ E
  have hδ0 : 0 < δ := hδ.1
  have hδ1 : δ ≤ 1 := hδ.2
  have hδinv : 1 ≤ δ⁻¹ := one_le_inv₀ hδ0 |>.mpr hδ1
  have hL : ‖L‖ ≤ δ⁻¹ := by
    rw [show ‖L‖ = ‖δ⁻¹‖ * ‖ContinuousLinearMap.fst ℝ ℝ E‖ from norm_smul _ _,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ0)]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hδ0.le) (ContinuousLinearMap.norm_fst_le ℝ ℝ E)
  have hS : ‖S‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ℝ ℝ E
  have hleft (j : ℕ) (hj : j ≤ i) :
      ‖iteratedFDeriv ℝ j (timeBorelMonomial n ∘ L) z‖ ≤ A * δ⁻¹ ^ i := by
    refine (norm_iteratedFDeriv_comp_linear_le (contDiff_timeBorelMonomial n) L j z).trans ?_
    exact mul_le_mul (hA j (hj.trans hi) _)
      ((pow_le_pow_left₀ (norm_nonneg _) hL j).trans (pow_le_pow_right₀ hδinv hj))
      (by positivity) hA0
  have hright (j : ℕ) (hj : j ≤ i) :
      ‖iteratedFDeriv ℝ j (u ∘ S) z‖ ≤ B := by
    refine (norm_iteratedFDeriv_comp_linear_le hu S j z).trans ?_
    exact (mul_le_mul (hB j (hj.trans hi) _) (pow_le_one₀ (norm_nonneg _) hS)
      (by positivity) hB0).trans_eq (mul_one B)
  let w := fun z ↦ (timeBorelMonomial n ∘ L) z • (u ∘ S) z
  have hw : ContDiff ℝ ∞ w :=
    ((contDiff_timeBorelMonomial n).comp L.contDiff).smul (hu.comp S.contDiff)
  have he : timeBorelTerm u n δ = fun z ↦ δ ^ n • w z := rfl
  rw [he]
  have hscale : iteratedFDeriv ℝ i (fun z ↦ δ ^ n • w z) z =
      δ ^ n • iteratedFDeriv ℝ i w z := by
    exact iteratedFDeriv_const_smul_apply' (hw.contDiffAt.of_le (by simp))
  rw [hscale, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hδ0.le _)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hδ0.le _)
  refine (norm_iteratedFDeriv_smul_le ((contDiff_timeBorelMonomial n).comp L.contDiff)
    (hu.comp S.contDiff) z (by simp)).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (i + 1), δ⁻¹ ^ i * ((i.choose j : ℝ) * A * B) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [show δ⁻¹ ^ i * ((i.choose j : ℝ) * A * B) =
        ((i.choose j : ℝ) * (A * δ⁻¹ ^ i)) * B by ring]
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (hleft j (Finset.mem_range_succ_iff.mp hj)) (by positivity))
        (hright (i - j) (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)
    _ = δ⁻¹ ^ i * C i := (Finset.mul_sum ..).symm
    _ ≤ δ⁻¹ ^ i * M := mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun j _ ↦ hC j) (Finset.mem_range_succ_iff.mpr hi)) (by positivity)

private theorem time_normal_jet_eq_iteratedDeriv {g : ℝ × E → ℂ}
    (hg : ContDiff ℝ ∞ g) (m : ℕ) (x : E) :
    iteratedFDeriv ℝ m g (0, x) (fun _ ↦ (1, 0)) =
      iteratedDeriv m (fun t : ℝ ↦ g (t, x)) 0 := by
  let L := ContinuousLinearMap.inl ℝ ℝ E
  let f := fun z : ℝ × E ↦ g (z + (0, x))
  have hf : ContDiff ℝ ∞ f := hg.comp (contDiff_id.add contDiff_const)
  rw [iteratedDeriv_eq_iteratedFDeriv]
  have heq : (fun t : ℝ ↦ g (t, x)) = f ∘ L := by
    funext t
    simp only [Function.comp_apply, f, L, ContinuousLinearMap.inl_apply, Prod.mk_add_mk,
      add_zero, zero_add]
  rw [heq, L.iteratedFDeriv_comp_right hf 0 (by simp),
    ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero]
  have he := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := g) m (0, x) (0 : ℝ × E)
  simpa only [zero_add, f, L, ContinuousLinearMap.inl_apply] using
    congrFun (congrArg DFunLike.coe he.symm) (fun _ ↦ ((1, 0) : ℝ × E))

private theorem timeBorelTerm_normal_jet {u : E → ℂ} (hu : ContDiff ℝ ∞ u)
    {δ : ℝ} (hδ : 0 < δ) (n m : ℕ) (x : E) :
    iteratedFDeriv ℝ m (timeBorelTerm u n δ) (0, x) (fun _ ↦ (1, 0)) =
      if m = n then u x else 0 := by
  rw [time_normal_jet_eq_iteratedDeriv (contDiff_timeBorelTerm hu n δ)]
  have ht : Tendsto (fun t : ℝ ↦ δ⁻¹ * t) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ ↦ δ⁻¹ * t) := continuous_const.mul continuous_id
    simpa only [mul_zero] using hcont.tendsto (0 : ℝ)
  have he : (fun t : ℝ ↦ timeBorelTerm u n δ (t, x)) =ᶠ[𝓝 0]
      (fun t ↦ (t ^ n / (n.factorial : ℝ)) • u x) := by
    filter_upwards [ht.eventually timeBorelBump.eventuallyEq_one] with t h
    unfold timeBorelTerm timeBorelMonomial
    change timeBorelBump (δ⁻¹ * t) = 1 at h
    rw [h, one_mul, smul_smul, mul_pow, ← mul_div_assoc, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hδ.ne', one_pow, one_mul]
  rw [he.iteratedDeriv_eq]
  rw [show (fun t : ℝ ↦ (t ^ n / (n.factorial : ℝ)) • u x) =
    fun t : ℝ ↦ ((n.factorial : ℝ)⁻¹) • (t ^ n • u x) from
      funext fun t ↦ by rw [smul_smul, div_eq_mul_inv, mul_comm]]
  rw [iteratedDeriv_fun_const_smul_field]
  change _ • iteratedDeriv m (fun t : ℝ ↦ (t ^ n) • u x) 0 = _
  rw [iteratedDeriv_smul_const (f := fun t : ℝ ↦ t ^ n) ((contDiff_id.pow n).contDiffAt) (u x),
    iteratedDeriv_fun_pow_zero]
  split <;> simp [Nat.factorial_ne_zero]

/-- A Borel series with smooth, compactly supported spatial coefficients.
At degree `n`, shrink the support in time until all derivatives of order less
than `n` are bounded by `2⁻ⁿ`. The degree-`n` normal derivative at zero is
independent of this shrinkage. -/
private theorem exists_timeBorelExtension (u : ℕ → E → ℂ)
    (hu : ∀ n, ContDiff ℝ ∞ (u n)) (hcu : ∀ n, HasCompactSupport (u n)) :
    ∃ g : ℝ × E → ℂ, ContDiff ℝ ∞ g ∧
      ∀ n x, iteratedFDeriv ℝ n g (0, x) (fun _ ↦ (1, 0)) = u n x := by
  choose C hC hbound using fun n k ↦ exists_timeBorelTerm_bound (hu n) (hcu n) n k
  let δ (n : ℕ) : ℝ := ((1 / 2 : ℝ) ^ n) / (1 + C n n)
  have hδ (n : ℕ) : δ n ∈ Ioc (0 : ℝ) 1 := by
    have hc := hC n n
    refine ⟨by dsimp [δ]; positivity, ?_⟩
    exact (div_le_one (by positivity)).mpr
      ((pow_le_one₀ (by norm_num) (by norm_num)).trans (by linarith))
  let F := fun n ↦ timeBorelTerm (u n) n (δ n)
  let B (k n : ℕ) : ℝ :=
    if k < n then (1 / 2 : ℝ) ^ n else δ n ^ n * ((δ n)⁻¹ ^ k * C n k)
  have hB (k : ℕ) : Summable (B k) := by
    apply summable_geometric_two.congr_atTop
    filter_upwards [eventually_gt_atTop k] with n hn
    exact (ite_eq_left hn).symm
  have hF (n : ℕ) : ContDiff ℝ ∞ (F n) := contDiff_timeBorelTerm (hu n) n (δ n)
  have hFB (k n : ℕ) (z : ℝ × E) : ‖iteratedFDeriv ℝ k (F n) z‖ ≤ B k n := by
    by_cases hkn : k < n
    · have hpos := (hδ n).1
      have hle := (hδ n).2
      have hpow : (δ n) ^ n * ((δ n)⁻¹ ^ k * C n n) =
          δ n ^ (n - k) * C n n := by
        rw [show δ n ^ n = δ n ^ (n - k) * δ n ^ k by
          rw [← pow_add, Nat.sub_add_cancel hkn.le], ← mul_assoc, mul_assoc (δ n ^ (n - k)),
          ← mul_pow, mul_inv_cancel₀ hpos.ne', one_pow, mul_one]
      change _ ≤ if k < n then _ else _
      rw [ite_eq_left hkn]
      refine (hbound n n _ (hδ n) k hkn.le z).trans ?_
      rw [hpow]
      refine (mul_le_mul_of_nonneg_right
        (by
          have hp : δ n ^ (n - k) ≤ δ n ^ 1 :=
            pow_le_pow_of_le_one hpos.le hle (by omega)
          simpa only [pow_one] using hp) (hC n n)).trans ?_
      dsimp [δ]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by have := hC n n; positivity)]
      have hc : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
      nlinarith only [hc]
    · simpa only [B, ite_eq_right hkn] using hbound n k _ (hδ n) k le_rfl z
  refine ⟨fun z ↦ ∑' n, F n z,
    contDiff_tsum hF (fun k _ ↦ hB k) (fun k n z _ ↦ hFB k n z), ?_⟩
  intro m x
  rw [iteratedFDeriv_tsum_apply hF (fun k _ ↦ hB k) (fun k n z _ ↦ hFB k n z) (by simp)]
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ ℝ × E) ℂ (fun _ ↦ (1, 0))
  change L (∑' n, iteratedFDeriv ℝ m (F n) (0, x)) = _
  rw [L.map_tsum ((hB m).of_norm_bounded fun n ↦ hFB m n (0, x))]
  change (∑' n, iteratedFDeriv ℝ m (F n) (0, x) (fun _ ↦ (1, 0))) = _
  simp only [F, timeBorelTerm_normal_jet (hu _) (hδ _).1]
  rw [tsum_eq_single m]
  · simp
  · intro n hn
    exact ite_eq_right (Ne.symm hn)

private theorem contDiff_slabNormalTrace {f : ℝ × E → ℂ}
    (hf : ContDiffOn ℝ ∞ f (rightSlab E)) (n : ℕ) :
    ContDiff ℝ ∞ (fun y : E ↦ iteratedFDerivWithin ℝ n f (rightSlab E) (0, y)
      (fun _ ↦ (1, 0))) := by
  induction n generalizing f with
  | zero =>
    simp only [iteratedFDerivWithin_zero_apply]
    exact hf.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ ↦ ⟨le_rfl, mem_univ _⟩)
  | succ n ih =>
    have hfun (y : E) := iteratedFDerivWithin_slabPartial (1, 0) hf n
      (z := (0, y)) ⟨le_rfl, mem_univ _⟩ (fun _ ↦ (1, 0))
    simp only [snoc_normal] at hfun
    simpa only [← hfun] using ih (contDiffOn_slabPartial (1, 0) hf)

private theorem exists_contDiff_eqOn_rightSlab_of_compact {f : ℝ × E → ℂ}
    (hf : ContDiffOn ℝ ∞ f (rightSlab E)) {K : Set E} (hK : IsCompact K)
    (hzero : ∀ z : ℝ × E, z.2 ∉ K → f z = 0) :
    ∃ g : ℝ × E → ℂ, ContDiff ℝ ∞ g ∧ EqOn g f (rightSlab E) := by
  let u := fun n (y : E) ↦ iteratedFDerivWithin ℝ n f (rightSlab E) (0, y) (fun _ ↦ (1, 0))
  have hu (n : ℕ) : HasCompactSupport (u n) := by
    refine HasCompactSupport.intro hK fun y hy ↦ ?_
    have he : f =ᶠ[𝓝[rightSlab E] ((0 : ℝ), y)] fun _ ↦ 0 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((hK.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds
          (show ((0 : ℝ), y) ∈ Prod.snd ⁻¹' Kᶜ from hy))] with z hz
      exact hzero z hz
    change (iteratedFDerivWithin ℝ n f (rightSlab E) (0, y)) (fun _ ↦ (1, 0)) = 0
    rw [he.iteratedFDerivWithin_eq (hzero _ hy)]
    cases n with
    | zero => exact iteratedFDerivWithin_zero_apply _
    | succ n => rw [iteratedFDerivWithin_succ_const]; rfl
  obtain ⟨g, hg, heq⟩ := exists_timeBorelExtension u (contDiff_slabNormalTrace hf) hu
  let w := f - g
  have hw : ContDiffOn ℝ ∞ w (rightSlab E) := hf.sub hg.contDiffOn
  have hjet (n : ℕ) (y : E) :
      iteratedFDerivWithin ℝ n w (rightSlab E) (0, y) (fun _ ↦ (1, 0)) = 0 := by
    have hz : ((0 : ℝ), y) ∈ rightSlab E := ⟨le_rfl, mem_univ _⟩
    change iteratedFDerivWithin ℝ n (f - g) (rightSlab E) (0, y) (fun _ ↦ (1, 0)) = 0
    rw [iteratedFDerivWithin_sub_apply ((hf _ hz).of_le (by simp))
        (hg.contDiffWithinAt.of_le (by simp)) uniqueDiffOn_rightSlab hz,
      iteratedFDerivWithin_eq_iteratedFDeriv uniqueDiffOn_rightSlab
        (hg.contDiffAt.of_le (by simp)) hz]
    change u n y - iteratedFDeriv ℝ n g (0, y) (fun _ ↦ (1, 0)) = 0
    rw [heq, sub_self]
  classical
  refine ⟨(rightSlab E).piecewise w 0 + g,
    (contDiff_piecewise_zero_of_slabJets_zero hw
      (all_slabJets_zero_of_normalJets_zero hw hjet)).add hg, ?_⟩
  intro z hz
  change (rightSlab E).piecewise w 0 z + g z = f z
  rw [piecewise_eq_of_mem _ _ _ hz]
  exact sub_add_cancel _ _

/-- A smooth function on the closed time slab in the three-dimensional ambient
space has a globally smooth extension on the unit sphere. A spatial bump gives
compact support before matching all normal time derivatives at the initial face. -/
theorem exists_contDiff_eqOn_timeSlab_unitSphere {f : ℝ × Space → ℂ}
    (hf : ContDiffOn ℝ ∞ f (Ici a ×ˢ (univ : Set Space))) :
    ∃ g : ℝ × Space → ℂ, ContDiff ℝ ∞ g ∧
      ∀ (t : Ici a) (y : UnitSphere), g (t, y) = f (t, y) := by
  let χ : ContDiffBump (0 : Space) := ⟨2, 3, by norm_num, by norm_num⟩
  let v := fun z : ℝ × Space ↦ χ z.2 • f (z.1 + a, z.2)
  have hv : ContDiffOn ℝ ∞ v (rightSlab Space) := by
    refine (χ.contDiff.comp contDiff_snd).contDiffOn.smul
      (hf.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffOn ?_)
    exact fun _ hz ↦ ⟨le_add_of_nonneg_left hz.1, mem_univ _⟩
  have hcompact : IsCompact (Metric.closedBall (0 : Space) χ.rOut) := isCompact_closedBall _ _
  have hzero (z : ℝ × Space) (hz : z.2 ∉ Metric.closedBall (0 : Space) χ.rOut) : v z = 0 := by
    have hχ := χ.zero_of_le_dist (le_of_not_ge fun h ↦ hz (Metric.mem_closedBall.mpr h))
    simp only [v, hχ, zero_smul]
  obtain ⟨G, hG, hEq⟩ := exists_contDiff_eqOn_rightSlab_of_compact hv hcompact hzero
  refine ⟨fun z ↦ G (z.1 - a, z.2),
    hG.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd), ?_⟩
  intro t y
  have hy : χ (y : Space) = 1 := χ.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, dist_zero_right, mem_sphere_zero_iff_norm.mp y.property]
    norm_num [χ])
  change G ((t : ℝ) - a, (y : Space)) = _
  rw [hEq (show ((t : ℝ) - a, (y : Space)) ∈ rightSlab Space from
    ⟨sub_nonneg.mpr t.property, mem_univ _⟩)]
  simp only [v, sub_add_cancel, hy, one_smul]

/-- The actual packet forcing for the higher heat inverse has a globally smooth
ambient extension. Its values on the sphere agree through the closed initial
time face, with the radial subtraction and every finite chart taper included. -/
theorem exists_contDiff_inwardPacketHeatSource {ι : Type*} [Fintype ι]
    {J r R B C : ℝ} (P d Λ : ℕ) (c : ℕ → ℝ) (ℓ : ℝ)
    (H : ℕ → ℝ × Space → ℂ)
    (hH : ∀ j, ContDiffOn ℝ ∞ (H j) (Ici a ×ˢ (univ : Set Space)))
    (F : ι → ℕ → SlowProfile a) (p : ι → UnitSphere)
    (hr : 0 < r) (hrR : r < R) (hB : 0 < B) (hBC : B < C) (hCJ : C < J)
    (i : ℕ) :
    ∃ f : ℝ → Space → ℂ, ContDiff ℝ ∞ (Function.uncurry f) ∧
      ∀ (t : Ici a) (y : UnitSphere),
        f t y = inwardPacketHeatSource P d Λ c ℓ H hH F p hr hrR hB hBC hCJ i t y := by
  obtain ⟨G, hG, hEq⟩ :=
    exists_contDiffOn_inwardPacketHeatSource P d Λ c ℓ H hH F p hr hrR hB hBC hCJ i
  obtain ⟨f, hf, hfEq⟩ := exists_contDiff_eqOn_timeSlab_unitSphere hG
  exact ⟨Function.curry f, by rwa [Function.uncurry_curry], fun t y ↦ (hfEq t y).trans (hEq t y)⟩

end NLW
