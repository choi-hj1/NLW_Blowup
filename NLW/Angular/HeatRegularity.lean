module

public import NLW.Angular.HeatTheorem
public import NLW.Angular.SphereExtension

import NLW.Angular.PacketBump
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Joint regularity of the normalized spherical heat inverse -/

public section

open Filter Set
open scoped BigOperators ContDiff Topology

namespace NLW

/-- Radially extend a scaled word of a function on the sphere. -/
@[expose] noncomputable def normalizedSphereWord (J : ℝ) (u : ℝ → UnitSphere → ℝ)
    (w : List (Fin 3 × Fin 3)) (t : ℝ) (x : Space) : ℝ :=
  scaledSphereWord J w (u t) (sphereNormalize x)

/-- Radially extend a scaled word of the inverse off the unit sphere. -/
@[expose] noncomputable def normalizedHeatWord (J b a : ℝ) (f : ℝ → Space → ℝ)
    (w : List (Fin 3 × Fin 3)) (t : ℝ) (x : Space) : ℝ :=
  normalizedSphereWord J (angularHeatInverse (1 / (2 * J)) b a f) w t x

/-- The closed time half-line crossed with the punctured ambient space. -/
@[expose] def normalizedHeatDomain (a : ℝ) : Set (ℝ × Space) :=
  Ici a ×ˢ ({0} : Set Space)ᶜ

/-- The time derivative in terms of the source and the next two rotations. -/
@[expose] noncomputable def normalizedHeatTimeDerivative (J b a : ℝ)
    (f : ℝ → Space → ℝ) (w : List (Fin 3 × Fin 3)) (t : ℝ) (x : Space) : ℝ :=
  scaledAngularWord J w (f t) (sphereNormalize x : Space) +
    (1 / 8 : ℝ) * ∑ ij : Fin 3 × Fin 3, normalizedHeatWord J b a f (ij :: ij :: w) t x

/-- The linear coefficient for each rotation in the spatial partial derivative. -/
@[expose] noncomputable def normalizedHeatSpaceCoefficient (J : ℝ) (ij : Fin 3 × Fin 3)
    (x : Space) : Space →L[ℝ] ℝ :=
  (J * ‖x‖⁻¹ * (sphereNormalize x : Space) ij.1) • PiLp.proj 2 (fun _ : Fin 3 => ℝ) ij.2

/-- The spatial derivative of the normalized word. -/
@[expose] noncomputable def normalizedHeatSpaceDerivative (J b a : ℝ)
    (f : ℝ → Space → ℝ) (w : List (Fin 3 × Fin 3)) (t : ℝ) (x : Space) : Space →L[ℝ] ℝ :=
  ∑ ij : Fin 3 × Fin 3,
    normalizedHeatWord J b a f (ij :: w) t x • normalizedHeatSpaceCoefficient J ij x

private theorem sphereAngularDerivative_eq_scaledSphereWord_cons {J : ℝ} (hJ : 0 < J)
    (w : List (Fin 3 × Fin 3)) (u : UnitSphere → ℝ) (ij : Fin 3 × Fin 3) :
    sphereAngularDerivative ij.1 ij.2 (scaledSphereWord J w u) =
      fun y => J * scaledSphereWord J (ij :: w) u y := by
  funext y
  simp only [scaledSphereWord, ← mul_assoc, mul_inv_cancel₀ hJ.ne', one_mul]

/-- The spherical Laplacian of a word is the sum of its next two rotations,
with the factors converting scaled words to unit-sphere derivatives. -/
theorem sphereLaplacian_scaledSphereWord_eq_sum {J : ℝ} (hJ : 0 < J)
    (w : List (Fin 3 × Fin 3)) (u : UnitSphere → ℝ) (y : UnitSphere) :
    sphereLaplacian (scaledSphereWord J w u) y =
      (J ^ 2 / 2) * ∑ ij : Fin 3 × Fin 3, scaledSphereWord J (ij :: ij :: w) u y := by
  have hterm (ij : Fin 3 × Fin 3) :
      sphereAngularDerivative ij.1 ij.2
          (sphereAngularDerivative ij.1 ij.2 (scaledSphereWord J w u)) y =
        J ^ 2 * scaledSphereWord J (ij :: ij :: w) u y := by
    rw [sphereAngularDerivative_eq_scaledSphereWord_cons hJ w u ij,
      sphereAngularDerivative_const_mul, sphereAngularDerivative_eq_scaledSphereWord_cons hJ (ij :: w) u ij]
    ring
  have hprod := Fintype.sum_prod_type (fun ij : Fin 3 × Fin 3 =>
    sphereAngularDerivative ij.1 ij.2
      (sphereAngularDerivative ij.1 ij.2 (scaledSphereWord J w u)) y)
  rw [sphereLaplacian, ← hprod]
  simp_rw [hterm, ← Finset.mul_sum]
  ring

private theorem scale_mul_sphereLaplacian_scaledSphereWord {J : ℝ} (hJ : 0 < J)
    (w : List (Fin 3 × Fin 3)) (u : UnitSphere → ℝ) (y : UnitSphere) :
    (1 / (2 * J)) ^ 2 * sphereLaplacian (scaledSphereWord J w u) y =
      (1 / 8 : ℝ) * ∑ ij : Fin 3 × Fin 3, scaledSphereWord J (ij :: ij :: w) u y := by
  rw [sphereLaplacian_scaledSphereWord_eq_sum hJ, ← mul_assoc]
  congr 1
  field_simp [hJ.ne']
  norm_num

/-- The time partial derivative, including the right derivative at the base time. -/
theorem hasDerivWithinAt_normalizedHeatWord
    {f : ℝ → Space → ℝ} {J a b c t : ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hJ : 0 < J) (ha : 0 ≤ a)
    (hb : 1 ≤ b) (hc : 0 < c) (hcb : c ≤ b) (h : HasScaledSphereSourceDecay J a c f)
    (ht : a ≤ t) (w : List (Fin 3 × Fin 3)) (x : Space) :
    HasDerivWithinAt (fun s => normalizedHeatWord J b a f w s x)
      (normalizedHeatTimeDerivative J b a f w t x) (Ici a) t := by
  have hh := (angularHeatInverse_spec_of_scaledSphereSourceDecay hf hJ ha hb hc hcb h).2.2.1
    t ht w (sphereNormalize x)
  have hslice : ContDiff ℝ ∞ (f t) := hf.comp (contDiff_const.prodMk contDiff_id)
  simpa only [normalizedHeatWord, normalizedSphereWord, normalizedHeatTimeDerivative,
    scaledSphereWord_restrict J w hslice,
    scale_mul_sphereLaplacian_scaledSphereWord hJ] using hh

/-- A smooth ambient extension determines the spatial derivative of each
normalized word away from the origin. -/
theorem hasFDerivAt_normalizedSphereWord_space
    {u : ℝ → UnitSphere → ℝ} {J t : ℝ} (hJ : 0 < J)
    {G : Space → ℝ} (hG : ContDiff ℝ ∞ G) (heG : ∀ y : UnitSphere, G (y : Space) = u t y)
    (w : List (Fin 3 × Fin 3)) {x : Space} (hx : x ≠ 0) :
    HasFDerivAt (normalizedSphereWord J u w t)
      (∑ ij : Fin 3 × Fin 3, normalizedSphereWord J u (ij :: w) t x •
        normalizedHeatSpaceCoefficient J ij x) x := by
  let F := scaledAngularWord J w G
  have hF : ContDiff ℝ ∞ F := contDiff_scaledAngularWord J w hG
  have heG' : u t = (fun y : UnitSphere => G (y : Space)) := funext fun y => (heG y).symm
  have heq (v : List (Fin 3 × Fin 3)) (z : Space) :
      normalizedSphereWord J u v t z = scaledAngularWord J v G (sphereNormalize z : Space) := by
    simp only [normalizedSphereWord, heG', scaledSphereWord_restrict J v hG]
  have hd := (contDiffAt_comp_sphereNormalize hF hx).differentiableAt (by simp)
  have hederiv := fderiv_comp_sphereNormalize_eq_sum hx (hF.differentiable (by simp) _)
  have hEq :
      fderiv ℝ (fun z : Space => F (sphereNormalize z : Space)) x =
        ∑ ij : Fin 3 × Fin 3, normalizedSphereWord J u (ij :: w) t x •
          normalizedHeatSpaceCoefficient J ij x := by
    rw [hederiv, Fintype.sum_prod_type, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [heq, normalizedHeatSpaceCoefficient]
    have he : angularDerivative i j F (sphereNormalize x : Space) =
        J * scaledAngularWord J ((i, j) :: w) G (sphereNormalize x : Space) := by
      simp only [F, scaledAngularWord, ← mul_assoc, mul_inv_cancel₀ hJ.ne', one_mul]
    rw [he, smul_smul, smul_smul]
    congr 1
    ring
  rw [← hEq, funext (heq w)]
  exact hd.hasFDerivAt

/-- The spatial partial derivative of the normalized inverse away from the origin. -/
theorem hasFDerivAt_normalizedHeatWord_space
    {f : ℝ → Space → ℝ} {J a b c t : ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hJ : 0 < J) (ha : 0 ≤ a)
    (hb : 1 ≤ b) (hc : 0 < c) (hcb : c ≤ b) (h : HasScaledSphereSourceDecay J a c f)
    (ht : a ≤ t) (w : List (Fin 3 × Fin 3)) {x : Space} (hx : x ≠ 0) :
    HasFDerivAt (normalizedHeatWord J b a f w t)
      (normalizedHeatSpaceDerivative J b a f w t x) x := by
  obtain ⟨G, hG, heG⟩ :=
    (angularHeatInverse_spec_of_scaledSphereSourceDecay hf hJ ha hb hc hcb h).2.1 t ht
  exact hasFDerivAt_normalizedSphereWord_space hJ hG heG w hx

private theorem exists_bound_normalizedHeatWord
    {f : ℝ → Space → ℝ} {J a b c : ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hJ : 0 < J) (ha : 0 ≤ a)
    (hb : 1 ≤ b) (hc : 0 < c) (hcb : c ≤ b) (h : HasScaledSphereSourceDecay J a c f)
    (w : List (Fin 3 × Fin 3)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ a, ∀ x : Space, |normalizedHeatWord J b a f w t x| ≤ M := by
  obtain ⟨C, hC, hbound⟩ := exists_abs_scaledSphereWord_heat_solution_le 0
  obtain ⟨M, hM, hsize⟩ := h w (0 + 2)
  refine ⟨C * c * M, by positivity, fun t ht x => ?_⟩
  simpa only [normalizedHeatWord, normalizedSphereWord, pow_zero, inv_one, mul_one] using
    hbound hf hJ ha hb hc hcb h ht w hsize (sphereNormalize x)

private theorem exists_uniform_time_lipschitz_normalizedHeatWord
    {f : ℝ → Space → ℝ} {J a b c : ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hJ : 0 < J) (ha : 0 ≤ a)
    (hb : 1 ≤ b) (hc : 0 < c) (hcb : c ≤ b) (h : HasScaledSphereSourceDecay J a c f)
    (w : List (Fin 3 × Fin 3)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (x : Space) (t s : ℝ), a ≤ t → a ≤ s →
      dist (normalizedHeatWord J b a f w s x) (normalizedHeatWord J b a f w t x) ≤ K * dist s t := by
  obtain ⟨M, hM, hsize⟩ := h w 0
  choose B hB hBbound using fun ij : Fin 3 × Fin 3 =>
    exists_bound_normalizedHeatWord hf hJ ha hb hc hcb h (ij :: ij :: w)
  let K := M + (1 / 8 : ℝ) * ∑ ij, B ij
  have hsum : 0 ≤ ∑ ij, B ij := Finset.sum_nonneg fun ij _ => hB ij
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro x t s ht hs
  have hbound (v : ℝ) (hv : a ≤ v) : ‖normalizedHeatTimeDerivative J b a f w v x‖ ≤ K := by
    rw [Real.norm_eq_abs, normalizedHeatTimeDerivative]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · have hslice : ContDiff ℝ ∞ (f v) := hf.comp (contDiff_const.prodMk contDiff_id)
      simpa only [scaledSphereWord_restrict J w hslice, pow_zero, inv_one, mul_one] using
        hsize v hv (sphereNormalize x)
    · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
      exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun ij _ => hBbound ij v hv x)) (by norm_num)
  simpa only [dist_eq_norm_sub] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v hv => hasDerivWithinAt_normalizedHeatWord hf hJ ha hb hc hcb h hv w x)
      hbound (convex_Ici a) ht hs

/-- Uniform time Lipschitz bounds and continuity of spatial slices imply
joint continuity, including at the initial time. -/
theorem continuousOn_of_uniform_time_lipschitz
    {u : ℝ → Space → ℝ} {a K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ x t s, a ≤ t → a ≤ s → dist (u s x) (u t x) ≤ K * dist s t)
    (hspace : ∀ t ≥ a, ∀ x ≠ 0, ContinuousAt (u t) x) :
    ContinuousOn (Function.uncurry u) (normalizedHeatDomain a) := by
  intro p hp
  have ht : a ≤ p.1 := hp.1
  have hx : p.2 ≠ 0 := hp.2
  have hsp := hspace p.1 ht p.2 hx
  rw [Metric.continuousAt_iff] at hsp
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hlocal⟩ := hsp (ε / 2) (by positivity)
  have hK' : 0 < K + 1 := by positivity
  refine ⟨min δ (ε / 2 / (K + 1)), lt_min hδ (by positivity), ?_⟩
  intro q hq hqp
  have htime : dist q.1 p.1 ≤ dist q p := by
    rw [Prod.dist_eq]
    exact le_max_left _ _
  have hspace : dist q.2 p.2 ≤ dist q p := by
    rw [Prod.dist_eq]
    exact le_max_right _ _
  have htime' : K * dist q.1 p.1 < ε / 2 :=
    calc
      _ ≤ (K + 1) * dist q p :=
        mul_le_mul (le_add_of_nonneg_right zero_le_one) htime dist_nonneg hK'.le
      _ < ε / 2 := by
        rw [mul_comm]
        exact (lt_div_iff₀ hK').mp (lt_min_iff.mp hqp).2
  exact (dist_triangle _ (u p.1 q.2) _).trans_lt
    ((add_lt_add ((hbound q.2 p.1 q.1 ht hq.1).trans_lt htime')
      (hlocal (hspace.trans_lt (lt_min_iff.mp hqp).1))).trans_eq (add_halves ε))

/-- All normalized words are jointly continuous up to the initial time. -/
theorem continuousOn_normalizedHeatWord
    {f : ℝ → Space → ℝ} {J a b c : ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hJ : 0 < J) (ha : 0 ≤ a)
    (hb : 1 ≤ b) (hc : 0 < c) (hcb : c ≤ b) (h : HasScaledSphereSourceDecay J a c f)
    (w : List (Fin 3 × Fin 3)) :
    ContinuousOn (Function.uncurry (normalizedHeatWord J b a f w)) (normalizedHeatDomain a) := by
  obtain ⟨K, hK, hbound⟩ := exists_uniform_time_lipschitz_normalizedHeatWord hf hJ ha hb hc hcb h w
  exact continuousOn_of_uniform_time_lipschitz hK hbound fun _ ht _ hx =>
    (hasFDerivAt_normalizedHeatWord_space hf hJ ha hb hc hcb h ht w hx).continuousAt

private theorem hasFDerivWithinAt_uncurry_Ici_coprod
    {u d : ℝ → Space → ℝ} {a : ℝ} {p : ℝ × Space} {L : Space →L[ℝ] ℝ}
    (hp : p ∈ normalizedHeatDomain a)
    (hd : ∀ t ≥ a, ∀ x ≠ 0, HasDerivWithinAt (fun s => u s x) (d t x) (Ici a) t)
    (hcont : ContinuousWithinAt (Function.uncurry d) (normalizedHeatDomain a) p)
    (hspace : HasFDerivAt (u p.1) L p.2) :
    HasFDerivWithinAt (Function.uncurry u)
      (((ContinuousLinearMap.id ℝ ℝ).smulRight (d p.1 p.2)).coprod L) (normalizedHeatDomain a) p := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hhalf : 0 < ε / 2 := by positivity
  obtain ⟨δ, hδ, hlocal⟩ := Metric.continuousWithinAt_iff.mp hcont (ε / 2) hhalf
  have hspace' := Asymptotics.isLittleO_iff.mp hspace.isLittleO hhalf
  have hproj : Tendsto Prod.snd (𝓝[normalizedHeatDomain a] p) (𝓝 p.2) :=
    continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds p hδ),
    hproj.eventually hspace'] with q hq hnear hsmall
  have hp₁ : p.1 ∈ Ici a := hp.1
  have hq₁ : q.1 ∈ Ici a := hq.1
  have hq₂ : q.2 ≠ 0 := hq.2
  have hnear' : dist q p < δ := hnear
  have hseg : uIcc p.1 q.1 ⊆ Ici a := (convex_Ici a).ordConnected.uIcc_subset hp₁ hq₁
  have hdist (v : ℝ) (hv : v ∈ uIcc p.1 q.1) : dist v p.1 ≤ dist q.1 p.1 := by
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total p.1 q.1 with ho | ho
    · rw [uIcc_of_le ho] at hv
      rw [abs_of_nonneg (sub_nonneg.mpr hv.1), abs_of_nonneg (sub_nonneg.mpr ho)]
      linarith [hv.2]
    · rw [uIcc_comm, uIcc_of_le ho] at hv
      rw [abs_of_nonpos (sub_nonpos.mpr hv.2), abs_of_nonpos (sub_nonpos.mpr ho)]
      linarith [hv.1]
  have hderiv (v : ℝ) (hv : v ∈ uIcc p.1 q.1) :
      HasDerivWithinAt (fun s => u s q.2 - d p.1 p.2 * s)
        (d v q.2 - d p.1 p.2) (uIcc p.1 q.1) v := by
    have hmul : HasDerivWithinAt (fun s : ℝ => d p.1 p.2 * s) (d p.1 p.2)
        (uIcc p.1 q.1) v := by
      simpa only [id_eq, mul_one] using
        ((hasDerivAt_id v).const_mul (d p.1 p.2)).hasDerivWithinAt
    exact ((hd v (hseg hv) q.2 hq₂).mono hseg).fun_sub hmul
  have hbound (v : ℝ) (hv : v ∈ uIcc p.1 q.1) : ‖d v q.2 - d p.1 p.2‖ ≤ ε / 2 := by
    have hclose : dist (v, q.2) p < δ := by
      apply lt_of_le_of_lt _ hnear'
      rw [Prod.dist_eq, Prod.dist_eq]
      exact max_le_max (hdist v hv) le_rfl
    have hdc := hlocal (show (v, q.2) ∈ normalizedHeatDomain a from ⟨hseg hv, hq.2⟩) hclose
    exact (by simpa only [Function.uncurry, dist_eq_norm_sub] using hdc.le)
  have ht := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_Icc (min p.1 q.1) (max p.1 q.1)) left_mem_uIcc right_mem_uIcc
  have hfirst : ‖q.1 - p.1‖ ≤ ‖q - p‖ := by
    rw [Prod.norm_def]
    exact le_max_left _ _
  have hsecond : ‖q.2 - p.2‖ ≤ ‖q - p‖ := by
    rw [Prod.norm_def]
    exact le_max_right _ _
  change ‖u q.1 q.2 - u p.1 p.2 - _‖ ≤ _
  rw [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
  change ‖u q.1 q.2 - u p.1 p.2 - ((q.1 - p.1) * d p.1 p.2 + L (q.2 - p.2))‖ ≤ _
  calc
    _ = ‖(u q.1 q.2 - d p.1 p.2 * q.1 - (u p.1 q.2 - d p.1 p.2 * p.1)) +
        (u p.1 q.2 - u p.1 p.2 - L (q.2 - p.2))‖ := by congr 1; ring
    _ ≤ ε / 2 * ‖q.1 - p.1‖ + ε / 2 * ‖q.2 - p.2‖ :=
      (norm_add_le _ _).trans (add_le_add ht hsmall)
    _ ≤ ε / 2 * ‖q - p‖ + ε / 2 * ‖q - p‖ :=
      add_le_add (mul_le_mul_of_nonneg_left hfirst hhalf.le) (mul_le_mul_of_nonneg_left hsecond hhalf.le)
    _ = _ := by ring

private theorem contDiffOn_normalizedHeatSource
    {f : ℝ → Space → ℝ} {J a : ℝ} (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (w : List (Fin 3 × Fin 3)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space => scaledAngularWord J w (f p.1) (sphereNormalize p.2 : Space))
      (normalizedHeatDomain a) := by
  intro p hp
  have hnorm : ContDiffAt ℝ ∞ (fun q : ℝ × Space => (sphereNormalize q.2 : Space)) p :=
    (contDiffAt_sphereNormalize hp.2).comp p contDiff_snd.contDiffAt
  exact ((contDiff_uncurry_scaledAngularWord J w hf).contDiffAt.comp p
    (contDiff_fst.contDiffAt.prodMk hnorm)).contDiffWithinAt

private theorem contDiffOn_normalizedHeatSpaceCoefficient (J a : ℝ) (ij : Fin 3 × Fin 3) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Space => normalizedHeatSpaceCoefficient J ij p.2)
      (normalizedHeatDomain a) := by
  intro p hp
  have hn : ContDiffAt ℝ ∞ (fun z : Space => ‖z‖⁻¹) p.2 :=
    (contDiffAt_norm ℝ hp.2).inv (norm_ne_zero_iff.mpr hp.2)
  have ha := (PiLp.proj 2 (fun _ : Fin 3 => ℝ) ij.1).contDiff.contDiffAt.comp p.2
    (contDiffAt_sphereNormalize hp.2)
  have hh : ContDiffAt ℝ ∞ (normalizedHeatSpaceCoefficient J ij) p.2 :=
    ((contDiffAt_const.mul hn).mul ha).smul contDiffAt_const
  exact (hh.comp p contDiff_snd.contDiffAt).contDiffWithinAt

/-- The spacetime derivative combines the time partial derivative and the
ambient spatial derivative, with a right derivative at the initial time. -/
theorem hasFDerivWithinAt_normalizedHeatWord
    {f : ℝ → Space → ℝ} {J a b c : ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hJ : 0 < J) (ha : 0 ≤ a)
    (hb : 1 ≤ b) (hc : 0 < c) (hcb : c ≤ b) (h : HasScaledSphereSourceDecay J a c f)
    (w : List (Fin 3 × Fin 3)) {p : ℝ × Space} (hp : p ∈ normalizedHeatDomain a) :
    HasFDerivWithinAt (Function.uncurry (normalizedHeatWord J b a f w))
      (((ContinuousLinearMap.id ℝ ℝ).smulRight (normalizedHeatTimeDerivative J b a f w p.1 p.2)).coprod
        (normalizedHeatSpaceDerivative J b a f w p.1 p.2)) (normalizedHeatDomain a) p := by
  have ht : ContinuousOn (Function.uncurry (normalizedHeatTimeDerivative J b a f w))
      (normalizedHeatDomain a) := by
    unfold normalizedHeatTimeDerivative Function.uncurry
    exact (contDiffOn_normalizedHeatSource (J := J) (a := a) hf w).continuousOn.add
      (continuousOn_const.mul (continuousOn_finsetSum _ fun ij _ =>
        continuousOn_normalizedHeatWord hf hJ ha hb hc hcb h (ij :: ij :: w)))
  exact hasFDerivWithinAt_uncurry_Ici_coprod hp
    (fun t ht x _ => hasDerivWithinAt_normalizedHeatWord hf hJ ha hb hc hcb h ht w x)
    (ht p hp) (hasFDerivAt_normalizedHeatWord_space hf hJ ha hb hc hcb h hp.1 w hp.2)

/-- Joint smoothness follows when both partial derivatives are smooth
coefficients times finitely many members of a jointly continuous family. -/
theorem contDiffOn_of_normalizedWord_partials
    {v g : List (Fin 3 × Fin 3) → ℝ → Space → ℝ} {J a k : ℝ}
    (hcont : ∀ w, ContinuousOn (Function.uncurry (v w)) (normalizedHeatDomain a))
    (hg : ∀ w, ContDiffOn ℝ ∞ (Function.uncurry (g w)) (normalizedHeatDomain a))
    (htime : ∀ w t, a ≤ t → ∀ x ≠ 0,
      HasDerivWithinAt (fun s => v w s x)
        (g w t x + k * ∑ ij : Fin 3 × Fin 3, v (ij :: ij :: w) t x) (Ici a) t)
    (hspace : ∀ w t, a ≤ t → ∀ x ≠ 0, HasFDerivAt (v w t)
      (∑ ij : Fin 3 × Fin 3, v (ij :: w) t x • normalizedHeatSpaceCoefficient J ij x) x)
    (w : List (Fin 3 × Fin 3)) :
    ContDiffOn ℝ ∞ (Function.uncurry (v w)) (normalizedHeatDomain a) := by
  let dt (w : List (Fin 3 × Fin 3)) (t : ℝ) (x : Space) :=
    g w t x + k * ∑ ij : Fin 3 × Fin 3, v (ij :: ij :: w) t x
  let dx (w : List (Fin 3 × Fin 3)) (p : ℝ × Space) :=
    ∑ ij : Fin 3 × Fin 3, v (ij :: w) p.1 p.2 • normalizedHeatSpaceCoefficient J ij p.2
  have hU : UniqueDiffOn ℝ (normalizedHeatDomain a) :=
    (uniqueDiffOn_Ici a).prod isOpen_compl_singleton.uniqueDiffOn
  have hdt (w : List (Fin 3 × Fin 3)) :
      ContinuousOn (Function.uncurry (dt w)) (normalizedHeatDomain a) :=
    (hg w).continuousOn.add (continuousOn_const.mul (continuousOn_finsetSum _ fun ij _ =>
      hcont (ij :: ij :: w)))
  have hD (w : List (Fin 3 × Fin 3)) (p : ℝ × Space) (hp : p ∈ normalizedHeatDomain a) :
      HasFDerivWithinAt (Function.uncurry (v w))
        (((ContinuousLinearMap.id ℝ ℝ).smulRight (dt w p.1 p.2)).coprod (dx w p))
        (normalizedHeatDomain a) p :=
    hasFDerivWithinAt_uncurry_Ici_coprod hp (htime w) (hdt w p hp) (hspace w p.1 hp.1 p.2 hp.2)
  rw [contDiffOn_infty]
  intro n
  induction n generalizing w with
  | zero => exact contDiffOn_zero.mpr (hcont w)
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin hU]
    refine ⟨fun p hp => (hD w p hp).differentiableWithinAt,
      fun hn => (WithTop.natCast_ne_top n hn).elim, ?_⟩
    have ht : ContDiffOn ℝ n (Function.uncurry (dt w)) (normalizedHeatDomain a) :=
      (contDiffOn_infty.mp (hg w) n).add
        (contDiffOn_const.mul (ContDiffOn.sum fun ij _ => ih (ij :: ij :: w)))
    have hs : ContDiffOn ℝ n (dx w) (normalizedHeatDomain a) :=
      ContDiffOn.sum fun ij _ =>
        (ih (ij :: w)).smul (contDiffOn_infty.mp (contDiffOn_normalizedHeatSpaceCoefficient J a ij) n)
    let e := ContinuousLinearMap.coprodEquivL (𝕜 := ℝ) (E := ℝ) (F := Space) (G := ℝ) ℝ
    have htotal := e.toContinuousLinearMap.contDiff.comp_contDiffOn
      ((ht.smul (contDiffOn_const (c := ContinuousLinearMap.id ℝ ℝ))).prodMk hs)
    apply htotal.congr
    intro p hp
    rw [(hD w p hp).fderivWithin (hU p hp)]
    have heq : dt w p.1 p.2 • ContinuousLinearMap.id ℝ ℝ =
        (ContinuousLinearMap.id ℝ ℝ).smulRight (dt w p.1 p.2) :=
      ContinuousLinearMap.ext fun v => mul_comm _ _
    change _ = (dt w p.1 p.2 • ContinuousLinearMap.id ℝ ℝ).coprod (dx w p)
    rw [heq]

/-- The normalized inverse and each angular word are jointly smooth in time
and space on the closed time half-line away from the origin. -/
theorem contDiffOn_normalizedHeatWord
    {f : ℝ → Space → ℝ} {J a b c : ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hJ : 0 < J) (ha : 0 ≤ a)
    (hb : 1 ≤ b) (hc : 0 < c) (hcb : c ≤ b) (h : HasScaledSphereSourceDecay J a c f)
    (w : List (Fin 3 × Fin 3)) :
    ContDiffOn ℝ ∞ (Function.uncurry (normalizedHeatWord J b a f w)) (normalizedHeatDomain a) :=
  contDiffOn_of_normalizedWord_partials (J := J) (k := 1 / 8)
    (g := fun v t x => scaledAngularWord J v (f t) (sphereNormalize x : Space))
    (continuousOn_normalizedHeatWord hf hJ ha hb hc hcb h)
    (fun v => contDiffOn_normalizedHeatSource (J := J) (a := a) hf v)
    (fun v _ ht x _ => hasDerivWithinAt_normalizedHeatWord hf hJ ha hb hc hcb h ht v x)
    (fun v _ ht _ hx => hasFDerivAt_normalizedHeatWord_space hf hJ ha hb hc hcb h ht v hx) w

/-- A radial cutoff extends a jointly smooth normalized function across the
origin and preserves its values on the unit sphere. -/
theorem exists_contDiffOn_sphere_joint_extension
    {u : ℝ → UnitSphere → ℝ} {a : ℝ}
    (h : ContDiffOn ℝ ∞ (Function.uncurry (normalizedSphereWord 1 u [])) (normalizedHeatDomain a)) :
    ∃ G : ℝ × Space → ℝ, ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space)) ∧
      ∀ t ≥ a, ∀ y : UnitSphere, G (t, y) = u t y := by
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have hR : (1 : ℝ) / 2 < 3 / 4 := by norm_num
  let χ := fun x : Space => 1 - radialCutoff hr hR x
  have hχ : ContDiff ℝ ∞ (fun p : ℝ × Space => χ p.2) :=
    (contDiff_const.sub (contDiff_radialCutoff hr hR)).comp contDiff_snd
  let G := fun p : ℝ × Space => χ p.2 * normalizedSphereWord 1 u [] p.1 p.2
  refine ⟨G, ?_, fun t _ y => ?_⟩
  · intro p hp
    by_cases hx : p.2 = 0
    · have hloc : {q : ℝ × Space | ‖q.2‖ < 1 / 2} ∈ 𝓝 p := by
        apply (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds
        change ‖p.2‖ < 1 / 2
        simpa only [hx, norm_zero] using hr
      apply (contDiffWithinAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      · filter_upwards [nhdsWithin_le_nhds hloc] with q hq
        simp only [G, χ, radialCutoff_eq_one hr hR (show ‖q.2‖ ≤ 1 / 2 from hq.le), sub_self, zero_mul]
      · simp only [G, χ, hx, radialCutoff_eq_one hr hR (show ‖(0 : Space)‖ ≤ 1 / 2 by norm_num),
          sub_self, zero_mul]
    · have hloc : normalizedHeatDomain a ∈ 𝓝[Ici a ×ˢ (univ : Set Space)] p := by
        have hopen : {q : ℝ × Space | q.2 ≠ 0} ∈ 𝓝 p :=
          (isOpen_compl_singleton.preimage continuous_snd).mem_nhds hx
        filter_upwards [nhdsWithin_le_nhds hopen,
          (self_mem_nhdsWithin : Ici a ×ˢ (univ : Set Space) ∈ 𝓝[Ici a ×ˢ (univ : Set Space)] p)]
          with q hq₁ hq₂
        exact ⟨hq₂.1, hq₁⟩
      have hh := h p ⟨hp.1, hx⟩
      have hnorm := hh.mono_of_mem_nhdsWithin hloc
      exact hχ.contDiffAt.contDiffWithinAt.mul hnorm
  · have hy : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
    simp only [G, χ, normalizedSphereWord, scaledSphereWord, radialCutoff_eq_zero hr hR
      (show 3 / 4 ≤ ‖(y : Space)‖ by rw [hy]; norm_num), sub_zero, one_mul, sphereNormalize_coe]

/-- The inhomogeneous spherical inverse admits a jointly smooth ambient
extension up to the initial time. -/
theorem exists_contDiffOn_angularHeatInverse_joint_extension
    {f : ℝ → Space → ℝ} {J a b c : ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hJ : 0 < J) (ha : 0 ≤ a)
    (hb : 1 ≤ b) (hc : 0 < c) (hcb : c ≤ b) (h : HasScaledSphereSourceDecay J a c f) :
    ∃ G : ℝ × Space → ℝ, ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space)) ∧
      ∀ t ≥ a, ∀ y : UnitSphere, G (t, y) = angularHeatInverse (1 / (2 * J)) b a f t y :=
  exists_contDiffOn_sphere_joint_extension (contDiffOn_normalizedHeatWord hf hJ ha hb hc hcb h [])

end NLW
