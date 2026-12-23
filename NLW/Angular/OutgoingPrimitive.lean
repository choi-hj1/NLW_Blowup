module

public import NLW.Angular.OutgoingIncident
public import NLW.Angular.AnglePrimitive

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The outgoing zero-mean angular primitive

The radial frequency is held fixed in the angular integration. Joint smoothness
on the open characteristic region lets the two partial derivatives commute.
-/

public section

open MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

/-- The leading outgoing potential for one incident wave, with the angle kept
independent of the radial and spatial variables. -/
@[expose] noncomputable def outgoingIncidentPrimitive (n : ℝ) (k : ℝ × ℝ)
    (A : ℝ × ℝ → ℝ) (p : ℝ × (ℝ × ℝ) × ℝ) : ℝ :=
  anglePrimitive (2 * Real.pi) (outgoingRoot n (planarNormSq k) p.1)
    (outgoingIncidentWave n k A) p

variable {n : ℝ} {k y : ℝ × ℝ} {A : ℝ × ℝ → ℝ} {t θ : ℝ}

/-- Open radial and spatial parameters for which the whole angle slice stays
on the smooth outgoing branch. -/
@[expose] noncomputable def outgoingPrimitiveRegion (n : ℝ) (k : ℝ × ℝ)
    (A : ℝ × ℝ → ℝ) : Set (ℝ × (ℝ × ℝ) × ℝ) :=
  interior {p | 0 < outgoingDiscriminant n (planarNormSq k) p.1 ∧
    ∀ z, (p.1, p.2.1, z) ∈ outgoingIncidentRegion n k A}

private theorem isOpen_outgoingPrimitiveRegion :
    IsOpen (outgoingPrimitiveRegion n k A) := isOpen_interior

private theorem mem_outgoingPrimitiveRegion_change_angle
    (hp : (t, y, θ) ∈ outgoingPrimitiveRegion n k A) (z : ℝ) :
    (t, y, z) ∈ outgoingPrimitiveRegion n k A := by
  let g : ℝ × (ℝ × ℝ) × ℝ → ℝ × (ℝ × ℝ) × ℝ := fun p => (p.1, p.2.1, θ)
  have hg : Continuous g := by fun_prop
  have hs : g ⁻¹' outgoingPrimitiveRegion n k A ⊆
      {p | 0 < outgoingDiscriminant n (planarNormSq k) p.1 ∧
        ∀ z, (p.1, p.2.1, z) ∈ outgoingIncidentRegion n k A} :=
    fun p h => by
      have hgmem : g p ∈ outgoingPrimitiveRegion n k A := h
      have hi := interior_subset (s := {p : ℝ × (ℝ × ℝ) × ℝ |
        0 < outgoingDiscriminant n (planarNormSq k) p.1 ∧
          ∀ z, (p.1, p.2.1, z) ∈ outgoingIncidentRegion n k A}) hgmem
      exact hi
  exact interior_maximal hs (isOpen_outgoingPrimitiveRegion.preimage hg)
    (show (t, y, z) ∈ g ⁻¹' outgoingPrimitiveRegion n k A from hp)

private theorem outgoingPrimitiveRegion_incident
    (hp : (t, y, θ) ∈ outgoingPrimitiveRegion n k A) :
    (t, y, θ) ∈ outgoingIncidentRegion n k A :=
  (interior_subset hp).2 θ

/-- The actual outgoing radial frequency is positive for positive temporal
frequency and nonzero spatial frequency. -/
theorem outgoingIncident_root_pos (hn : 0 < n) (hk : 0 < planarNormSq k) :
    0 < outgoingRoot n (planarNormSq k) t :=
  (outgoing_root_pos_iff hk).2 hn

/-- For the outgoing incident frequencies, division by the radial root is nondegenerate. -/
theorem outgoingIncident_root_ne_zero (hn : 0 < n) (hk : 0 < planarNormSq k) :
    outgoingRoot n (planarNormSq k) t ≠ 0 :=
  (outgoingIncident_root_pos hn hk).ne'

private theorem outgoingIncident_disc_pos
    (hp : (t, y, θ) ∈ outgoingPrimitiveRegion n k A) :
    0 < outgoingDiscriminant n (planarNormSq k) t :=
  (interior_subset hp).1

private theorem continuous_outgoingIncident_slice (hn : n ≠ 0) (hA : ContDiff ℝ ∞ A)
    (hp : (t, y, θ) ∈ outgoingPrimitiveRegion n k A) :
    Continuous (fun z => outgoingIncidentWave n k A (t, y, z)) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  exact (contDiffAt_outgoingIncidentWave hn hA
    (outgoingPrimitiveRegion_incident (mem_outgoingPrimitiveRegion_change_angle hp z))).continuousAt.comp (f := fun z : ℝ => (t, y, z))
    (show ContinuousAt (fun z : ℝ => (t, y, z)) z by fun_prop)

/-- The normalized outgoing primitive is periodic in angle. -/
theorem periodic_outgoingIncidentPrimitive (hn : n ≠ 0) (hA : ContDiff ℝ ∞ A)
    (hp : (t, y, θ) ∈ outgoingPrimitiveRegion n k A) :
    Function.Periodic (fun z => outgoingIncidentPrimitive n k A (t, y, z))
      (2 * Real.pi) :=
  periodic_anglePrimitive (s := outgoingRoot n (planarNormSq k) t) (continuous_outgoingIncident_slice hn hA hp)
    (outgoingIncidentWave_periodic_mean (outgoingPrimitiveRegion_incident hp)).1 (outgoingIncidentWave_periodic_mean (outgoingPrimitiveRegion_incident hp)).2

/-- The normalized outgoing primitive has zero angle mean. -/
theorem integral_outgoingIncidentPrimitive_eq_zero (hn : n ≠ 0) (hA : ContDiff ℝ ∞ A)
    (hp : (t, y, θ) ∈ outgoingPrimitiveRegion n k A) :
    (∫ z in (0 : ℝ)..2 * Real.pi, outgoingIncidentPrimitive n k A (t, y, z)) = 0 :=
  integral_anglePrimitive_eq_zero (s := outgoingRoot n (planarNormSq k) t)
    (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)
    (continuous_outgoingIncident_slice hn hA hp)

/-- At fixed radius and spatial point, multiplying the angle derivative by
the actual transport coefficient recovers the outgoing incident wave. -/
theorem mul_deriv_outgoingIncidentPrimitive (hn : 0 < n) (hk : 0 < planarNormSq k)
    (hA : ContDiff ℝ ∞ A) (hp : (t, y, θ) ∈ outgoingPrimitiveRegion n k A) :
    (-2 * outgoingRoot n (planarNormSq k) t) *
      deriv (fun z => outgoingIncidentPrimitive n k A (t, y, z)) θ =
        outgoingIncidentWave n k A (t, y, θ) :=
  mul_deriv_anglePrimitive (outgoingIncident_root_ne_zero hn hk)
    (continuous_outgoingIncident_slice hn.ne' hA hp)

private theorem contDiffOn_fixed_angle_integral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : IsOpen S) {f : E × ℝ → ℝ} {j : ℕ∞} (a b : ℝ)
    (hf : ContDiffOn ℝ j f (S ×ˢ Set.uIcc a b)) :
    ContDiffOn ℝ j (fun p => ∫ z in a..b, f (p, z)) S := by
  have h := ContDiffOn.parametric_integral (μ := volume)
    (f := fun (p : E) (z : ℝ) => f (p, z))
    hS isCompact_uIcc uIoc_subset_uIcc hf measure_uIoc_lt_top.ne
  simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  exact (contDiffOn_const (c := if a ≤ b then (1 : ℝ) else -1)).smul h

private theorem contDiffOn_outgoingIncident_angle_integral (hn : n ≠ 0)
    (hA : ContDiff ℝ ∞ A) :
    ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ) × ℝ =>
      ∫ z in (0 : ℝ)..p.2.2, outgoingIncidentWave n k A (p.1, p.2.1, z))
      (outgoingPrimitiveRegion n k A) := by
  have h := contDiffOn_fixed_angle_integral (isOpen_outgoingPrimitiveRegion (n := n) (k := k) (A := A)) 0 1
    (f := fun w => outgoingIncidentWave n k A (w.1.1, w.1.2.1, w.1.2.2 * w.2))
    (j := ⊤) (by
      intro w hw
      obtain ⟨⟨t, y, θ⟩, z⟩ := w
      exact ((contDiffAt_outgoingIncidentWave hn hA
        (outgoingPrimitiveRegion_incident (mem_outgoingPrimitiveRegion_change_angle hw.1 (θ * z)))).comp (f := fun w : (ℝ × (ℝ × ℝ) × ℝ) × ℝ =>
          (w.1.1, w.1.2.1, w.1.2.2 * w.2)) ((t, y, θ), z)
          (by fun_prop)).contDiffWithinAt)
  have hs := (contDiff_snd.snd.contDiffOn (s := outgoingPrimitiveRegion n k A)).smul h
  apply hs.congr
  intro p _
  change _ = p.2.2 • ∫ z in (0 : ℝ)..1, outgoingIncidentWave n k A (p.1, p.2.1, p.2.2 * z)
  simpa only [mul_zero, mul_one] using
    (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
      (fun z => outgoingIncidentWave n k A (p.1, p.2.1, z)) p.2.2).symm

/-- The actual primitive is jointly smooth in radius, both spatial coordinates,
and the angle throughout the open outgoing region. -/
theorem contDiffAt_outgoingIncidentPrimitive (hn : 0 < n) (hk : 0 < planarNormSq k)
    (hA : ContDiff ℝ ∞ A) (hp : (t, y, θ) ∈ outgoingPrimitiveRegion n k A) :
    ContDiffAt ℝ ∞ (outgoingIncidentPrimitive n k A) (t, y, θ) := by
  have ho := isOpen_outgoingPrimitiveRegion (n := n) (k := k) (A := A)
  have hraw := contDiffOn_outgoingIncident_angle_integral (k := k) hn.ne' hA
  have havg := contDiffOn_fixed_angle_integral ho 0 (2 * Real.pi)
    (f := fun w => ∫ z in (0 : ℝ)..w.2, outgoingIncidentWave n k A (w.1.1, w.1.2.1, z))
    (j := ⊤) (by
      intro w hw
      obtain ⟨⟨t, y, θ⟩, z⟩ := w
      exact ((hraw.contDiffAt (ho.mem_nhds
        (mem_outgoingPrimitiveRegion_change_angle hw.1 z))).comp (f := fun w : (ℝ × (ℝ × ℝ) × ℝ) × ℝ =>
          (w.1.1, w.1.2.1, w.2)) ((t, y, θ), z)
          (by fun_prop)).contDiffWithinAt)
  have hμ := (contDiffAt_outgoing_root (j := ∞) hn.ne'
    (outgoingIncident_disc_pos hp)).comp (t, y, θ) contDiffAt_fst
  exact ((hraw.contDiffAt (ho.mem_nhds hp)).sub
    ((havg.contDiffAt (ho.mem_nhds hp)).div_const _)).div
    (contDiffAt_const.mul hμ) (mul_ne_zero (by norm_num) (outgoingIncident_root_ne_zero hn hk))

private theorem hasDerivAt_radial_path (t : ℝ) (y : ℝ × ℝ) (θ : ℝ) :
    HasDerivAt (fun s => (s, y, θ)) (1, 0, 0) t :=
  HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t (y, θ))

private theorem hasDerivAt_angular_path (t : ℝ) (y : ℝ × ℝ) (θ : ℝ) :
    HasDerivAt (fun z => (t, y, z)) (0, 0, 1) θ :=
  HasDerivAt.prodMk (hasDerivAt_const θ t)
    (HasDerivAt.prodMk (hasDerivAt_const θ y) (hasDerivAt_id θ))

private theorem deriv_radial_slice {f : ℝ × (ℝ × ℝ) × ℝ → ℝ}
    (hf : DifferentiableAt ℝ f (t, y, θ)) :
    deriv (fun s => f (s, y, θ)) t = fderiv ℝ f (t, y, θ) (1, 0, 0) :=
  (hf.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_radial_path t y θ)).deriv

private theorem deriv_angular_slice {f : ℝ × (ℝ × ℝ) × ℝ → ℝ}
    (hf : DifferentiableAt ℝ f (t, y, θ)) :
    deriv (fun z => f (t, y, z)) θ = fderiv ℝ f (t, y, θ) (0, 0, 1) :=
  (hf.hasFDerivAt.comp_hasDerivAt θ
    (hasDerivAt_angular_path t y θ)).deriv

private theorem deriv_slices_commute {F : ℝ × (ℝ × ℝ) × ℝ → ℝ}
    (hF : ContDiffAt ℝ ∞ F (t, y, θ)) :
    deriv (fun z => deriv (fun s => F (s, y, z)) t) θ =
      deriv (fun s => deriv (fun z => F (s, y, z)) θ) t := by
  let v : ℝ × (ℝ × ℝ) × ℝ := (1, 0, 0)
  let w : ℝ × (ℝ × ℝ) × ℝ := (0, 0, 1)
  let D := fderiv ℝ (fderiv ℝ F) (t, y, θ)
  have hD : HasFDerivAt (fderiv ℝ F) D (t, y, θ) :=
    ((hF.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have he := (hF.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
  have lhs : HasDerivAt (fun z => deriv (fun s => F (s, y, z)) t) (D w v) θ := by
    have h : HasDerivAt (fun z => fderiv ℝ F (t, y, z)) (D w) θ :=
      hD.comp_hasDerivAt θ (hasDerivAt_angular_path t y θ)
    have hv : HasDerivAt (fun _ : ℝ => v) 0 θ := hasDerivAt_const θ v
    have h' : HasDerivAt (fun z => fderiv ℝ F (t, y, z) v) (D w v) θ := by
      simpa only [map_zero, add_zero] using HasDerivAt.clm_apply h hv
    apply h'.congr_of_eventuallyEq
    filter_upwards [(hasDerivAt_angular_path t y θ).continuousAt.eventually he] with z hz
    exact deriv_radial_slice (hz.differentiableAt (by simp))
  have rhs : HasDerivAt (fun s => deriv (fun z => F (s, y, z)) θ) (D v w) t := by
    have h : HasDerivAt (fun s => fderiv ℝ F (s, y, θ)) (D v) t :=
      hD.comp_hasDerivAt t (hasDerivAt_radial_path t y θ)
    have hw : HasDerivAt (fun _ : ℝ => w) 0 t := hasDerivAt_const t w
    have h' : HasDerivAt (fun s => fderiv ℝ F (s, y, θ) w) (D v w) t := by
      simpa only [map_zero, add_zero] using HasDerivAt.clm_apply h hw
    apply h'.congr_of_eventuallyEq
    filter_upwards [(hasDerivAt_radial_path t y θ).continuousAt.eventually he] with s hs
    exact deriv_angular_slice (hs.differentiableAt (by simp))
  rw [lhs.deriv, rhs.deriv]
  exact (hF.isSymmSndFDerivAt (by simp)).eq w v

private theorem eventually_deriv_angle_outgoingIncidentPrimitive (hn : 0 < n)
    (hk : 0 < planarNormSq k) (hA : ContDiff ℝ ∞ A)
    (hp : (t, y, θ) ∈ outgoingPrimitiveRegion n k A) :
    (fun s => 2 * deriv (fun z => outgoingIncidentPrimitive n k A (s, y, z)) θ) =ᶠ[𝓝 t]
      (fun s => -(outgoingIncidentWave n k A (s, y, θ) / outgoingRoot n (planarNormSq k) s)) := by
  have hopen := isOpen_outgoingPrimitiveRegion (n := n) (k := k) (A := A)
  filter_upwards [(hasDerivAt_radial_path t y θ).continuousAt.eventually (hopen.mem_nhds hp)]
    with s hs
  have h := mul_deriv_outgoingIncidentPrimitive hn hk hA hs
  have hμ := outgoingIncident_root_ne_zero hn hk (t := s)
  change _ = -(_ / _)
  rw [← neg_div]
  apply (eq_div_iff hμ).2
  rw [← h]
  ring

/-- The angular derivative of the slow radial correction is the negative
radial derivative of the profile divided by its radial frequency. -/
theorem deriv_angle_radial_outgoingIncidentPrimitive (hn : 0 < n) (hk : 0 < planarNormSq k)
    (hA : ContDiff ℝ ∞ A) (hp : (t, y, θ) ∈ outgoingPrimitiveRegion n k A) :
    deriv (fun z => 2 * deriv (fun s => outgoingIncidentPrimitive n k A (s, y, z)) t) θ =
      -deriv (fun s => outgoingIncidentWave n k A (s, y, θ) /
        outgoingRoot n (planarNormSq k) s) t := by
  rw [deriv_const_mul_field, deriv_slices_commute (contDiffAt_outgoingIncidentPrimitive hn hk hA hp),
    ← deriv_const_mul_field, (eventually_deriv_angle_outgoingIncidentPrimitive hn hk hA hp).deriv_eq]
  exact deriv.neg

private theorem continuous_outgoingDiscriminant (n K : ℝ) :
    Continuous (outgoingDiscriminant n K) := by
  unfold outgoingDiscriminant
  fun_prop

private theorem mem_outgoingPrimitiveRegion_of_extension {b : ℝ} (ht : t < b)
    (hdisc : 0 < outgoingDiscriminant n (planarNormSq k) t)
    (hregion : ∀ s < b, ∀ x z, (s, x, z) ∈ outgoingIncidentRegion n k A) :
    (t, y, θ) ∈ outgoingPrimitiveRegion n k A := by
  have hc := continuous_outgoingDiscriminant n (planarNormSq k)
  let V : Set (ℝ × (ℝ × ℝ) × ℝ) :=
    {p | p.1 < b} ∩ {p | 0 < outgoingDiscriminant n (planarNormSq k) p.1}
  have ho : IsOpen V := (isOpen_lt continuous_fst continuous_const).inter
    (isOpen_lt continuous_const (hc.comp continuous_fst))
  have hsub : V ⊆ {p | 0 < outgoingDiscriminant n (planarNormSq k) p.1 ∧
      ∀ z, (p.1, p.2.1, z) ∈ outgoingIncidentRegion n k A} :=
    fun p hp => ⟨hp.2, hregion p.1 hp.1 p.2.1⟩
  exact interior_maximal hsub ho (show (t, y, θ) ∈ V from ⟨ht, hdisc⟩)

/-- A bound `1/2` for the product of the root at `κ = 1` with the amplitude, as in Section 4.1 for
large `N`, places the full backward half-line, including its transition point, inside the open
primitive region. -/
theorem mem_outgoingPrimitiveRegion_of_le_one {M : ℝ} (hn : 0 < n)
    (hk : 0 < planarNormSq k) (hA : ∀ x, |A x| ≤ M)
    (hsmall : outgoingRoot n (planarNormSq k) 1 * M ≤ 1 / 2) (ht : t ≤ 1) :
    (t, y, θ) ∈ outgoingPrimitiveRegion n k A := by
  obtain ⟨δ, hδ, hright⟩ := exists_outgoingIncident_right_extension (k := k) (M := M) hn.ne'
  apply mem_outgoingPrimitiveRegion_of_extension (b := 1 + δ)
    (ht.trans_lt (lt_add_of_pos_right 1 hδ))
    (zero_lt_one.trans_le (one_le_outgoing_discriminant hk.le ht))
  intro s hs x z
  by_cases hs' : s ≤ 1
  · exact mem_outgoingIncidentRegion_of_le_one hn hk hs' hA hsmall
  · exact hright A hA s ⟨(lt_of_not_ge hs').le, hs.le⟩ x z

/-- A uniform short extension of the primitive region to the right of the
transition for each bounded, subcritical outgoing incident amplitude. -/
theorem exists_outgoingPrimitive_right_extension {M : ℝ} (hn : 0 < n)
    (hk : 0 < planarNormSq k) (hsmall : outgoingRoot n (planarNormSq k) 1 * M ≤ 1 / 2) :
    ∃ δ > (0 : ℝ), ∀ (A : ℝ × ℝ → ℝ), (∀ x, |A x| ≤ M) →
      ∀ s ≤ 1 + δ, ∀ x z, (s, x, z) ∈ outgoingPrimitiveRegion n k A := by
  obtain ⟨r, hr, hright⟩ := exists_outgoingIncident_right_extension (k := k) (M := M) hn.ne'
  have ho : IsOpen {s : ℝ | 0 < outgoingDiscriminant n (planarNormSq k) s} :=
    isOpen_lt continuous_const (continuous_outgoingDiscriminant _ _)
  have h1 : (1 : ℝ) ∈ {s : ℝ | 0 < outgoingDiscriminant n (planarNormSq k) s} := by
    norm_num [outgoingDiscriminant]
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp ho 1 h1
  refine ⟨min (r / 2) (ρ / 2), lt_min (by positivity) (by positivity), ?_⟩
  intro B hB s hs x z
  by_cases hs' : s ≤ 1
  · exact mem_outgoingPrimitiveRegion_of_le_one hn hk hB hsmall hs'
  have hsr : s < 1 + r := (hs.trans (add_le_add_right (min_le_left _ _) _)).trans_lt
    (add_lt_add_right (half_lt_self hr) _)
  have hsρ : s - 1 < ρ := sub_lt_iff_lt_add.mpr
    ((hs.trans (add_le_add_right (min_le_right _ _) _)).trans_lt
      (by simpa only [add_comm] using add_lt_add_right (half_lt_self hρ) (1 : ℝ)))
  have hd : 0 < outgoingDiscriminant n (planarNormSq k) s := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (lt_of_not_ge hs').le)]
    exact hsρ)
  apply mem_outgoingPrimitiveRegion_of_extension hsr hd
  intro u hu x' z'
  by_cases hu' : u ≤ 1
  · exact mem_outgoingIncidentRegion_of_le_one hn hk hu' hB hsmall
  · exact hright B hB u ⟨(lt_of_not_ge hu').le, hu.le⟩ x' z'

/-- The paper's individual outgoing angular potential. -/
@[expose] noncomputable def outgoingAngularPrimitive (N : ℕ) (Λ : ℝ)
    (lam : ℝ × ℝ → ℝ) (i : AngularIndex N) : ℝ × (ℝ × ℝ) × ℝ → ℝ :=
  outgoingIncidentPrimitive (angularTemporal N i) (angularWaveVector N Λ i)
    (incidentAmplitude N Λ lam)

/-- Every actual paper mode belongs to the open primitive region on the whole backward half-line
under the threshold of the incident construction. -/
theorem mem_outgoingPrimitiveRegion_of_angular {N : ℕ} {Λ : ℝ} {lam : ℝ × ℝ → ℝ}
    (hN : 2457600 ≤ N) (hΛ : 0 < Λ) (hlam : ∀ x, lam x ∈ Icc (0 : ℝ) 1)
    (i : AngularIndex N) (ht : t ≤ 1) :
    (t, y, θ) ∈ outgoingPrimitiveRegion (angularTemporal N i) (angularWaveVector N Λ i)
      (incidentAmplitude N Λ lam) := by
  have hN₁ : 1 ≤ N := (by decide : 1 ≤ (2457600 : ℕ)).trans hN
  obtain ⟨δ, hδ, hright⟩ := exists_outgoingAngular_right_extension hN₁ hΛ
  have hK : 0 ≤ planarNormSq (angularWaveVector N Λ i) := by
    unfold planarNormSq
    positivity
  apply mem_outgoingPrimitiveRegion_of_extension (b := 1 + δ)
    (ht.trans_lt (lt_add_of_pos_right 1 hδ))
    (zero_lt_one.trans_le (one_le_outgoing_discriminant hK ht))
  intro s hs x z
  by_cases hs' : s ≤ 1
  · exact (outgoingAngularWave_backward hN hΛ hlam i hs' x z).1
  · exact hright lam hlam i s ⟨(lt_of_not_ge hs').le, hs.le⟩ x z

private theorem angular_primitive_frequencies_pos {N : ℕ} {Λ : ℝ}
    (hN : 2457600 ≤ N) (hΛ : 0 < Λ) (i : AngularIndex N) :
    0 < angularTemporal N i ∧ 0 < planarNormSq (angularWaveVector N Λ i) := by
  have hN₁ : 1 ≤ N := (by decide : 1 ≤ (2457600 : ℕ)).trans hN
  have hn := zero_lt_one.trans_le (angular_temporal_bounds hN₁ i).1
  have hrad := (div_pos (pow_pos hΛ 2) (by norm_num : (0 : ℝ) < 32)).trans_le
    (angular_radial_bounds hN₁ Λ i).1
  have hK : 0 < planarNormSq (angularWaveVector N Λ i) / (4 * angularTemporal N i) := hrad
  exact ⟨hn, (div_pos_iff_of_pos_right (mul_pos (by norm_num) hn)).mp hK⟩

/-- For the prescribed paper amplitude, every outgoing angular primitive is jointly smooth at each
point of the backward half-line. -/
theorem contDiffAt_outgoingAngularPrimitive {N : ℕ} {Λ : ℝ} {lam : ℝ × ℝ → ℝ}
    (hN : 2457600 ≤ N) (hΛ : 0 < Λ) (hlam : ContDiff ℝ ∞ lam)
    (hrange : ∀ x, lam x ∈ Icc (0 : ℝ) 1) (i : AngularIndex N) (ht : t ≤ 1) :
    ContDiffAt ℝ ∞ (outgoingAngularPrimitive N Λ lam i) (t, y, θ) := by
  obtain ⟨hn, hk⟩ := angular_primitive_frequencies_pos hN hΛ i
  have hA : ContDiff ℝ ∞ (incidentAmplitude N Λ lam) :=
    (contDiff_const.mul hlam).div_const _
  exact contDiffAt_outgoingIncidentPrimitive hn hk hA
    (mem_outgoingPrimitiveRegion_of_angular hN hΛ hrange i ht)

/-- For large `N` the indexed primitive recovers the incident profile of that mode by angular
differentiation. -/
theorem mul_deriv_outgoingAngularPrimitive {N : ℕ} {Λ : ℝ} {lam : ℝ × ℝ → ℝ}
    (hN : 2457600 ≤ N) (hΛ : 0 < Λ) (hlam : ContDiff ℝ ∞ lam)
    (hrange : ∀ x, lam x ∈ Icc (0 : ℝ) 1) (i : AngularIndex N) (ht : t ≤ 1) :
    let ν := angularTemporal N i
    let v := angularWaveVector N Λ i
    (-2 * outgoingRoot ν (planarNormSq v) t) *
      deriv (fun z => outgoingAngularPrimitive N Λ lam i (t, y, z)) θ =
      outgoingIncidentWave ν v (incidentAmplitude N Λ lam) (t, y, θ) := by
  obtain ⟨hn, hk⟩ := angular_primitive_frequencies_pos hN hΛ i
  have hA : ContDiff ℝ ∞ (incidentAmplitude N Λ lam) :=
    (contDiff_const.mul hlam).div_const _
  exact mul_deriv_outgoingIncidentPrimitive hn hk hA
    (mem_outgoingPrimitiveRegion_of_angular hN hΛ hrange i ht)

/-- Translating the incident angle before integration translates the normalized
primitive by the same amount. The shift may be chosen separately at each slow point. -/
theorem outgoingIncidentPrimitive_shift (hn : n ≠ 0) (hA : ContDiff ℝ ∞ A)
    (hp : (t, y, θ) ∈ outgoingPrimitiveRegion n k A) (φ : ℝ) :
    anglePrimitive (2 * Real.pi) (outgoingRoot n (planarNormSq k) t)
      (fun p => outgoingIncidentWave n k A (p.1, p.2.1, p.2.2 + φ)) (t, y, θ) =
      outgoingIncidentPrimitive n k A (t, y, θ + φ) := by
  let T := 2 * Real.pi
  let f := fun z => outgoingIncidentWave n k A (t, y, z)
  let G := fun u => ∫ z in (0 : ℝ)..u, f z
  have hT : 0 < T := mul_pos (by norm_num) Real.pi_pos
  have hf : Continuous f := continuous_outgoingIncident_slice hn hA hp
  have hG : Continuous G := (intervalIntegral.differentiable_integral_of_continuous hf).continuous
  have hq := outgoingIncidentWave_periodic_mean (outgoingPrimitiveRegion_incident hp)
  have hper : Function.Periodic G T := by
    intro u
    have h := hq.1.intervalIntegral_add_eq_add 0 u (fun a b => hf.intervalIntegrable a b)
    simpa only [zero_add, hq.2, add_zero] using h
  have hshift (u : ℝ) : (∫ z in (0 : ℝ)..u, f (z + φ)) = G (u + φ) - G φ := by
    rw [intervalIntegral.integral_comp_add_right, zero_add, eq_sub_iff_add_eq]
    exact (add_comm _ _).trans (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 φ) (hf.intervalIntegrable φ (u + φ)))
  have hnorm : (∫ u in (0 : ℝ)..T, ∫ z in (0 : ℝ)..u, f (z + φ)) =
      (∫ u in (0 : ℝ)..T, G u) - T * G φ := by
    simp_rw [hshift]
    have hGc : Continuous (fun u => G (u + φ)) :=
      hG.comp (continuous_id.add continuous_const)
    rw [intervalIntegral.integral_sub (hGc.intervalIntegrable 0 T)
      intervalIntegrable_const, intervalIntegral.integral_comp_add_right, zero_add,
      add_comm T φ, hper.intervalIntegral_add_eq φ 0, zero_add,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  unfold outgoingIncidentPrimitive anglePrimitive
  change ((∫ z in (0 : ℝ)..θ, f (z + φ)) -
      (∫ u in (0 : ℝ)..T, ∫ z in (0 : ℝ)..u, f (z + φ)) / T) /
      (-2 * outgoingRoot n (planarNormSq k) t) = _
  change _ = (G (θ + φ) - (∫ u in (0 : ℝ)..T, G u) / T) / _
  rw [hshift, hnorm]
  congr 1
  field_simp [hT.ne']
  ring

/-- The principal outgoing coefficient annihilates the second angle derivative
of the leading primitive. -/
theorem outgoingIncidentPrimitive_principal_eq_zero (hn : 0 < n)
    (hp : (t, y, θ) ∈ outgoingPrimitiveRegion n k A) :
    let μ := outgoingRoot n (planarNormSq k) t
    ((t - 1) * μ ^ 2 - n * μ + planarNormSq k / 4) *
      deriv (fun z => deriv (fun u => outgoingIncidentPrimitive n k A (t, y, u)) z) θ = 0 := by
  dsimp only
  rw [outgoing_root_quadratic hn.ne' (outgoingIncident_disc_pos hp).le, zero_mul]

/-- The order-one single-wave outgoing residual vanishes for the primitive of
the actual Burgers profile. The spatial term differentiates in the original
wave-vector direction, with the angle held fixed. -/
theorem outgoingIncidentPrimitive_residual_eq_zero (hn : 0 < n) (hk : 0 < planarNormSq k)
    (hA : ContDiff ℝ ∞ A) (hp : (t, y, θ) ∈ outgoingPrimitiveRegion n k A) :
    let μ := outgoingRoot n (planarNormSq k) t
    let q := outgoingIncidentWave n k A
    let r := fun z => 2 * deriv (fun s => outgoingIncidentPrimitive n k A (s, y, z)) t
    (n - (t - 1) * μ) * deriv r θ + (t - 1) * deriv (fun s => q (s, y, θ)) t -
      fderiv ℝ q (t, y, θ) (0, k, 0) / (2 * μ) -
      μ * q (t, y, θ) * deriv (fun z => q (t, y, z)) θ = 0 := by
  let q := outgoingIncidentWave n k A
  let μ := outgoingRoot n (planarNormSq k)
  let G := outgoingGap n (planarNormSq k) t
  have hd := outgoingIncident_disc_pos hp
  have hμ := outgoingIncident_root_ne_zero hn hk (t := t)
  have hG : G ≠ 0 := by
    unfold G outgoingGap
    rw [outgoing_root_gap hn.ne' hd.le]
    exact mul_ne_zero hn.ne' (Real.sqrt_pos.2 hd).ne'
  have hqSmooth := contDiffAt_outgoingIncidentWave hn.ne' hA (outgoingPrimitiveRegion_incident hp)
  have hq : DifferentiableAt ℝ q (t, y, θ) := hqSmooth.differentiableAt (by simp)
  have hqrad : DifferentiableAt ℝ (fun s => q (s, y, θ)) t :=
    (hq.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_radial_path t y θ)).differentiableAt
  have hspatial :
      fderiv ℝ q (t, y, θ) (0, outgoingIncidentVelocity n k t, 0) =
        fderiv ℝ q (t, y, θ) (0, k, 0) / (2 * G) := by
    have hv : (0, outgoingIncidentVelocity n k t, 0) =
        (1 / (2 * G)) • ((0, k, 0) : ℝ × (ℝ × ℝ) × ℝ) := by
      simp [outgoingIncidentVelocity, G]
    rw [hv, map_smul, smul_eq_mul, one_div, inv_mul_eq_div]
  have hpde := outgoingIncidentWave_pde hn.ne' hA (outgoingPrimitiveRegion_incident hp)
  change deriv (fun s => q (s, y, θ)) t +
      fderiv ℝ q (t, y, θ) (0, outgoingIncidentVelocity n k t, 0) -
      (n - (t - 1) * μ t) * μ t / G ^ 2 * q (t, y, θ) +
      μ t ^ 2 / G * q (t, y, θ) * deriv (fun z => q (t, y, z)) θ = 0 at hpde
  rw [hspatial] at hpde
  have hμD : HasDerivAt μ (deriv μ t) t := by
    exact ((hasDerivAt_outgoing_root hn.ne' hd).differentiableAt).hasDerivAt
  have hquot : deriv (fun s => q (s, y, θ) / μ s) t =
      (deriv (fun s => q (s, y, θ)) t * μ t - q (t, y, θ) * deriv μ t) / μ t ^ 2 :=
    (hqrad.hasDerivAt.div hμD hμ).deriv
  dsimp only
  rw [deriv_angle_radial_outgoingIncidentPrimitive hn hk hA hp, hquot, ← neg_div]
  have hnorm := outgoing_root_burgers_normalization hn.ne' hk hd (q (t, y, θ))
    (deriv (fun s => q (s, y, θ)) t) (fderiv ℝ q (t, y, θ) (0, k, 0))
    (deriv (fun z => q (t, y, z)) θ)
  exact (mul_eq_zero.mp (hnorm.trans hpde)).resolve_left (div_ne_zero (neg_ne_zero.mpr hμ) hG)

end NLW
