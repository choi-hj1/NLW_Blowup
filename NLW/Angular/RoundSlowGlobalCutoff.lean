module

public import NLW.Angular.RoundSlowCommonLifespan
public import NLW.Angular.RoundSlowDataCutoff
public import NLW.Angular.OutgoingSlowComparison
import NLW.Angular.ChordAngle
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-! # Classical round slow comparison from local traces

The fixed physical collar supplies global smooth data for the common-lifespan
argument. The classical equations on the smaller disks use the original
stationary source and the original initial velocity error.
-/

public section

open Filter MeasureTheory Metric Set intervalIntegral
open scoped ContDiff Topology

namespace NLW

/-- The scalar reference ODE has a whole-line smooth realization preserving
the trace and the derivative on the closed outgoing interval. -/
theorem exists_contDiff_outgoing_slow_reference {ε Γ c₀ R₀ b : ℝ}
    (hε : 0 < ε) (hΓ : 0 < Γ) (hR₀ : 1 ≤ R₀) (hb : b ≤ 3 / 2)
    (hab : ε ^ 2 * R₀ < b)
    (hlarge : 8 * (|c₀| + Γ * (1 + Real.log R₀)) + 12 * Γ < R₀) :
    let a := ε ^ 2 * R₀
    let B := |c₀| + Γ * (1 + Real.log R₀)
    ∃ R : ℝ → ℝ, ContDiff ℝ ∞ R ∧ R a = outgoingSlowTrace ε Γ c₀ R₀ ∧
      ∀ t ∈ Icc a b,
        3 / 4 ≤ R t ∧ deriv R t = ε ^ 2 * Γ / outgoingSlowA ε c₀ t (R t) ∧
        ε ^ 2 * Γ / (2 * t) ≤ deriv R t ∧ deriv R t ≤ 2 * Γ * ε ^ 2 / t ∧
        |R t - 1| + |outgoingSlowA ε c₀ t (R t) - t| ≤
          ε ^ 2 * (4 * B + 6 * Γ * Real.log (t / a)) := by
  intro a B
  obtain ⟨u, htrace, hu⟩ := exists_outgoing_slow_reference hε hΓ hR₀ hb hab hlarge
  have ha : 0 < a := mul_pos (sq_pos_of_pos hε) (zero_lt_one.trans_le hR₀)
  have hdiff := uniqueDiffOn_Icc hab
  have hODE (t : ℝ) (ht : t ∈ Icc a b) := (hu t ht).1
  have hCd : ContDiffOn ℝ ∞ u (Icc a b) := by
    rw [contDiffOn_infty]
    intro n
    induction n with
    | zero =>
      exact contDiffOn_zero.mpr (fun t ht => (hODE t ht).continuousWithinAt)
    | succ n ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin hdiff]
      refine ⟨fun t ht => (hODE t ht).differentiableWithinAt, by simp, ?_⟩
      have hA : ContDiffOn ℝ n (fun t => outgoingSlowA ε c₀ t (u t)) (Icc a b) := by
        unfold outgoingSlowA
        exact (((contDiffOn_const.div ih
          (fun t ht => ne_of_gt (by linarith only [(hu t ht).2.1]))).sub
          contDiffOn_const).add contDiffOn_id).sub contDiffOn_const
      have hconst : ContDiffOn ℝ n (fun _ : ℝ => ε ^ 2 * Γ) (Icc a b) := contDiffOn_const
      refine (hconst.div hA (fun t ht => ne_of_gt
        ((half_pos (ha.trans_le ht.1)).trans (hu t ht).2.2.1))).congr ?_
      intro t ht
      exact (hODE t ht).derivWithin (hdiff t ht)
  obtain ⟨R, hR, heq⟩ := exists_contDiff_eqOn_roundSlow_Icc hab hCd
  refine ⟨R, hR, (heq (show a ∈ Icc a b from ⟨le_rfl, hab.le⟩)).trans htrace, ?_⟩
  intro t ht
  have hd : deriv R t = ε ^ 2 * Γ / outgoingSlowA ε c₀ t (u t) := by
    calc
      _ = derivWithin R (Icc a b) t :=
        ((hR.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt.derivWithin
          (hdiff t ht)).symm
      _ = derivWithin u (Icc a b) t := derivWithin_congr heq (heq ht)
      _ = _ := (hODE t ht).derivWithin (hdiff t ht)
  obtain ⟨_, hlow, _, _, hlog, hderivlo, hderivhi⟩ := hu t ht
  rw [heq ht, hd]
  exact ⟨hlow, rfl, hderivlo, by simpa only [mul_comm (ε ^ 2) Γ, ← mul_assoc] using hderivhi,
    hlog⟩

/-- The classical round slow perturbations exist from the local slow-data word
estimates on a fixed collar. The reference mass margin follows from its
logarithmic bound and the large starting radius. Here `radius` is measured
in physical arc length. -/
theorem eventually_exists_roundSlow_classical_of_local_data
    {m : ℕ} (hm : 8 ≤ m) {R₀ K V M r : ℝ}
    (hR₀ : 1 ≤ R₀) (hK : 0 ≤ K) (hV : 0 ≤ V) (hM : 0 ≤ M) (hr : 0 ≤ r)
    (hlarge : 4 * K * (1 + Real.log R₀) ≤ R₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {J c₀ b : ℝ}, 4 ≤ J →
      r + 2 ≤ J / 2 → (Real.pi / 2) ^ 3 / 24 * (r + 1) ^ 3 ≤ J ^ 2 / 2 →
      ∀ (p : UnitSphere) (radius : ℝ → ℝ) {U : Set Space}, IsOpen U →
      (∀ y : UnitSphere, J * sphericalArc y p < r + 2 → (y : Space) ∈ U) →
      ∀ (Ri Gi : Space → ℝ) (Rstar Astar : ℝ),
        ContDiffOn ℝ ∞ Ri U → ContDiffOn ℝ ∞ Gi U →
      ∀ (R : ℝ → ℝ), ContDiff ℝ ∞ R →
      let a := ε ^ 2 * R₀
      let S := fun x => -(J ^ 2)⁻¹ * sphericalLaplaceAt Gi x / 2 - Astar * ε ^ 2
      a < b → b ≤ 3 / 2 → R a = Rstar →
      (∀ t ∈ Icc a b, 0 ≤ radius t ∧ radius t ≤ r) →
      (∀ t ∈ Icc a b, 3 / 4 ≤ R t ∧ |deriv R t| ≤ V * ε ^ 2 / t ∧
        |outgoingSlowA ε c₀ t (R t) - t| ≤ K * ε ^ 2 * (1 + Real.log R₀ + Real.log (t / a))) →
      (∀ (y : UnitSphere) (w : List (Fin 3 × Fin 3)), J * sphericalArc y p < r + 2 →
        w.length ≤ m →
        |scaledAngularWord J w (fun x => Ri x - Rstar) (y : Space)| ≤
          M * ε ^ (2 + 1 / 256 : ℝ) ∧
        |scaledAngularWord J w S (y : Space)| ≤ M * ε ^ (2 + 1 / 256 : ℝ)) →
      ∃ W G : ℝ → C(UnitSphere, ℝ),
        EqOn (fun x => R a + W a x) (fun x : UnitSphere => Ri x)
          {x | J * sphericalArc x p < radius a} ∧ G a = 0 ∧
        (∀ t ∈ Icc a b, ∀ x : UnitSphere, J * sphericalArc x p < radius t →
          1 / 2 ≤ R t + W t x ∧ t / 2 ≤ outgoingSlowA ε c₀ t (R t + W t x) ∧
          outgoingSlowA ε c₀ t (R t + W t x) ≤ 2 * t ∧
          HasDerivWithinAt (fun s => G s x) (-(1 / 2 : ℝ) * W t x)
            {s ∈ Icc a b | J * sphericalArc x p < radius s} t ∧
          let q := (S x - ((J ^ 2)⁻¹ / 2) * sphereLaplacian (G t) x +
            deriv R t / ((R t + W t x) * R t) * W t x) /
            outgoingSlowA ε c₀ t (R t + W t x)
          HasDerivWithinAt (fun s => W s x) q
            {s ∈ Icc a b | J * sphericalArc x p < radius s} t ∧
          ‖q‖ ≤ C * ε ^ (2 + (1 / 256 : ℝ) / 2) / t) ∧
        (∀ v : List (Fin 3 × Fin 3), v.length ≤ m - 3 → ∀ t ∈ Icc a b, ∀ x : UnitSphere,
          ‖scaledSphereWord J v (W t) x‖ ≤ 268 * ε ^ (2 + (1 / 256 : ℝ) / 2) ∧
          ‖scaledSphereWord J v (G t) x‖ ≤ 268 * ε ^ (2 + (1 / 256 : ℝ) / 2)) ∧
        ∀ v : List (Fin 3 × Fin 3), v.length ≤ m - 3 →
          ∀ s ∈ Icc a b, ∀ t ∈ Icc s b, ∀ x : UnitSphere,
          ‖scaledSphereWord J v (W t) x - scaledSphereWord J v (W s) x‖ ≤
            (C * ε ^ (2 + (1 / 256 : ℝ) / 2) / s) * (t - s) := by
  obtain ⟨D, hD, hcut⟩ := exists_round_slow_data_cutoff r hr m
  obtain ⟨C, hC, hsolve⟩ := eventually_exists_roundSlow_classical_on_disks
    hm hR₀ (by norm_num : (0 : ℝ) < 1 / 256) hK hV (mul_nonneg hD hM)
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_mem_nhdsWithin, hsolve] with ε hε hsolve
  intro J c₀ b hJ harea hscale p radius U hU hUcollar Ri Gi Rstar Astar hRi hGi R hR
    a S hab hb hRa hrad href hlocal
  have hJpos : 0 < J := by linarith only [hJ]
  obtain ⟨f, S₀, _, hf, hS₀, _, _, heq, hnorm⟩ :=
    hcut (by linarith only [hJ]) hε hM harea hscale p hU hUcollar Ri Gi Rstar Astar hRi hGi hlocal
  have hmass (t : ℝ) (ht : t ∈ Icc a b) :=
    outgoingSlow_reference_quarter_of_log_bound hε hR₀ hK hlarge ht.1 (href t ht).2.2
  let ρ (t : ℝ) := J * Real.sin (radius t / J)
  have hcap (t : ℝ) (ht : t ∈ Icc a b) :
      physicalRoundDisk p J (ρ t) = {x | J * sphericalArc x p < radius t} := by
    have hθ : 0 ≤ radius t / J := div_nonneg (hrad t ht).1 hJpos.le
    have hθ' : radius t / J < Real.pi / 2 := by
      have hle : radius t / J ≤ 1 / 2 := (div_le_iff₀ hJpos).2 (by
        linarith only [harea, (hrad t ht).2])
      exact hle.trans_lt (by linarith only [Real.one_le_pi_div_two])
    rw [physicalRoundDisk_eq_arcBall hJpos hθ hθ' p]
    ext x
    change sphericalArc x p < radius t / J ↔ J * sphericalArc x p < radius t
    rw [lt_div_iff₀ hJpos, mul_comm J]
  obtain ⟨_, _, W, G, _, _, _, hinit, hG, hclass, hspace, htime⟩ :=
    hsolve hJ hf hS₀ R hR hab hb href hmass
      (fun w hw => (hnorm w hw).1) (fun w hw => (hnorm w hw).2) p ρ
  refine ⟨W, G, ?_, hG, ?_, hspace, htime⟩
  · intro x hx
    have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
    change R a + W a x = Ri x
    have hx' : x ∈ physicalRoundDisk p J (ρ a) := by rwa [hcap a ha]
    rw [hRa, hinit hx']
    change Rstar + f x = Ri x
    rw [(heq x (hx.le.trans (hrad a ha).2)).1]
    ring
  · intro t ht x hx
    have hset : {s ∈ Icc a b | x ∈ physicalRoundDisk p J (ρ s)} =
        {s ∈ Icc a b | J * sphericalArc x p < radius s} := by
      ext s
      constructor
      · rintro ⟨hs, hx⟩
        exact ⟨hs, by rwa [hcap s hs] at hx⟩
      · rintro ⟨hs, hx⟩
        exact ⟨hs, by rwa [hcap s hs]⟩
    have hh := hclass t ht x (by rwa [hcap t ht])
    rw [hset, (heq x (hx.le.trans (hrad t ht).2)).2] at hh
    exact hh

/-- For the positive scalar reference, the local slow-data estimates give
a strictly positive time derivative for the total velocity on each disk. -/
theorem eventually_exists_roundSlow_positive_velocity_of_local_data
    {m : ℕ} (hm : 8 ≤ m) {R₀ Γ c₀ M r : ℝ}
    (hR₀ : 1 ≤ R₀) (hΓ : 0 < Γ) (hM : 0 ≤ M) (hr : 0 ≤ r)
    (hlarge : 8 * (|c₀| + Γ * (1 + Real.log R₀)) + 12 * Γ < R₀)
    (hmass : 4 * (4 * (|c₀| + Γ * (1 + Real.log R₀)) + 6 * Γ) *
      (1 + Real.log R₀) ≤ R₀) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {J b : ℝ}, 4 ≤ J →
      r + 2 ≤ J / 2 → (Real.pi / 2) ^ 3 / 24 * (r + 1) ^ 3 ≤ J ^ 2 / 2 →
      ∀ (p : UnitSphere) (radius : ℝ → ℝ) {U : Set Space}, IsOpen U →
      (∀ y : UnitSphere, J * sphericalArc y p < r + 2 → (y : Space) ∈ U) →
      ∀ (Ri Gi : Space → ℝ) (Astar : ℝ),
        ContDiffOn ℝ ∞ Ri U → ContDiffOn ℝ ∞ Gi U →
      let a := ε ^ 2 * R₀
      let Rstar := outgoingSlowTrace ε Γ c₀ R₀
      let S := fun x => -(J ^ 2)⁻¹ * sphericalLaplaceAt Gi x / 2 - Astar * ε ^ 2
      a < b → b ≤ 3 / 2 →
      (∀ t ∈ Icc a b, 0 ≤ radius t ∧ radius t ≤ r) →
      (∀ (y : UnitSphere) (w : List (Fin 3 × Fin 3)), J * sphericalArc y p < r + 2 →
        w.length ≤ m →
        |scaledAngularWord J w (fun x => Ri x - Rstar) (y : Space)| ≤ M * ε ^ (2 + 1 / 256 : ℝ) ∧
        |scaledAngularWord J w S (y : Space)| ≤ M * ε ^ (2 + 1 / 256 : ℝ)) →
      ∃ (R : ℝ → ℝ) (W G : ℝ → C(UnitSphere, ℝ)),
        ContDiff ℝ ∞ R ∧ R a = Rstar ∧
        EqOn (fun x => R a + W a x) (fun x : UnitSphere => Ri x)
          {x | J * sphericalArc x p < radius a} ∧ G a = 0 ∧
        let P (t : ℝ) (x : UnitSphere) := Gi x - (∫ s in a..t, R s) / 2 + G t x
        (∀ x : UnitSphere, P a x = Gi x) ∧
        (∀ t ∈ Icc a b, ∀ x : UnitSphere, J * sphericalArc x p < radius t →
          1 / 2 ≤ R t + W t x ∧ t / 2 ≤ outgoingSlowA ε c₀ t (R t + W t x) ∧
          outgoingSlowA ε c₀ t (R t + W t x) ≤ 2 * t ∧
          HasDerivWithinAt (fun s => P s x) (-(1 / 2 : ℝ) * (R t + W t x))
            {s ∈ Icc a b | J * sphericalArc x p < radius s} t ∧
          let q := (S x - ((J ^ 2)⁻¹ / 2) * sphereLaplacian (G t) x +
            deriv R t / ((R t + W t x) * R t) * W t x) /
            outgoingSlowA ε c₀ t (R t + W t x)
          HasDerivWithinAt (fun s => R s + W s x) (deriv R t + q)
            {s ∈ Icc a b | J * sphericalArc x p < radius s} t ∧
          Γ / 4 * ε ^ 2 / t ≤ deriv R t + q ∧ deriv R t + q ≤ (9 * Γ / 4) * ε ^ 2 / t) ∧
        ∀ v : List (Fin 3 × Fin 3), v.length ≤ m - 3 → ∀ t ∈ Icc a b, ∀ x : UnitSphere,
          ‖scaledSphereWord J v (W t) x‖ ≤ 268 * ε ^ (2 + (1 / 256 : ℝ) / 2) ∧
          ‖scaledSphereWord J v (G t) x‖ ≤ 268 * ε ^ (2 + (1 / 256 : ℝ) / 2) := by
  let B := |c₀| + Γ * (1 + Real.log R₀)
  have hB : 0 ≤ B := add_nonneg (abs_nonneg _)
    (mul_nonneg hΓ.le (by linarith only [Real.log_nonneg hR₀]))
  have hK : 0 ≤ 4 * B + 6 * Γ := by linarith only [hB, hΓ]
  have hV : 0 ≤ 2 * Γ := by linarith only [hΓ]
  obtain ⟨C, hC, hlocal⟩ := eventually_exists_roundSlow_classical_of_local_data
    hm hR₀ hK hV hM hr hmass
  let ν : ℝ := (1 / 256 : ℝ) / 2
  have hν : 0 < ν := by norm_num [ν]
  have htend : Tendsto (fun ε : ℝ => ε ^ ν) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ => ε ^ ν) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ ν)) :=
      (Real.continuousAt_rpow_const 0 ν (Or.inr hν.le)).continuousWithinAt (s := Ioi 0)
    rwa [Real.zero_rpow hν.ne'] at h
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ^ ν < Γ / (4 * C) :=
    htend.eventually (gt_mem_nhds (div_pos hΓ (mul_pos (by norm_num) hC)))
  filter_upwards [eventually_mem_nhdsWithin, hlocal, hsmall] with ε hε hlocal hsmall
  intro J b hJ harea hscale p radius U hU hcollar Ri Gi Astar hRi hGi a Rstar S hab hb hrad hdata
  have hεpos : 0 < ε := hε
  obtain ⟨R, hR, hRa, href⟩ := exists_contDiff_outgoing_slow_reference hεpos hΓ hR₀ hb hab hlarge
  have ha : 0 < a := mul_pos (sq_pos_of_pos hεpos) (zero_lt_one.trans_le hR₀)
  have href' (t : ℝ) (ht : t ∈ Icc a b) :
      3 / 4 ≤ R t ∧ |deriv R t| ≤ (2 * Γ) * ε ^ 2 / t ∧
      |outgoingSlowA ε c₀ t (R t) - t| ≤
      (4 * B + 6 * Γ) * ε ^ 2 * (1 + Real.log R₀ + Real.log (t / a)) := by
    obtain ⟨hlo, _, hdlo, hdhi, hlog⟩ := href t ht
    have htpos := ha.trans_le ht.1
    have hratio : 1 ≤ t / a := (le_div_iff₀ ha).2 (by simpa only [one_mul] using ht.1)
    have hL := Real.log_nonneg hratio
    have hL₀ := Real.log_nonneg hR₀
    have hderivpos : 0 ≤ deriv R t := (div_nonneg (mul_nonneg (sq_nonneg _) hΓ.le)
      (mul_nonneg (by norm_num) htpos.le)).trans hdlo
    refine ⟨hlo, by rwa [abs_of_nonneg hderivpos], ?_⟩
    calc
      _ ≤ ε ^ 2 * (4 * B + 6 * Γ * Real.log (t / a)) :=
        (le_add_of_nonneg_left (abs_nonneg (R t - 1))).trans hlog
      _ ≤ ε ^ 2 * ((4 * B + 6 * Γ) * (1 + Real.log R₀ + Real.log (t / a))) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        calc
          _ ≤ (4 * B + 6 * Γ) + (4 * B + 6 * Γ) * Real.log (t / a) :=
            add_le_add (le_add_of_nonneg_right (by linarith only [hΓ]))
              (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by linarith only [hB])) hL)
          _ = (4 * B + 6 * Γ) * (1 + Real.log (t / a)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hL₀]) hK
      _ = _ := by ring
  obtain ⟨W, G, hinit, hG, hclass, hwords, _⟩ :=
    hlocal hJ harea hscale p radius hU hcollar Ri Gi Rstar Astar hRi hGi R hR hab hb hRa
      hrad href' hdata
  refine ⟨R, W, G, hR, hRa, hinit, hG, ?_, ?_, hwords⟩
  · intro x
    change Gi x - (∫ t in a..a, R t) / 2 + G a x = Gi x
    rw [integral_same, zero_div, sub_zero, hG, zero_apply, add_zero]
  intro t ht x hx
  obtain ⟨hvel, hlo, hhi, hg, hq, hqbd⟩ := hclass t ht x hx
  have htpos := ha.trans_le ht.1
  have hCr : C * ε ^ ν ≤ Γ / 4 := by
    have hh := (lt_div_iff₀ (show 0 < 4 * C by positivity)).1 hsmall
    apply (le_div_iff₀ (by norm_num)).2
    calc
      _ = ε ^ ν * (4 * C) := by ring
      _ ≤ Γ := hh.le
  have hbd : C * ε ^ (2 + ν) / t ≤ (Γ / 4) * ε ^ 2 / t := by
    apply div_le_div_of_nonneg_right _ htpos.le
    rw [Real.rpow_add hεpos, Real.rpow_two]
    calc
      _ = (C * ε ^ ν) * ε ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCr (sq_nonneg _)
  have hP := integral_hasDerivAt_right (hR.continuous.intervalIntegrable a t)
    hR.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    (hR.continuous.continuousAt : ContinuousAt R t)
  have hP' := (((hP.div_const 2).const_sub (Gi x)).hasDerivWithinAt.add hg)
  refine ⟨hvel, hlo, hhi, ?_, (hR.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt.add hq,
    ?_, ?_⟩
  · convert hP' using 1
    ring
  · have hqlo := (abs_le.mp (hqbd.trans hbd)).1
    have hdlo := (href t ht).2.2.1
    calc
      _ = ε ^ 2 * Γ / (2 * t) + -(Γ / 4 * ε ^ 2 / t) := by ring
      _ ≤ _ := add_le_add hdlo hqlo
  · have hqhi := (abs_le.mp (hqbd.trans hbd)).2
    have hdhi := (href t ht).2.2.2.1
    calc
      _ ≤ 2 * Γ * ε ^ 2 / t + Γ / 4 * ε ^ 2 / t := add_le_add hdhi hqhi
      _ = _ := by ring

end NLW
