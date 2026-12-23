module

public import NLW.Angular.LineForcingJets
public import NLW.Angular.LineSolution
public import NLW.Angular.ProfileSeminorm

import NLW.Angular.JetMultipliers
import NLW.Angular.ProfileMultipliers
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Uniform weighted estimates for reconstructed line sources

The coefficient seminorm controls physical-angle derivatives and slow
within-derivatives on the closed slow domain, uniformly in the phase.
-/

public section

open Set Filter
open scoped ContDiff Topology

namespace NLW

/-- The slow within-derivative of a physical-angle derivative of a line source. -/
@[expose] noncomputable def lineSourceMixedJet (a : ℝ)
    (F : ℝ × (ℝ × ℝ) × ℝ → ℝ) (n j : ℕ) (z : ProfilePoint) (θ : ℝ) :
    ProfilePoint [×n]→L[ℝ] ℝ :=
  iteratedFDerivWithin ℝ n
    (fun y : ProfilePoint ↦ iteratedDeriv j (fun t ↦ F (y.1, y.2, t)) θ)
    (profileDomain a) z

private theorem lineForcing_congr_germ {a : ℝ} {z : ProfilePoint}
    {f g : ProfilePoint → WaveLattice → ℂ} (h : f =ᶠ[𝓝[profileDomain a] z] g)
    (p : WaveLattice) (M : ℕ) (φ : ℝ) (θ : ℝ) :
    lineForcing p M φ f =ᶠ[𝓝[Ici a ×ˢ (univ : Set ((ℝ × ℝ) × ℝ))] (z.1, z.2, θ)]
      lineForcing p M φ g := by
  have ht : Tendsto (fun x : ℝ × (ℝ × ℝ) × ℝ ↦ (x.1, x.2.1))
      (𝓝[Ici a ×ˢ (univ : Set ((ℝ × ℝ) × ℝ))] (z.1, z.2, θ))
      (𝓝[profileDomain a] z) :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousWithinAt
      |>.tendsto_nhdsWithin (fun _ hx ↦ ⟨hx.1, mem_univ _⟩)
  have he : ∀ᶠ x in 𝓝[Ici a ×ˢ (univ : Set ((ℝ × ℝ) × ℝ))] (z.1, z.2, θ),
      f (x.1, x.2.1) = g (x.1, x.2.1) := ht h
  exact he.mono fun x hx ↦ by simp only [lineForcing, hx]

/-- A bundled slow profile reconstructs a jointly smooth line source, including at
the initial boundary. Compact-local rapidity suffices for this assertion. -/
theorem SlowProfile.contDiffOn_lineForcing {a : ℝ} (u : SlowProfile a)
    {p : WaveLattice} (hp : p.1 ≠ 0) {M : ℕ} (hM : 0 < M) (φ : ℝ) :
    ContDiffOn ℝ ∞ (lineForcing p M φ u.representative)
      (Ici a ×ˢ (univ : Set ((ℝ × ℝ) × ℝ))) := by
  intro x hx
  have hz : (x.1, x.2.1) ∈ profileDomain a := ⟨hx.1, mem_univ _⟩
  obtain ⟨g, hg, he⟩ := u.locallyRapid_representative _ hz
  exact (NLW.contDiffOn_lineForcing hg hp hM x hx).congr_of_eventuallyEq_of_mem
    (lineForcing_congr_germ he p M φ x.2.2) hx

/-- Physical-angle differentiation preserves the inverse covering and generator-height
gain, with the bundled slow jet seminorm as the coefficient bound. -/
theorem SlowProfile.norm_lineSourceMixedJet_le {a : ℝ} (u : SlowProfile a)
    {p : WaveLattice} (hp : p.1 ≠ 0) (M : ℕ) (φ : ℝ)
    (n j : ℕ) (z : profileDomain a) (θ : ℝ) :
    ‖lineSourceMixedJet a (lineForcing p M φ u.representative) n j z θ‖ ≤
      ((M : ℝ)⁻¹ * (latticeWeight p - 1)⁻¹) ^ j * u.jetSeminorm n j z := by
  obtain ⟨g, hg, he⟩ := u.locallyRapid_representative z z.property
  have hEq :
      (fun y : ProfilePoint ↦ iteratedDeriv j
        (fun t ↦ lineForcing p M φ u.representative (y.1, y.2, t)) θ) =ᶠ[𝓝[profileDomain a] (z : ProfilePoint)]
      (fun y : ProfilePoint ↦ iteratedDeriv j
        (fun t ↦ lineForcing p M φ g (y.1, y.2, t)) θ) :=
    he.mono fun y hy ↦ by simp only [lineForcing, hy]
  have hseminorm : u.jetSeminorm n j z = profileJetSeminorm a g n j z := by
    unfold SlowProfile.jetSeminorm profileJetSeminorm
    exact tsum_congr fun q ↦ by rw [profile_jet_eq_of_eventuallyEq z.property he n q]
  rw [lineSourceMixedJet, hEq.iteratedFDerivWithin_eq (hEq.eq_of_nhdsWithin z.property), hseminorm]
  simpa only [profileSlowWeight, pow_zero, one_mul, mul_one, profileJetSeminorm] using
    weighted_mixed_jet_lineForcing_le (M := M) (φ := φ) hg hp n j 0 0 z.property θ

private theorem line_scale_nonneg (p : WaveLattice) (M j : ℕ) :
    0 ≤ ((M : ℝ)⁻¹ * (latticeWeight p - 1)⁻¹) ^ j :=
  pow_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))
    (inv_nonneg.mpr (sub_nonneg.mpr (one_le_lattice_weight p)))) j

namespace IncidentLabels

variable {N Λ : ℕ} (labels : IncidentLabels N Λ) (i : AngularIndex N)
variable {a : ℝ}

/-- The normalized punctured incident source, bundled on the slow half-space. -/
noncomputable def incidentLineSourceProfile (R : SlowProfile a) : SlowProfile a :=
  let m : WaveLattice → ℂ := (labels.incidentResonances i).indicator
    (fun _ ↦ (↑(-angularDamping N Λ i) : ℂ))
  let hm : ∀ q, ‖m q‖ ≤ |angularDamping N Λ i| * latticeWeight q ^ 0 := by
    intro q
    by_cases hq : q ∈ labels.incidentResonances i
    · simp [m, indicator_of_mem hq, Complex.norm_real]
    · simp [m, indicator_of_notMem hq]
  SlowProfile.multiplierLinearMap m hm R

/-- Bundling preserves the coefficients of the actual normalized incident source. -/
theorem incidentLineSourceProfile_apply (R : SlowProfile a) (z : profileDomain a)
    (q : WaveLattice) :
    labels.incidentLineSourceProfile i R z q = labels.incidentLineSource i R.representative z q := by
  unfold incidentLineSourceProfile
  rw [SlowProfile.multiplierLinearMap_apply, incidentLineSource]
  by_cases hq : q ∈ labels.incidentResonances i
  · simp only [indicator_of_mem hq, R.representative_apply z q]
  · simp only [indicator_of_notMem hq, mul_zero, zero_mul]

/-- The punctured mask costs no Fourier order, and normalization costs the absolute damping. -/
theorem jetSeminorm_incidentLineSourceProfile_le (R : SlowProfile a)
    (n j : ℕ) (z : profileDomain a) :
    (labels.incidentLineSourceProfile i R).jetSeminorm n j z ≤
      |angularDamping N Λ i| * R.jetSeminorm n j z := by
  unfold incidentLineSourceProfile
  exact SlowProfile.jetSeminorm_multiplierLinearMap_le R _ _ n j z

private theorem lineForcing_source_eqOn (R : SlowProfile a) (φ : ℝ) :
    EqOn (lineForcing (labels.primitiveGenerator i) (labels.primitiveMultiplicity i) φ
      (labels.incidentLineSource i R.representative))
      (lineForcing (labels.primitiveGenerator i) (labels.primitiveMultiplicity i) φ
        (labels.incidentLineSourceProfile i R).representative)
      (Ici a ×ˢ (univ : Set ((ℝ × ℝ) × ℝ))) := by
  intro x hx
  let z : profileDomain a := ⟨(x.1, x.2.1), hx.1, mem_univ _⟩
  have he : labels.incidentLineSource i R.representative z =
      (labels.incidentLineSourceProfile i R).representative z :=
    funext fun q ↦ ((labels.incidentLineSourceProfile i R).representative_apply z q |>.trans
      (labels.incidentLineSourceProfile_apply i R z q)).symm
  change (lineForcing _ _ φ _ (z.val.1, z.val.2, x.2.2)) = _
  simp only [lineForcing, he, z]

/-- The physical source used by the incident forced Burgers wave is smooth
up to the initial time for every bundled input. -/
theorem contDiffOn_incidentLineSource (R : SlowProfile a) (φ : ℝ) :
    ContDiffOn ℝ ∞
      (lineForcing (labels.primitiveGenerator i) (labels.primitiveMultiplicity i) φ
        (labels.incidentLineSource i R.representative))
      (Ici a ×ˢ (univ : Set ((ℝ × ℝ) × ℝ))) :=
  ((labels.incidentLineSourceProfile i R).contDiffOn_lineForcing
    (labels.primitive_generator_angular_ne_zero i) (labels.primitive_multiplicity_pos i) φ).congr
    (labels.lineForcing_source_eqOn i R φ)

/-- Pointwise weighted mixed jets of the actual normalized incident forcing.
An arbitrary nonnegative weight, including the slow time and spatial distance
weight, passes through the estimate unchanged. -/
theorem weighted_mixed_jet_incidentLineSource_le (R : SlowProfile a) (φ : ℝ)
    (n j : ℕ) (z : profileDomain a) (θ : ℝ) {W : ℝ} (hW : 0 ≤ W) :
    W * ‖lineSourceMixedJet a
      (lineForcing (labels.primitiveGenerator i) (labels.primitiveMultiplicity i) φ
        (labels.incidentLineSource i R.representative)) n j z θ‖ ≤
      ((↑(labels.primitiveMultiplicity i) : ℝ)⁻¹ *
        (latticeWeight (labels.primitiveGenerator i) - 1)⁻¹) ^ j *
      (|angularDamping N Λ i| * (W * R.jetSeminorm n j z)) := by
  unfold lineSourceMixedJet
  rw [iteratedFDerivWithin_congr (s := profileDomain a) (f := fun y : ProfilePoint ↦ iteratedDeriv j
    (fun t ↦ lineForcing (labels.primitiveGenerator i) (labels.primitiveMultiplicity i) φ
      (labels.incidentLineSourceProfile i R).representative (y.1, y.2, t)) θ)
    (fun y hy ↦ congrArg (fun F : ℝ → ℝ ↦ iteratedDeriv j F θ)
      (funext fun t ↦ labels.lineForcing_source_eqOn i R φ
        (show (y.1, y.2, t) ∈ Ici a ×ˢ univ from ⟨hy.1, mem_univ _⟩))) z.property n]
  have hs := line_scale_nonneg (labels.primitiveGenerator i) (labels.primitiveMultiplicity i) j
  have h := ((labels.incidentLineSourceProfile i R).norm_lineSourceMixedJet_le
    (labels.primitive_generator_angular_ne_zero i) _ φ n j z θ).trans
    (mul_le_mul_of_nonneg_left (labels.jetSeminorm_incidentLineSourceProfile_le i R n j z) hs)
  change W * ‖lineSourceMixedJet a _ n j z θ‖ ≤ _
  exact (mul_le_mul_of_nonneg_left h hW).trans_eq (by ac_rfl)

end IncidentLabels

/-- A uniform weighted seminorm bound for bundled residuals gives a uniform
mixed source bound on the same observation region, retaining the family loss. -/
theorem uniform_weighted_mixed_jet_incidentLineSource_le
    {ι : Type*} {a L : ι → ℝ} {U : ∀ k, Set (profileDomain (a k))} {S : ι → Set (ℝ × ℝ)} {N Λ : ι → ℕ}
    (labels : ∀ k, IncidentLabels (N k) (Λ k))
    (R : ∀ k, SlowProfile (a k)) {C : ℝ} (n j b c : ℕ)
    (hR : ∀ k (z : profileDomain (a k)), z ∈ U k →
      profileSlowWeight (S k) b c z * (R k).jetSeminorm n j z ≤ C * L k)
    (k : ι) (i : AngularIndex (N k)) (φ : ℝ)
    (z : profileDomain (a k)) (hz : z ∈ U k) (θ : ℝ) :
    profileSlowWeight (S k) b c z *
      ‖lineSourceMixedJet (a k)
        (lineForcing ((labels k).primitiveGenerator i) ((labels k).primitiveMultiplicity i) φ
          ((labels k).incidentLineSource i (R k).representative)) n j z θ‖ ≤
      (((↑((labels k).primitiveMultiplicity i) : ℝ)⁻¹ *
        (latticeWeight ((labels k).primitiveGenerator i) - 1)⁻¹) ^ j *
        |angularDamping (N k) (Λ k) i|) * (C * L k) := by
  have h := (labels k).weighted_mixed_jet_incidentLineSource_le i (R k) φ n j z θ
    (zero_le_one.trans (one_le_profile_slow_weight (S k) b c z))
  rw [← mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_left (hR k z hz)
    (mul_nonneg (line_scale_nonneg _ _ _) (abs_nonneg _)))

section Joint

private abbrev lineDomain (a : ℝ) : Set (ProfilePoint × ℝ) := profileDomain a ×ˢ univ

private theorem lineDomain_uniqueDiff (a : ℝ) : UniqueDiffOn ℝ (lineDomain a) :=
  (uniqueDiffOn_profile_domain a).prod uniqueDiffOn_univ

private noncomputable abbrev angleJet (j : ℕ) (f : ProfilePoint × ℝ → ℝ) (x : ProfilePoint × ℝ) : ℝ :=
  iteratedDeriv j (fun t ↦ f (x.1, t)) x.2

private noncomputable abbrev lineDirection (a : ℝ) (v : ProfilePoint × ℝ)
    (f : ProfilePoint × ℝ → ℝ) (x : ProfilePoint × ℝ) : ℝ :=
  fderivWithin ℝ f (lineDomain a) x v

private theorem contDiffOn_lineDirection {a : ℝ} {f : ProfilePoint × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (lineDomain a)) (v : ProfilePoint × ℝ) :
    ContDiffOn ℝ ∞ (lineDirection a v f) (lineDomain a) :=
  ((contDiffOn_infty_iff_fderivWithin (lineDomain_uniqueDiff a)).mp hf).2.clm_apply contDiffOn_const

private theorem angleJet_succ {a : ℝ} {f : ProfilePoint × ℝ → ℝ} {j : ℕ}
    (hf : ContDiffOn ℝ ∞ (angleJet j f) (lineDomain a))
    {x : ProfilePoint × ℝ} (hx : x ∈ lineDomain a) :
    angleJet (j + 1) f x = lineDirection a (0, 1) (angleJet j f) x := by
  have h := ((hf.differentiableOn (by simp) x hx).hasFDerivWithinAt.comp x.2
    (hasFDerivAt_prodMk_right x.1 x.2).hasFDerivWithinAt
    (show MapsTo (fun t : ℝ ↦ (x.1, t)) univ (lineDomain a) from
      fun _ _ ↦ ⟨hx.1, mem_univ _⟩))
  change iteratedDeriv (j + 1) (fun t ↦ f (x.1, t)) x.2 = _
  rw [iteratedDeriv_succ]
  exact h.hasFDerivAt_of_univ.hasDerivAt.deriv

private theorem angleJet_zero (f : ProfilePoint × ℝ → ℝ) : angleJet 0 f = f := by
  funext x
  simp only [angleJet, iteratedDeriv_zero, Prod.eta]

private theorem contDiffOn_angleJet {a : ℝ} {f : ProfilePoint × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (lineDomain a)) (j : ℕ) :
    ContDiffOn ℝ ∞ (angleJet j f) (lineDomain a) := by
  induction j with
  | zero => simpa only [angleJet_zero] using hf
  | succ j ih =>
    exact (contDiffOn_lineDirection ih (0, 1)).congr (fun _ hx ↦ angleJet_succ ih hx)

private theorem lineDirection_comm {a : ℝ} {f : ProfilePoint × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (lineDomain a)) (u v : ProfilePoint × ℝ)
    {x : ProfilePoint × ℝ} (hx : x ∈ lineDomain a) :
    lineDirection a u (lineDirection a v f) x = lineDirection a v (lineDirection a u f) x := by
  have hs := lineDomain_uniqueDiff a
  have hcl : x ∈ closure (interior (lineDomain a)) := by
    simpa only [lineDomain, profileDomain, interior_prod_eq, interior_Ici, interior_univ,
      closure_prod_eq, closure_Ioi, closure_univ] using hx
  have hD := ((contDiffOn_infty_iff_fderivWithin hs).mp hf).2
  have he (r w : ProfilePoint × ℝ) :
      lineDirection a r (lineDirection a w f) x =
        fderivWithin ℝ (fderivWithin ℝ f (lineDomain a)) (lineDomain a) x r w := by
    let A := ContinuousLinearMap.apply ℝ ℝ w
    have hd := (hD.differentiableOn (by simp) x hx).hasFDerivWithinAt
    exact congrArg (fun B : (ProfilePoint × ℝ) →L[ℝ] ℝ ↦ B r)
      ((A.hasFDerivAt.comp_hasFDerivWithinAt x hd).fderivWithin (hs x hx))
  rw [he, he]
  exact (hf x hx).isSymmSndFDerivWithinAt (by simp) hs hcl hx u v

private theorem angleJet_lineDirection {a : ℝ} {f : ProfilePoint × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (lineDomain a)) (v : ProfilePoint × ℝ) (j : ℕ) :
    EqOn (angleJet j (lineDirection a v f))
      (lineDirection a v (angleJet j f)) (lineDomain a) := by
  induction j with
  | zero => intro x _; rw [angleJet_zero, angleJet_zero]
  | succ j ih =>
    intro x hx
    rw [angleJet_succ (contDiffOn_angleJet (contDiffOn_lineDirection hf v) j) hx]
    change fderivWithin ℝ (angleJet j (lineDirection a v f)) (lineDomain a) x (0, 1) = _
    rw [fderivWithin_congr' ih hx]
    change lineDirection a (0, 1) (lineDirection a v (angleJet j f)) x = _
    rw [lineDirection_comm (contDiffOn_angleJet hf j) _ _ hx]
    exact congrArg (fun B : (ProfilePoint × ℝ) →L[ℝ] ℝ ↦ B v)
      (fderivWithin_congr' (fun _ hy ↦ (angleJet_succ (contDiffOn_angleJet hf j) hy).symm) hx)

private theorem lineDirection_slow {a : ℝ} {f : ProfilePoint × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (lineDomain a)) {z : ProfilePoint} (hz : z ∈ profileDomain a)
    (θ : ℝ) (v : ProfilePoint) :
    lineDirection a (v, 0) f (z, θ) =
      fderivWithin ℝ (fun y ↦ f (y, θ)) (profileDomain a) z v := by
  have h := ((hf.differentiableOn (by simp) (z, θ) ⟨hz, mem_univ _⟩).hasFDerivWithinAt.comp z
    (hasFDerivAt_prodMk_left z θ).hasFDerivWithinAt
    (show MapsTo (fun y : ProfilePoint ↦ (y, θ)) (profileDomain a) (lineDomain a) from
      fun _ hy ↦ ⟨hy, mem_univ _⟩))
  exact (congrArg (fun B : ProfilePoint →L[ℝ] ℝ ↦ B v)
    (h.fderivWithin (uniqueDiffOn_profile_domain a z hz))).symm

private theorem norm_iterated_slow_direction_le {a : ℝ} {g : ProfilePoint → ℝ}
    (hg : ContDiffOn ℝ ∞ g (profileDomain a)) {z : ProfilePoint} (hz : z ∈ profileDomain a)
    (n : ℕ) (v : ProfilePoint) :
    ‖iteratedFDerivWithin ℝ n (fun y ↦ fderivWithin ℝ g (profileDomain a) y v)
      (profileDomain a) z‖ ≤ ‖iteratedFDerivWithin ℝ (n + 1) g (profileDomain a) z‖ * ‖v‖ := by
  have hs := uniqueDiffOn_profile_domain a
  have hD := ((contDiffOn_infty_iff_fderivWithin hs).mp hg).2
  rw [← norm_iteratedFDerivWithin_fderivWithin hs hz]
  apply ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro w
  rw [iteratedFDerivWithin_clm_apply_const_apply hs hD (by simp) hz]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (ContinuousMultilinearMap.le_opNorm _ _) (norm_nonneg _)

private theorem norm_mixed_lineDirection_le {a : ℝ} {f : ProfilePoint × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (lineDomain a)) {z : ProfilePoint} (hz : z ∈ profileDomain a)
    (θ : ℝ) (n j : ℕ) (v : ProfilePoint) :
    ‖iteratedFDerivWithin ℝ n (fun y ↦ angleJet j (lineDirection a (v, 0) f) (y, θ))
      (profileDomain a) z‖ ≤
    ‖iteratedFDerivWithin ℝ (n + 1) (fun y ↦ angleJet j f (y, θ))
      (profileDomain a) z‖ * ‖v‖ := by
  let g (y : ProfilePoint) := angleJet j f (y, θ)
  have hA := contDiffOn_angleJet hf j
  have hg : ContDiffOn ℝ ∞ g (profileDomain a) :=
    hA.comp (contDiff_prodMk_left θ).contDiffOn (fun _ hy ↦ ⟨hy, mem_univ _⟩)
  rw [iteratedFDerivWithin_congr
    (f := fun y ↦ fderivWithin ℝ g (profileDomain a) y v) (s := profileDomain a)
    (fun y hy ↦ (angleJet_lineDirection hf (v, 0) j ⟨hy, mem_univ _⟩).trans
      (lineDirection_slow hA hy θ v)) hz n]
  exact norm_iterated_slow_direction_le hg hz n v

private theorem norm_joint_line_le {a : ℝ} {z : ProfilePoint}
    (hz : z ∈ profileDomain a) (θ : ℝ) (m : ℕ) {f : ProfilePoint × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (lineDomain a)) {B : ℝ} (hB : 0 ≤ B)
    (hmix : ∀ n j : ℕ, n + j = m →
      ‖iteratedFDerivWithin ℝ n (fun y ↦ angleJet j f (y, θ)) (profileDomain a) z‖ ≤ B) :
    ‖iteratedFDerivWithin ℝ m f (lineDomain a) (z, θ)‖ ≤ (2 : ℝ) ^ m * B := by
  have hs := lineDomain_uniqueDiff a
  have hx : (z, θ) ∈ lineDomain a := ⟨hz, mem_univ _⟩
  induction m generalizing f B with
  | zero =>
    simpa only [norm_iteratedFDerivWithin_zero, angleJet, iteratedDeriv_zero, pow_zero, one_mul]
      using hmix 0 0 rfl
  | succ m ih =>
    have hD := ((contDiffOn_infty_iff_fderivWithin hs).mp hf).2
    rw [← norm_iteratedFDerivWithin_fderivWithin hs hx]
    have hC : 0 ≤ (2 : ℝ) ^ (m + 1) * B := mul_nonneg (pow_nonneg (by norm_num) _) hB
    apply ContinuousMultilinearMap.opNorm_le_bound hC
    intro w
    have hP : 0 ≤ ∏ i, ‖w i‖ := Finset.prod_nonneg fun i _ ↦ norm_nonneg (w i)
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC hP)
    intro v
    rw [← iteratedFDerivWithin_clm_apply_const_apply hs hD (by simp) hx]
    have hv : (v.1, 0) + v.2 • ((0, 1) : ProfilePoint × ℝ) = v := by
      simp
    have he : (fun x ↦ fderivWithin ℝ f (lineDomain a) x v) =
        fun x ↦ lineDirection a (v.1, 0) f x + v.2 • lineDirection a (0, 1) f x := by
      funext x
      conv_lhs => rw [← hv, map_add, map_smul]
    have hslow := contDiffOn_lineDirection hf (v.1, 0)
    have hangle := contDiffOn_lineDirection hf (0, 1)
    rw [he, fun_iteratedFDerivWithin_add_apply ((hslow _ hx).of_le (by simp))
      (((hangle.const_smul v.2) _ hx).of_le (by simp)) hs hx,
      show (fun x ↦ v.2 • lineDirection a (0, 1) f x) =
        v.2 • lineDirection a (0, 1) f from rfl,
      iteratedFDerivWithin_const_smul_apply ((hangle _ hx).of_le (by simp)) hs hx]
    have hSb := ih hslow (mul_nonneg hB (norm_nonneg v.1)) (fun n j hj ↦
      (norm_mixed_lineDirection_le hf hz θ n j v.1).trans
        (mul_le_mul_of_nonneg_right (hmix (n + 1) j (by omega)) (norm_nonneg _)))
    have hAb := ih hangle hB (fun n j hj ↦ by
      rw [iteratedFDerivWithin_congr (f := fun y ↦ angleJet (j + 1) f (y, θ))
        (s := profileDomain a) (fun y hy ↦
          (angleJet_lineDirection hf (0, 1) j ⟨hy, mem_univ _⟩).trans
            (angleJet_succ (contDiffOn_angleJet hf j) ⟨hy, mem_univ _⟩).symm) hz n]
      exact hmix n (j + 1) (by omega))
    simp only [add_apply, smul_apply]
    calc
      _ ≤ ((2 : ℝ) ^ m * (B * ‖v.1‖)) * ∏ i, ‖w i‖ +
          ‖v.2‖ * (((2 : ℝ) ^ m * B) * ∏ i, ‖w i‖) := by
        refine (norm_add_le _ _).trans (add_le_add
          (ContinuousMultilinearMap.le_of_opNorm_le hSb _) ?_)
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (ContinuousMultilinearMap.le_of_opNorm_le hAb _) (norm_nonneg _)
      _ = ((2 : ℝ) ^ m * B * ∏ i, ‖w i‖) * (‖v.1‖ + ‖v.2‖) := by ring
      _ ≤ ((2 : ℝ) ^ m * B * ∏ i, ‖w i‖) * (2 * ‖v‖) :=
        mul_le_mul_of_nonneg_left (by rw [two_mul]; exact add_le_add (norm_fst_le v) (norm_snd_le v))
          (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) hB) hP)
      _ = _ := by rw [pow_succ]; ring


/-- Weighted mixed jets of one total order control the joint within-jet at the
same point, also at the closed slow-time endpoint. -/
theorem weighted_joint_line_le_of_mixed {a : ℝ} {F : ℝ × (ℝ × ℝ) × ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ F (Ici a ×ˢ (univ : Set ((ℝ × ℝ) × ℝ))))
    (z : profileDomain a) (θ : ℝ) (m : ℕ) {W B : ℝ} (hW : 0 < W) (hB : 0 ≤ B)
    (hmix : ∀ n j : ℕ, n + j = m → W * ‖lineSourceMixedJet a F n j z θ‖ ≤ B) :
    W * ‖iteratedFDerivWithin ℝ m F (Ici a ×ˢ univ) (z.val.1, z.val.2, θ)‖ ≤
      (2 : ℝ) ^ m * B := by
  let A := LinearIsometryEquiv.prodAssoc ℝ ℝ (ℝ × ℝ) ℝ
  let D := Ici a ×ˢ (univ : Set ((ℝ × ℝ) × ℝ))
  have hset : A ⁻¹' D = lineDomain a := by
    ext x
    simp [A, D, lineDomain, profileDomain, LinearIsometryEquiv.coe_prodAssoc]
  have hx : A ((z : ProfilePoint), θ) ∈ D := ⟨z.property.1, mem_univ _⟩
  have hG : ContDiffOn ℝ ∞ (F ∘ A) (lineDomain a) := by
    rw [← hset]
    exact hF.comp A.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffOn
      (fun _ h ↦ h)
  have h := norm_joint_line_le z.property θ m hG (div_nonneg hB hW.le)
    (fun n j hj ↦ (le_div_iff₀' hW).2 (hmix n j hj))
  rw [← hset, A.norm_iteratedFDerivWithin_comp_right F
    ((uniqueDiffOn_Ici a).prod uniqueDiffOn_univ) hx m] at h
  change W * ‖iteratedFDerivWithin ℝ m F D (A ((z : ProfilePoint), θ))‖ ≤ _
  calc
    _ ≤ W * ((2 : ℝ) ^ m * (B / W)) := mul_le_mul_of_nonneg_left h hW.le
    _ = _ := by rw [mul_left_comm, ← mul_div_assoc, mul_div_cancel_left₀ _ hW.ne']

end Joint

open scoped BigOperators

/-- Joint jets of the incident forcing are controlled uniformly on the family
observation sets. The finite sum retains each angular gain, the exact normalizing
factor, and the scalar loss of the residual family. -/
theorem uniform_weighted_joint_jet_incidentLineSource_le
    {ι : Type*} {a L : ι → ℝ} {U : ∀ k, Set (profileDomain (a k))}
    {S : ι → Set (ℝ × ℝ)} {N Λ : ι → ℕ}
    (labels : ∀ k, IncidentLabels (N k) (Λ k))
    (R : ∀ k, SlowProfile (a k)) (C : ℕ → ℕ → ℝ) (m b c : ℕ)
    (hR : ∀ n j, n + j = m → ∀ k (z : profileDomain (a k)), z ∈ U k →
      profileSlowWeight (S k) b c z * (R k).jetSeminorm n j z ≤ C n j * L k)
    (k : ι) (i : AngularIndex (N k)) (φ : ℝ)
    (z : profileDomain (a k)) (hz : z ∈ U k) (θ : ℝ) :
    profileSlowWeight (S k) b c z *
      ‖iteratedFDerivWithin ℝ m
        (lineForcing ((labels k).primitiveGenerator i) ((labels k).primitiveMultiplicity i) φ
          ((labels k).incidentLineSource i (R k).representative))
        (Ici (a k) ×ˢ univ) (z.val.1, z.val.2, θ)‖ ≤
      ((2 : ℝ) ^ m * (∑ j ∈ Finset.range (m + 1),
        (((↑((labels k).primitiveMultiplicity i) : ℝ)⁻¹ *
          (latticeWeight ((labels k).primitiveGenerator i) - 1)⁻¹) ^ j *
          |angularDamping (N k) (Λ k) i|) * C (m - j) j)) * L k := by
  let K (j : ℕ) :=
    ((↑((labels k).primitiveMultiplicity i) : ℝ)⁻¹ *
      (latticeWeight ((labels k).primitiveGenerator i) - 1)⁻¹) ^ j *
      |angularDamping (N k) (Λ k) i|
  have hW : 0 < profileSlowWeight (S k) b c z :=
    zero_lt_one.trans_le (one_le_profile_slow_weight (S k) b c z)
  have hnonneg (j : ℕ) (hj : j ∈ Finset.range (m + 1)) :
      0 ≤ K j * (C (m - j) j * L k) :=
    mul_nonneg (mul_nonneg (line_scale_nonneg _ _ _) (abs_nonneg _))
      ((mul_nonneg hW.le ((R k).jetSeminorm_nonneg _ _ z)).trans
        (hR (m - j) j (by have := Finset.mem_range.mp hj; omega) k z hz))
  change _ ≤ ((2 : ℝ) ^ m * (∑ j ∈ Finset.range (m + 1), K j * C (m - j) j)) * L k
  rw [mul_assoc, Finset.sum_mul]
  simp only [mul_assoc]
  refine weighted_joint_line_le_of_mixed ((labels k).contDiffOn_incidentLineSource i (R k) φ)
    z θ m hW (Finset.sum_nonneg hnonneg) (fun n j hj ↦ ?_)
  have h := uniform_weighted_mixed_jet_incidentLineSource_le labels R n j b c
    (hR n j hj) k i φ z hz θ
  have hn : m - j = n := by omega
  refine h.trans ?_
  change K j * (C n j * L k) ≤ _
  rw [← hn]
  exact Finset.single_le_sum hnonneg (Finset.mem_range.mpr (by omega))

private theorem line_scale_le_one {p : WaveLattice} (hp : p.1 ≠ 0) {M : ℕ}
    (hM : 0 < M) (j : ℕ) :
    ((M : ℝ)⁻¹ * (latticeWeight p - 1)⁻¹) ^ j ≤ 1 := by
  have hcoord (x : ℤ) (hx : x ≠ 0) : (1 : ℝ) ≤ |(x : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast (show (1 : ℤ) ≤ |x| by have := abs_pos.mpr hx; omega)
  have hp₁ : 1 ≤ quadHeight p.1 := by
    unfold quadHeight
    by_cases h : p.1.1 = 0
    · have h' : p.1.2 ≠ 0 := fun hy ↦ hp (Prod.ext h hy)
      linarith only [hcoord _ h', abs_nonneg (p.1.1 : ℝ)]
    · linarith only [hcoord _ h, abs_nonneg (p.1.2 : ℝ)]
  have hp₂ : 0 ≤ quadHeight p.2 := by unfold quadHeight; positivity
  have hw : 1 ≤ latticeWeight p - 1 := by
    unfold latticeWeight
    linarith only [hp₁, hp₂]
  have hM' : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM
  have h₀ := inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) M)
  have h₁ := inv_nonneg.mpr (zero_le_one.trans hw)
  have h₂ : ((M : ℝ)⁻¹ : ℝ) ≤ 1 := by
    simpa only [inv_one] using inv_anti₀ zero_lt_one hM'
  have h₃ : (latticeWeight p - 1)⁻¹ ≤ 1 := by
    simpa only [inv_one] using inv_anti₀ zero_lt_one hw
  refine pow_le_one₀ (mul_nonneg h₀ h₁) ?_
  simpa only [mul_one] using mul_le_mul h₂ h₃ h₁ zero_le_one

namespace IncidentLabels

private theorem abs_incident_damping_le {N Λ : ℕ} (labels : IncidentLabels N Λ)
    (i : AngularIndex N) : |angularDamping N Λ i| ≤ 5 * (Λ : ℝ) ^ 2 := by
  have hN : 1 ≤ N := by
    have hP := labels.P_pos
    rw [labels.P_eq] at hP
    omega
  have hb := angular_damping_bounds hN (Λ : ℝ) i
  rw [abs_of_nonneg ((by positivity : 0 ≤ (Λ : ℝ) ^ 2 / 256).trans hb.1)]
  exact hb.2

end IncidentLabels

/-- A common bound on the residual seminorms at a fixed total order supplies the
joint source estimate on the same family observation sets. The loss depends on
the labels only through the quadratic damping scale. -/
theorem uniform_weighted_joint_jet_incidentLineSource_le_damping_scale
    {ι : Type*} {a L : ι → ℝ} {U : ∀ k, Set (profileDomain (a k))}
    {S : ι → Set (ℝ × ℝ)} {N Λ : ι → ℕ}
    (labels : ∀ k, IncidentLabels (N k) (Λ k))
    (R : ∀ k, SlowProfile (a k)) {C : ℝ} (m b c : ℕ)
    (hR : ∀ n j, n + j = m → ∀ k (z : profileDomain (a k)), z ∈ U k →
      profileSlowWeight (S k) b c z * (R k).jetSeminorm n j z ≤ C * L k)
    (k : ι) (i : AngularIndex (N k)) (φ : ℝ)
    (z : profileDomain (a k)) (hz : z ∈ U k) (θ : ℝ) :
    profileSlowWeight (S k) b c z *
      ‖iteratedFDerivWithin ℝ m
        (lineForcing ((labels k).primitiveGenerator i) ((labels k).primitiveMultiplicity i) φ
          ((labels k).incidentLineSource i (R k).representative))
        (Ici (a k) ×ˢ univ) (z.val.1, z.val.2, θ)‖ ≤
      ((2 : ℝ) ^ m * (5 * (Λ k : ℝ) ^ 2) * C) * L k := by
  have hW : 0 < profileSlowWeight (S k) b c z :=
    zero_lt_one.trans_le (one_le_profile_slow_weight (S k) b c z)
  have hCL : 0 ≤ C * L k :=
    (mul_nonneg hW.le ((R k).jetSeminorm_nonneg 0 m z)).trans
      (hR 0 m (Nat.zero_add m) k z hz)
  have hb := (labels k).abs_incident_damping_le i
  rw [mul_assoc, mul_assoc]
  refine weighted_joint_line_le_of_mixed ((labels k).contDiffOn_incidentLineSource i (R k) φ)
    z θ m hW (mul_nonneg (by positivity) hCL) ?_
  intro n j hj
  have h := uniform_weighted_mixed_jet_incidentLineSource_le labels R n j b c
    (hR n j hj) k i φ z hz θ
  have hs := line_scale_le_one ((labels k).primitive_generator_angular_ne_zero i)
    ((labels k).primitive_multiplicity_pos i) j
  exact h.trans (mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_left (abs_nonneg _) hs).trans hb) hCL)

end NLW
