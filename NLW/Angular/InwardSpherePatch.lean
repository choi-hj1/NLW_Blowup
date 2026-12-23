module

public import NLW.Angular.InwardSequence
public import NLW.Angular.InwardTraceMixed
public import NLW.Angular.PatchDerivative
public import NLW.Angular.ProfileSeminorm

import NLW.Angular.FrameSupport
import NLW.Angular.TaperJets

import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Patching a finite inward history on the sphere

The sphere is represented by unit directions. Projection is taken after
dilating by the physical radius, while the chord cutoffs use unit coordinates.
Both the axial phase and the angular translation are composed in the potential.
-/

public section

open Filter Metric Set
open scoped BigOperators ContDiff Topology Pointwise

namespace NLW

private theorem iteratedFDerivWithin_inward_tsum {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} (hs : Convex ℝ s)
    (hu : UniqueDiffOn ℝ s) {g : ι → E → ℂ} (hg : ∀ q, ContDiffOn ℝ ∞ (g q) s)
    {U : ℕ → ι → ℝ} (hU : ∀ n, Summable (U n))
    (hb : ∀ n q z, z ∈ s → ‖iteratedFDerivWithin ℝ n (g q) s z‖ ≤ U n q) :
    ContDiffOn ℝ ∞ (fun z ↦ ∑' q, g q z) s ∧
      ∀ n z, z ∈ s → iteratedFDerivWithin ℝ n (fun w ↦ ∑' q, g q w) s z =
        ∑' q, iteratedFDerivWithin ℝ n (g q) s z := by
  let P (q : ι) := ftaylorSeriesWithin ℝ (g q) s
  have hP (q : ι) : HasFTaylorSeriesUpToOn ∞ (g q) (P q) s :=
    (hg q).ftaylorSeriesWithin hu
  have habs (n : ℕ) (z : E) (hz : z ∈ s) : Summable (fun q ↦ ‖P q z n‖) :=
    (hU n).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ hb n q z hz)
  let T : E → FormalMultilinearSeries ℝ E ℂ := fun z n ↦ ∑' q, P q z n
  have hT : HasFTaylorSeriesUpToOn ∞ (fun z ↦ ∑' q, g q z) T s := by
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      let L := (continuousMultilinearCurryFin0 ℝ E ℂ).toContinuousLinearEquiv.toContinuousLinearMap
      change L (∑' q, P q z 0) = _
      rw [L.map_tsum (habs 0 z hz).of_norm]
      exact tsum_congr fun q ↦ (hP q).zero_eq z hz
    · intro n hn z hz
      let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) ↦ E) ℂ
      let L' := L.toContinuousLinearEquiv.toContinuousLinearMap
      change HasFDerivWithinAt (fun w ↦ ∑' q, P q w n) (L' (∑' q, P q z (n + 1))) s z
      rw [L'.map_tsum (habs (n + 1) z hz).of_norm]
      exact hasFDerivWithinAt_tsum_of_convex hs (hU (n + 1))
        (fun q w hw ↦ (hP q).fderivWithin n hn w hw)
        (fun q w hw ↦ (L.norm_map _).trans_le (hb (n + 1) q w hw)) (habs n) hz
    · intro n hn
      exact continuousOn_tsum (fun q ↦ (hP q).cont n hn) (hU n) (hb n)
  exact ⟨hT.contDiffOn, fun n z hz ↦ hT.eq_iteratedFDerivWithin_of_uniqueDiffOn
    (by simp) hu hz |>.symm⟩

private theorem norm_iteratedFDeriv_inward_character (n : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ n (fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I)) t‖ = 1 := by
  let f := fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I)
  have hd (s : ℝ) : HasDerivAt f (Complex.I * f s) s := by
    simpa only [f, Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul, mul_one, mul_comm] using ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt
      (x := s)).mul_const Complex.I).cexp
  have hj (k : ℕ) : iteratedDeriv k f = fun s ↦ Complex.I ^ k * f s := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      funext s
      rw [((hd s).const_mul (Complex.I ^ k)).deriv, pow_succ, mul_assoc]
  change ‖iteratedFDeriv ℝ n f t‖ = 1
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hj, Complex.norm_mul, norm_pow,
    Complex.norm_I, one_pow, one_mul]
  exact Complex.norm_exp_ofReal_mul_I t

/-- Rapid slow jets reconstruct a smooth joint Fourier profile. A Fourier phase
given by a bounded linear form costs one lattice weight per differentiation. -/
private theorem RapidProfile.contDiffOn_and_norm_iteratedFDerivWithin_reconstruct_phase_patch
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ} {K : Set (ℝ × ℝ)} {f : ProfilePoint → WaveLattice → ℂ}
    (hf : RapidProfile a K f) (L : E →L[ℝ] ProfilePoint)
    (phase : WaveLattice → E →L[ℝ] ℝ) {A : ℝ} (hA : 0 ≤ A) (hL : ‖L‖ ≤ 1)
    (hphase : ∀ q, ‖phase q‖ ≤ A * latticeWeight q)
    (hu : UniqueDiffOn ℝ (L ⁻¹' profileDomain a)) :
    let s := L ⁻¹' profileDomain a
    let g := fun z ↦ ∑' q, f (L z) q * Complex.exp (((phase q z : ℝ) : ℂ) * Complex.I)
    ContDiffOn ℝ ∞ g s ∧ ∀ n z, z ∈ s → ‖iteratedFDerivWithin ℝ n g s z‖ ≤
      ∑ i ∈ Finset.range (n + 1), ((n.choose i : ℝ) * A ^ (n - i)) *
        profileJetSeminorm a f i (n - i) (L z) := by
  intro s g
  let F (q : WaveLattice) := fun z : E ↦ f (L z) q
  let X (q : WaveLattice) := fun z : E ↦ Complex.exp (((phase q z : ℝ) : ℂ) * Complex.I)
  let T (q : WaveLattice) := fun z ↦ F q z * X q z
  have hcv : Convex ℝ s := ((convex_Ici a).prod convex_univ).linear_preimage L.toLinearMap
  have hF (q : WaveLattice) : ContDiffOn ℝ ∞ (F q) s :=
    (hf.1 q).comp L.contDiff.contDiffOn (fun _ hz ↦ hz)
  have he : ContDiff ℝ ∞ (fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I)) :=
    (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  have hX (q : WaveLattice) : ContDiff ℝ ∞ (X q) := he.comp (phase q).contDiff
  have hFle (n : ℕ) (q : WaveLattice) (z : E) (hz : z ∈ s) :
      ‖iteratedFDerivWithin ℝ n (F q) s z‖ ≤
        ‖iteratedFDerivWithin ℝ n (fun w ↦ f w q) (profileDomain a) (L z)‖ := by
    change ‖iteratedFDerivWithin ℝ n ((fun w ↦ f w q) ∘ L) (L ⁻¹' profileDomain a) z‖ ≤ _
    rw [L.iteratedFDerivWithin_comp_right (hf.1 q) (uniqueDiffOn_profile_domain a) hu
      (show L z ∈ profileDomain a from hz) (by simp)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)
  have hXle (n : ℕ) (q : WaveLattice) (z : E) (hz : z ∈ s) :
      ‖iteratedFDerivWithin ℝ n (X q) s z‖ ≤ A ^ n * latticeWeight q ^ n := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hu ((hX q).contDiffAt.of_le (by simp)) hz]
    change ‖iteratedFDeriv ℝ n ((fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) ∘ phase q) z‖ ≤ _
    rw [(phase q).iteratedFDeriv_comp_right he z (by simp)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [norm_iteratedFDeriv_inward_character, one_mul, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hphase q) n
  let B (n i : ℕ) := (n.choose i : ℝ) * A ^ (n - i)
  let V (n i : ℕ) (z : E) (q : WaveLattice) := B n i *
    (latticeWeight q ^ (n - i) *
      ‖iteratedFDerivWithin ℝ i (fun w ↦ f w q) (profileDomain a) (L z)‖)
  have hB (n i : ℕ) : 0 ≤ B n i := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hA _)
  have hT (n : ℕ) (q : WaveLattice) (z : E) (hz : z ∈ s) :
      ‖iteratedFDerivWithin ℝ n (T q) s z‖ ≤ ∑ i ∈ Finset.range (n + 1), V n i z q := by
    refine (norm_iteratedFDerivWithin_mul_le (hF q) (hX q).contDiffOn hu hz
      (n := n) (by simp)).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    calc
      _ ≤ (n.choose i : ℝ) *
            ‖iteratedFDerivWithin ℝ i (fun w ↦ f w q) (profileDomain a) (L z)‖ *
            (A ^ (n - i) * latticeWeight q ^ (n - i)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hFle i q z hz) (Nat.cast_nonneg _))
          (hXle _ q z hz) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
      _ = V n i z q := by dsimp only [V, B]; ring
  choose C hC₀ hC using fun n j ↦ hf.exists_jet_majorant n j 0 0
  let U (n : ℕ) := ∑ i ∈ Finset.range (n + 1), B n i * C i (n - i)
  obtain ⟨hg, hj⟩ := iteratedFDerivWithin_inward_tsum hcv hu
    (fun q ↦ (hF q).mul (hX q).contDiffOn)
    (fun n ↦ summable_inv_lattice_weight_pow_eight.mul_left (U n)) (by
      intro n q z hz
      refine (hT n q z hz).trans ?_
      simp only [U, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hc := hC i (n - i) (L z) hz q
      simp only [profileSlowWeight, pow_zero, mul_one] at hc
      exact (mul_le_mul_of_nonneg_left hc (hB n i)).trans_eq (by ring))
  refine ⟨hg, fun n z hz ↦ ?_⟩
  have hV (i : ℕ) : Summable (V n i z) :=
    (hf.summable_jet_seminorm i (n - i) hz).mul_left _
  have hsV : Summable (fun q ↦ ∑ i ∈ Finset.range (n + 1), V n i z q) :=
    summable_sum fun i _ ↦ hV i
  have hsT : Summable (fun q ↦ ‖iteratedFDerivWithin ℝ n (T q) s z‖) :=
    hsV.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ hT n q z hz)
  change ‖iteratedFDerivWithin ℝ n (fun w ↦ ∑' q, T q w) s z‖ ≤ _
  rw [hj n z hz]
  refine (norm_tsum_le_tsum_norm hsT).trans ((hsT.tsum_le_tsum (fun q ↦ hT n q z hz) hsV).trans_eq ?_)
  rw [Summable.tsum_finsetSum (fun i _ ↦ hV i)]
  exact Finset.sum_congr rfl fun i _ ↦ tsum_mul_left


private abbrev TracePoint := (ℝ × ℝ) × InwardTraceParameters

private noncomputable def traceSlowProjection : TracePoint →L[ℝ] ProfilePoint :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ _ _) |>.prod
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

private theorem norm_traceSlowProjection_le : ‖traceSlowProjection‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  rw [one_mul]
  change ‖(z.1.1, z.2.1)‖ ≤ ‖z‖
  exact max_le ((norm_fst_le z.1).trans (norm_fst_le z))
    ((norm_fst_le z.2).trans (norm_snd_le z))

private noncomputable def tracePhase (d : ℕ) (q : WaveLattice) : TracePoint →L[ℝ] ℝ :=
  let angles : TracePoint →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let axial : TracePoint →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)
  (q.1.1 : ℝ) • (ContinuousLinearMap.fst ℝ _ _).comp angles +
    (q.1.2 : ℝ) • (ContinuousLinearMap.snd ℝ _ _).comp angles -
    (quadValue q.2 / (d : ℝ)) • axial

private theorem norm_tracePhase_le (d : ℕ) (q : WaveLattice) :
    ‖tracePhase d q‖ ≤ 3 * latticeWeight q := by
  have hq := zero_le_one.trans (one_le_lattice_weight q)
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) hq)
  intro z
  change |(q.1.1 : ℝ) * z.2.2.1 + (q.1.2 : ℝ) * z.2.2.2 -
    (quadValue q.2 / (d : ℝ)) * z.1.2| ≤ _
  have hm := norm_lattice_char_derivative_multiplier_le d z.2.2 z.1.2 q
  simp only [latticeCharDerivativeMultiplier, Complex.norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs] at hm
  have hd : |(d : ℝ)⁻¹| ≤ 1 := by
    cases d with
    | zero => simp
    | succ d =>
      rw [abs_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos d)
  have hx : |z.1.2 / (d : ℝ)| ≤ ‖z‖ := by
    rw [div_eq_mul_inv, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hd).trans
      (by simpa only [← Real.norm_eq_abs] using (norm_snd_le z.1).trans (norm_fst_le z))
  have h₁ : |z.2.2.1| ≤ ‖z‖ := by
    simpa only [← Real.norm_eq_abs] using
      (norm_fst_le z.2.2).trans ((norm_snd_le z.2).trans (norm_snd_le z))
  have h₂ : |z.2.2.2| ≤ ‖z‖ := by
    simpa only [← Real.norm_eq_abs] using
      (norm_snd_le z.2.2).trans ((norm_snd_le z.2).trans (norm_snd_le z))
  exact hm.trans ((mul_le_mul_of_nonneg_right (add_le_add (add_le_add h₁ h₂) hx) hq).trans_eq (by ring))

private theorem traceSlowProjection_preimage (a : ℝ) :
    traceSlowProjection ⁻¹' profileDomain a =
      (Ici a ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set InwardTraceParameters) := by
  ext z
  change (a ≤ z.1.1 ∧ z.2.1 ∈ univ) ↔ (a ≤ z.1.1 ∧ z.1.2 ∈ univ) ∧ z.2 ∈ univ
  simp only [mem_univ, and_true]

/-- Reconstructing a real packet profile jointly in slow time, slow space,
axial phase and torus angles costs at most the displayed binomial sum of
slow and frequency seminorms. The estimate holds up to the start as a
within-derivative estimate. -/
private theorem RapidProfile.contDiffOn_and_norm_iteratedFDerivWithin_inward_reconstruct_patch
    {a : ℝ} {K : Set (ℝ × ℝ)} {f : ProfilePoint → WaveLattice → ℂ}
    (hf : RapidProfile a K f) (d : ℕ) :
    let s := (Ici a ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set InwardTraceParameters)
    let g := fun z : (ℝ × ℝ) × InwardTraceParameters ↦
      (latticeReconstruct d (f (z.1.1, z.2.1)) z.2.2 z.1.2).re
    ContDiffOn ℝ ∞ g s ∧ ∀ n z, z ∈ s → ‖iteratedFDerivWithin ℝ n g s z‖ ≤
      ∑ i ∈ Finset.range (n + 1), ((n.choose i : ℝ) * 3 ^ (n - i)) *
        profileJetSeminorm a f i (n - i) (z.1.1, z.2.1) := by
  intro s g
  have hu : UniqueDiffOn ℝ s := ((uniqueDiffOn_Ici a).prod uniqueDiffOn_univ).prod uniqueDiffOn_univ
  have hpre : traceSlowProjection ⁻¹' profileDomain a = s := traceSlowProjection_preimage a
  obtain ⟨hsm, hjet⟩ := hf.contDiffOn_and_norm_iteratedFDerivWithin_reconstruct_phase_patch
    traceSlowProjection (tracePhase d) (by norm_num) norm_traceSlowProjection_le
    (norm_tracePhase_le d) (hpre.symm ▸ hu)
  rw [hpre] at hsm hjet
  refine ⟨Complex.reCLM.contDiff.comp_contDiffOn hsm, fun n z hz ↦ ?_⟩
  refine (Complex.reCLM.norm_iteratedFDerivWithin_comp_left (hsm z hz) hu hz (by simp)).trans ?_
  have hre : ‖Complex.reCLM‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [one_mul]
    exact Complex.abs_re_le_norm v
  exact (mul_le_of_le_one_left (norm_nonneg _) hre).trans (hjet n z hz)



private theorem SlowProfile.rapid_representative_of_weighted_jets {a : ℝ} (F : SlowProfile a)
    (K : Set (ℝ × ℝ))
    (hF : ∀ n j b c, ∃ C : ℝ, ∀ z : profileDomain a,
      profileSlowWeight K b c z * F.jetSeminorm n j z ≤ C) :
    RapidProfile a K F.representative := by
  refine ⟨F.locallyRapid_representative.contDiffOn, fun n j b c ↦ ?_⟩
  obtain ⟨C, hC⟩ := hF n j b c
  refine ⟨C, fun z hz q ↦ ?_⟩
  let x : profileDomain a := ⟨z, hz⟩
  have hm := (F.summable_jetSeminorm n j x).le_tsum q
    (fun l _ ↦ mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_lattice_weight l)) _)
      (norm_nonneg _))
  calc
    _ = profileSlowWeight K b c x * (latticeWeight q ^ j *
        ‖iteratedFDerivWithin ℝ n (fun y ↦ F.representative y q) (profileDomain a) x‖) := by ring
    _ ≤ profileSlowWeight K b c x * F.jetSeminorm n j x :=
      mul_le_mul_of_nonneg_left hm (zero_le_one.trans (one_le_profile_slow_weight K b c x))
    _ ≤ C := hC x


/-- Physical radial coordinate, ambient unit-scale position, and torus angles. -/
abbrev InwardSpherePoint := ℝ × (Space × (ℝ × ℝ))

/-- The closed radial half-space used for one-sided jets of the inward graph. -/
def inwardSphereDomain (a : ℝ) : Set InwardSpherePoint :=
  Ici a ×ˢ univ

/-- The half-space has unique differentials, including at the initial time. -/
theorem uniqueDiffOn_inwardSphereDomain (a : ℝ) :
    UniqueDiffOn ℝ (inwardSphereDomain a) :=
  (uniqueDiffOn_Ici a).prod uniqueDiffOn_univ

/-- Independent radial and axial variables, planar position, and two angles. -/
abbrev SphereTracePoint := (ℝ × ℝ) × InwardTraceParameters

private noncomputable def spherePositionProjection :
    InwardSpherePoint →L[ℝ] Space :=
  (ContinuousLinearMap.fst ℝ Space (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ _)

private noncomputable def spherePlanarProjection (p : UnitSphere) :
    Space →L[ℝ] ℝ × ℝ :=
  ((PiLp.proj (𝕜 := ℝ) 2 (β := fun _ : Fin 3 ↦ ℝ) 0).prod
    (PiLp.proj (𝕜 := ℝ) 2 (β := fun _ : Fin 3 ↦ ℝ) 1)).comp
    (sphereFrame p).toContinuousLinearEquiv.toContinuousLinearMap

/-- The linear part of the change from physical coordinates to independent
trace coordinates. The constant shift is `-1/ε` in the axial coordinate. -/
noncomputable def inwardSpherePhaseLinear (p : UnitSphere) (J ρ ε : ℝ) :
    InwardSpherePoint →L[ℝ] SphereTracePoint :=
  let t : InwardSpherePoint →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ _
  let y := J • (spherePlanarProjection p).comp spherePositionProjection
  let θ : InwardSpherePoint →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.snd ℝ Space (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ _)
  (t.prod (ε⁻¹ • t)).prod (y.prod (θ + ρ • y))

private theorem spherePhaseLinear_apply (p : UnitSphere) (J ρ ε : ℝ) (z : InwardSpherePoint) :
    inwardSpherePhaseLinear p J ρ ε z =
      ((z.1, ε⁻¹ * z.1), frameProjection p (J • z.2.1),
        z.2.2 + ρ • frameProjection p (J • z.2.1)) := by
  have hy : frameProjection p (J • z.2.1) = J • frameProjection p z.2.1 := by
    simp only [frameProjection, map_smul, PiLp.smul_apply, Prod.smul_mk]
  rw [hy]
  rfl

/-- A chart-independent bound for the operator norm of the physical phase map. -/
@[expose] noncomputable def inwardSpherePhaseCost (J ρ ε : ℝ) : ℝ :=
  max (max 1 |ε⁻¹|) (max |J| (1 + |ρ| * |J|))

private theorem inwardSpherePhaseCost_nonneg (J ρ ε : ℝ) :
    0 ≤ inwardSpherePhaseCost J ρ ε :=
  zero_le_one.trans ((le_max_left 1 |ε⁻¹|).trans (le_max_left _ _))

/-- The affine phase map has a chart-independent bound in the ambient norm.
The factor of `J` comes from converting the input to a physical position. -/
theorem norm_inwardSpherePhaseLinear_le (p : UnitSphere) (J ρ ε : ℝ) :
    ‖inwardSpherePhaseLinear p J ρ ε‖ ≤ inwardSpherePhaseCost J ρ ε := by
  let B := inwardSpherePhaseCost J ρ ε
  apply ContinuousLinearMap.opNorm_le_bound _ (inwardSpherePhaseCost_nonneg J ρ ε)
  intro z
  have ht := norm_fst_le z
  have hv := (norm_fst_le z.2).trans (norm_snd_le z)
  have hθ := (norm_snd_le z.2).trans (norm_snd_le z)
  have hy : ‖frameProjection p (J • z.2.1)‖ ≤ |J| * ‖z‖ := by
    have hp := (lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_frameProjection p))
      (J • z.2.1) 0
    have hzero : frameProjection p 0 = 0 := by simp [frameProjection]
    rw [hzero, dist_zero_right, dist_zero_right, NNReal.coe_one, one_mul, norm_smul,
      Real.norm_eq_abs] at hp
    exact hp.trans (mul_le_mul_of_nonneg_left hv (abs_nonneg _))
  rw [spherePhaseLinear_apply]
  change max (max ‖z.1‖ ‖ε⁻¹ * z.1‖)
    (max ‖frameProjection p (J • z.2.1)‖
      ‖z.2.2 + ρ • frameProjection p (J • z.2.1)‖) ≤ B * ‖z‖
  apply max_le
  · apply max_le
    · have hB : 1 ≤ B := (le_max_left 1 |ε⁻¹|).trans (le_max_left _ _)
      exact ht.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hB (norm_nonneg z))
    · rw [norm_mul, Real.norm_eq_abs ε⁻¹]
      exact (mul_le_mul_of_nonneg_left ht (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_right ((le_max_right 1 |ε⁻¹|).trans (le_max_left _ _))
          (norm_nonneg z))
  · refine max_le (hy.trans (mul_le_mul_of_nonneg_right
      ((le_max_left |J| (1 + |ρ| * |J|)).trans (le_max_right _ _)) (norm_nonneg z))) ?_
    calc
      _ ≤ ‖z.2.2‖ + ‖ρ • frameProjection p (J • z.2.1)‖ := norm_add_le _ _
      _ ≤ ‖z‖ + |ρ| * (|J| * ‖z‖) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add hθ (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
      _ = (1 + |ρ| * |J|) * ‖z‖ := by ring
      _ ≤ B * ‖z‖ := mul_le_mul_of_nonneg_right
        ((le_max_right |J| (1 + |ρ| * |J|)).trans (le_max_right _ _)) (norm_nonneg z)

private theorem norm_spherePositionProjection_le : ‖spherePositionProjection‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  rw [one_mul]
  exact (norm_fst_le z.2).trans (norm_snd_le z)

/-- The mixed ambient jets of a chord cutoff have the same order-dependent
bound as its spatial jets. Contact with the initial time introduces no loss. -/
theorem exists_bound_iteratedFDerivWithin_inwardSphereCutoff (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {N Λ : ℕ} {a aStar J D d : ℝ}
      (P : InwardPacketData N Λ aStar J D d), 0 < D →
      ∀ (k : Fin P.count) (i : ℕ), i ≤ n →
      ∀ z ∈ inwardSphereDomain a,
        ‖iteratedFDerivWithin ℝ i (fun w : InwardSpherePoint ↦
          radialCutoff P.taper_pos P.taper_lt (w.2.1 - (P.centers k : Space)))
          (inwardSphereDomain a) z‖ ≤ C * (J / D) ^ i := by
  obtain ⟨C, hC, h⟩ := exists_bound_iteratedFDeriv_radialCutoff_three_four n
  refine ⟨C, hC, ?_⟩
  intro N Λ a aStar J D d P hD k i hi z hz
  let g := fun v : Space ↦ radialCutoff P.taper_pos P.taper_lt (v - (P.centers k : Space))
  have hg : ContDiff ℝ ∞ g := (contDiff_radialCutoff _ _).comp (contDiff_id.sub contDiff_const)
  let L := spherePositionProjection
  change ‖iteratedFDerivWithin ℝ i (g ∘ L) (inwardSphereDomain a) z‖ ≤ _
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_inwardSphereDomain a)
    ((hg.comp L.contDiff).contDiffAt.of_le (by simp)) hz,
    L.iteratedFDeriv_comp_right hg z (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) norm_spherePositionProjection_le)).trans
      (h (zero_lt_one.trans_le P.radius_ge_one) hD _ _ _ i hi _)

private def sphereTraceDomain (a : ℝ) : Set SphereTracePoint :=
  (Ici a ×ˢ (univ : Set ℝ)) ×ˢ univ

private theorem uniqueDiffOn_sphereTraceDomain (a : ℝ) :
    UniqueDiffOn ℝ (sphereTraceDomain a) :=
  ((uniqueDiffOn_Ici a).prod uniqueDiffOn_univ).prod uniqueDiffOn_univ

private noncomputable def spherePhaseShift (ε : ℝ) : SphereTracePoint :=
  ((0, -ε⁻¹), 0)

private theorem sphereTraceDomain_vadd (a ε : ℝ) :
    spherePhaseShift ε +ᵥ sphereTraceDomain a = sphereTraceDomain a := by
  ext w
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨by simpa [spherePhaseShift] using hu.1.1, mem_univ _⟩, mem_univ _⟩
  · intro hw
    refine ⟨w - spherePhaseShift ε, ⟨⟨?_, mem_univ _⟩, mem_univ _⟩, ?_⟩
    · simpa [spherePhaseShift] using hw.1.1
    · change spherePhaseShift ε + (w - spherePhaseShift ε) = w
      simp [sub_eq_add_neg, add_left_comm]

private theorem spherePhaseLinear_preimage (p : UnitSphere) (a J ρ ε : ℝ) :
    inwardSpherePhaseLinear p J ρ ε ⁻¹' sphereTraceDomain a = inwardSphereDomain a := by
  ext z
  rw [mem_preimage, spherePhaseLinear_apply]
  simp [sphereTraceDomain, inwardSphereDomain]

/-- Reconstruction of one fast coefficient after composing both physical phases. -/
@[expose] noncomputable def inwardSphereFastCoefficient (f : SlowProfile a)
    (d₀ : ℕ) (p : UnitSphere) (J ρ ε : ℝ) (z : InwardSpherePoint) : ℝ :=
  let y := frameProjection p (J • z.2.1)
  (latticeReconstruct d₀ (f.representative (z.1, y)) (z.2.2 + ρ • y)
    ((z.1 - 1) / ε)).re

/-- The actual composed coefficient is smooth up to the initial time. Its mixed
jet costs one power of the physical phase map per differentiation, beyond the
lattice-weighted seminorms of the independent profile. -/
theorem contDiffOn_and_norm_iteratedFDerivWithin_inwardSphereFastCoefficient
    {a : ℝ} (f : SlowProfile a) {K : Set (ℝ × ℝ)}
    (hf : RapidProfile a K f.representative) (d₀ : ℕ) (p : UnitSphere) (J ρ ε : ℝ) :
    ContDiffOn ℝ ∞ (inwardSphereFastCoefficient f d₀ p J ρ ε) (inwardSphereDomain a) ∧
      ∀ n z, z ∈ inwardSphereDomain a →
        ‖iteratedFDerivWithin ℝ n (inwardSphereFastCoefficient f d₀ p J ρ ε)
          (inwardSphereDomain a) z‖ ≤
          ‖inwardSpherePhaseLinear p J ρ ε‖ ^ n *
          ∑ i ∈ Finset.range (n + 1), ((n.choose i : ℝ) * 3 ^ (n - i)) *
            profileJetSeminorm a f.representative i (n - i) (z.1, frameProjection p (J • z.2.1)) := by
  let G : SphereTracePoint → ℝ := fun w ↦
    (latticeReconstruct d₀ (f.representative (w.1.1, w.2.1)) w.2.2 w.1.2).re
  let L := inwardSpherePhaseLinear p J ρ ε
  let c := spherePhaseShift ε
  let t := sphereTraceDomain a
  have hpre : L ⁻¹' t = inwardSphereDomain a := spherePhaseLinear_preimage p a J ρ ε
  obtain ⟨hG, hjet⟩ := hf.contDiffOn_and_norm_iteratedFDerivWithin_inward_reconstruct_patch d₀
  change ContDiffOn ℝ ∞ G t at hG
  have hc : c +ᵥ t = t := sphereTraceDomain_vadd a ε
  have hshift : MapsTo (fun w : SphereTracePoint ↦ w + c) t t := by
    intro w hw
    exact ⟨⟨by simpa [c, spherePhaseShift] using hw.1.1, mem_univ _⟩, mem_univ _⟩
  have hg : ContDiffOn ℝ ∞ (fun w ↦ G (w + c)) t :=
    hG.comp (contDiff_id.add contDiff_const).contDiffOn hshift
  have heq : inwardSphereFastCoefficient f d₀ p J ρ ε = (fun w ↦ G (w + c)) ∘ L := by
    funext z
    simp only [inwardSphereFastCoefficient, Function.comp_apply, L, spherePhaseLinear_apply,
      G, c, spherePhaseShift, Prod.fst_add, Prod.snd_add, add_zero, div_eq_mul_inv,
      ← sub_eq_add_neg]
    rw [sub_mul, one_mul, mul_comm z.1 ε⁻¹]
  rw [heq, ← hpre]
  refine ⟨hg.comp_continuousLinearMap L, fun n z hz ↦ ?_⟩
  have hu := uniqueDiffOn_sphereTraceDomain a
  rw [L.iteratedFDerivWithin_comp_right hg hu (hpre.symm ▸ uniqueDiffOn_inwardSphereDomain a)
    (show L z ∈ t from hz) (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm,
    iteratedFDerivWithin_comp_add_right n c (L z)]
  rw [hc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (norm_nonneg _) _)
  have h := hjet n (L z + c) (hshift hz)
  simpa only [G, t, sphereTraceDomain, L, spherePhaseLinear_apply, c, spherePhaseShift,
    Prod.fst_add, Prod.snd_add, Prod.fst_zero, add_zero] using h

namespace InwardSequenceStage

variable {a aStar J D d : ℝ} {N Λ : ℕ}
variable (P : InwardPacketData N Λ aStar J D d)
variable (S : InwardSequenceStage a (fun _ : Unit ↦ P.count))

/-- The global slow correction, with the original potential powers of epsilon. -/
@[expose] noncomputable def sphereSlow (r : ℕ) (ε : ℝ) (z : InwardSpherePoint) : ℝ :=
  ∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) * (S.slow () j).value (z.1, z.2.1)

/-- The chartwise fast sum, including the stage's partial top coefficient.
Its angular shift uses the spatial frequency matrix `(Λ / A.P) I`. -/
@[expose] noncomputable def sphereChartFast (A : IncidentLabels N Λ) (r : ℕ) (ε : ℝ)
    (k : Fin P.count) (z : InwardSpherePoint) : ℝ :=
  let y := frameProjection (P.centers k) (J • z.2.1)
  let θ := z.2.2 + ((Λ : ℝ) / (A.P : ℝ) / ε) • y
  ∑ j ∈ Finset.range (r + 3), ε ^ (j + 2) *
    (latticeReconstruct A.d ((S.fast () k j).representative (z.1, y)) θ
      ((z.1 - 1) / ε)).re

/-- The contribution of a single chart after the physical `3D`–`4D` chord taper. -/
@[expose] noncomputable def sphereTaperedFast (A : IncidentLabels N Λ) (r : ℕ) (ε : ℝ)
    (k : Fin P.count) (z : InwardSpherePoint) : ℝ :=
  radialCutoff P.taper_pos P.taper_lt (z.2.1 - (P.centers k : Space)) *
    S.sphereChartFast P A r ε k z

/-- The patched correction. The slow coefficients are evaluated globally, and
only the fast coefficients are multiplied by chart cutoffs. -/
@[expose] noncomputable def sphereCorrection (A : IncidentLabels N Λ) (r : ℕ) (ε : ℝ)
    (z : InwardSpherePoint) : ℝ :=
  S.sphereSlow P r ε z + ∑ k, S.sphereTaperedFast P A r ε k z

private theorem sphere_taper_eq_zero (A : IncidentLabels N Λ) (r : ℕ) (ε : ℝ)
    (k : Fin P.count) (z : InwardSpherePoint)
    (hz : 4 * D / J ≤ dist z.2.1 (P.centers k : Space)) :
    S.sphereTaperedFast P A r ε k z = 0 := by
  rw [dist_eq_norm] at hz
  rw [sphereTaperedFast, radialCutoff_eq_zero _ _ hz, zero_mul]

private theorem sphere_taper_closedBalls_disjoint {i k : Fin P.count} (hik : i ≠ k) :
    Disjoint (closedBall (P.centers i : Space) (4 * D / J))
      (closedBall (P.centers k : Space) (4 * D / J)) := by
  have hδ : 0 < D / J := by linarith only [P.taper_pos, mul_div_assoc (3 : ℝ) D J]
  have hs := P.geometry.outer_separated hik
  apply closedBall_disjoint_closedBall
  change 4 * D / J + 4 * D / J < dist (P.centers i) (P.centers k)
  linarith only [hs, hδ, mul_div_assoc (4 : ℝ) D J]

/-- On the closed chord core, the patched value is the global slow sum plus
the fast reconstruction of that chart. -/
theorem sphereCorrection_eq_add_chartFast (A : IncidentLabels N Λ) (r : ℕ) (ε : ℝ)
    (i : Fin P.count) (z : InwardSpherePoint)
    (hz : dist z.2.1 (P.centers i : Space) ≤ 3 * D / J) :
    S.sphereCorrection P A r ε z = S.sphereSlow P r ε z + S.sphereChartFast P A r ε i z := by
  rw [sphereCorrection]
  congr 1
  rw [Finset.sum_eq_single i]
  · rw [dist_eq_norm] at hz
    rw [sphereTaperedFast, radialCutoff_eq_one _ _ hz, one_mul]
  · intro k _ hki
    apply S.sphere_taper_eq_zero P
    by_contra! h
    exact Set.disjoint_left.mp (sphere_taper_closedBalls_disjoint P hki.symm)
      (mem_closedBall.mpr (hz.trans P.taper_lt.le)) (mem_closedBall.mpr h.le)
  · simp

/-- Off all open outer balls, the patched value is the global slow sum. -/
theorem sphereCorrection_eq_sphereSlow (A : IncidentLabels N Λ) (r : ℕ) (ε : ℝ)
    (z : InwardSpherePoint) (hz : ∀ k, 4 * D / J ≤ dist z.2.1 (P.centers k : Space)) :
    S.sphereCorrection P A r ε z = S.sphereSlow P r ε z := by
  rw [sphereCorrection, Finset.sum_eq_zero (fun k _ ↦ S.sphere_taper_eq_zero P A r ε k z (hz k)),
    add_zero]

private theorem eventually_sphere_spatial_mem {U : Set Space} (hU : IsOpen U)
    {z : InwardSpherePoint} (hz : z.2.1 ∈ U) :
    ∀ᶠ w in 𝓝 z, w.2.1 ∈ U :=
  (continuous_fst.comp continuous_snd).continuousAt (hU.mem_nhds hz)

/-- The patch and its core formula have the same ambient germ. This also
allows pullback through smooth chart maps before differentiating. -/
theorem sphereCorrection_eventuallyEq_add_chartFast (A : IncidentLabels N Λ)
    (r : ℕ) (ε : ℝ) (i : Fin P.count) (z : InwardSpherePoint)
    (hz : dist z.2.1 (P.centers i : Space) < 3 * D / J) :
    S.sphereCorrection P A r ε =ᶠ[𝓝 z]
      (fun w ↦ S.sphereSlow P r ε w + S.sphereChartFast P A r ε i w) := by
  filter_upwards [eventually_sphere_spatial_mem isOpen_ball (mem_ball.mpr hz)] with w hw
  exact S.sphereCorrection_eq_add_chartFast P A r ε i w (mem_ball.mp hw).le

/-- Off the closed outer balls the global slow sum agrees with the patch as a germ. -/
theorem sphereCorrection_eventuallyEq_sphereSlow (A : IncidentLabels N Λ)
    (r : ℕ) (ε : ℝ) (z : InwardSpherePoint)
    (hz : ∀ k, 4 * D / J < dist z.2.1 (P.centers k : Space)) :
    S.sphereCorrection P A r ε =ᶠ[𝓝 z] S.sphereSlow P r ε := by
  have h : ∀ k : Fin P.count, ∀ᶠ w in 𝓝 z, w.2.1 ∉
      closedBall (P.centers k : Space) (4 * D / J) := fun k ↦
    eventually_sphere_spatial_mem isClosed_closedBall.isOpen_compl (not_le.mpr (hz k))
  filter_upwards [Filter.eventually_all.mpr h] with w hw
  exact S.sphereCorrection_eq_sphereSlow P A r ε w
    (fun k ↦ (not_le.mp (hw k)).le)

/-- Every mixed jet of a chart pullback agrees with the chart reconstruction on
the open core, with within-jets at the physical start. -/
theorem iteratedFDerivWithin_sphereCorrection_core
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : IncidentLabels N Λ) (r : ℕ) (ε : ℝ) (i : Fin P.count)
    {f : E → InwardSpherePoint} {x : E} (hf : ContinuousAt f x)
    (hx : dist (f x).2.1 (P.centers i : Space) < 3 * D / J)
    (s : Set E) (n : ℕ) :
    iteratedFDerivWithin ℝ n (S.sphereCorrection P A r ε ∘ f) s x =
      iteratedFDerivWithin ℝ n
        ((fun w ↦ S.sphereSlow P r ε w + S.sphereChartFast P A r ε i w) ∘ f) s x := by
  have h := S.sphereCorrection_eventuallyEq_add_chartFast P A r ε i (f x) hx
  exact ((h.comp_tendsto hf).filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq
    h.eq_of_nhds n

/-- Every mixed jet outside the closed supports agrees with that of the slow
sum, also for pullbacks and one-sided differentiation. -/
theorem iteratedFDerivWithin_sphereCorrection_exterior
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : IncidentLabels N Λ) (r : ℕ) (ε : ℝ)
    {f : E → InwardSpherePoint} {x : E} (hf : ContinuousAt f x)
    (hx : ∀ k, 4 * D / J < dist (f x).2.1 (P.centers k : Space))
    (s : Set E) (n : ℕ) :
    iteratedFDerivWithin ℝ n (S.sphereCorrection P A r ε ∘ f) s x =
      iteratedFDerivWithin ℝ n (S.sphereSlow P r ε ∘ f) s x := by
  have h := S.sphereCorrection_eventuallyEq_sphereSlow P A r ε (f x) hx
  exact ((h.comp_tendsto hf).filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq
    h.eq_of_nhds n

/-- Any chart whose closed outer ball contains the point is the only chart
that can contribute to the germ there. The identity includes the taper annulus. -/
theorem sphereCorrection_eventuallyEq_add_taperedFast (A : IncidentLabels N Λ)
    (r : ℕ) (ε : ℝ) (i : Fin P.count) (z : InwardSpherePoint)
    (hz : dist z.2.1 (P.centers i : Space) ≤ 4 * D / J) :
    S.sphereCorrection P A r ε =ᶠ[𝓝 z]
      (fun w ↦ S.sphereSlow P r ε w + S.sphereTaperedFast P A r ε i w) := by
  have he (k : Fin P.count) :
      ∀ᶠ w in 𝓝 z, k ≠ i → 4 * D / J ≤ dist w.2.1 (P.centers k : Space) := by
    by_cases hk : k = i
    · exact Filter.Eventually.of_forall (fun _ hn ↦ (hn hk).elim)
    · have hnot : z.2.1 ∉ closedBall (P.centers k : Space) (4 * D / J) :=
        fun h ↦ Set.disjoint_left.mp (sphere_taper_closedBalls_disjoint P (Ne.symm hk))
          (mem_closedBall.mpr hz) h
      filter_upwards [eventually_sphere_spatial_mem isClosed_closedBall.isOpen_compl hnot]
        with w hw _
      exact (not_le.mp hw).le
  filter_upwards [Filter.eventually_all.mpr he] with w hw
  rw [sphereCorrection]
  congr 1
  exact Finset.sum_eq_single i
    (fun k _ hk ↦ S.sphere_taper_eq_zero P A r ε k w (hw k hk)) (by simp)

/-- The patched potential is periodic in the first torus coordinate. -/
theorem sphereCorrection_periodic_fst (A : IncidentLabels N Λ) (r : ℕ) (ε t : ℝ)
    (v : Space) (θ₂ : ℝ) :
    Function.Periodic (fun θ₁ ↦ S.sphereCorrection P A r ε (t, v, (θ₁, θ₂)))
      (2 * Real.pi) := by
  intro θ₁
  unfold sphereCorrection
  apply congrArg (fun f : ℝ ↦ S.sphereSlow P r ε (t, v, (0, 0)) + f)
  apply Finset.sum_congr rfl
  intro k _
  unfold sphereTaperedFast
  apply congrArg (fun f : ℝ ↦ radialCutoff P.taper_pos P.taper_lt (v - (P.centers k : Space)) * f)
  unfold sphereChartFast
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (fun f : ℂ ↦ ε ^ (j + 2) * f.re)
  unfold latticeReconstruct latticeSeries
  apply tsum_congr
  intro q
  congr 1
  let u := ((Λ : ℝ) / (A.P : ℝ) / ε) • frameProjection (P.centers k) (J • v)
  change latticeChar A.d (θ₁ + 2 * Real.pi + u.1, θ₂ + u.2) ((t - 1) / ε) q =
    latticeChar A.d (θ₁ + u.1, θ₂ + u.2) ((t - 1) / ε) q
  rw [add_right_comm θ₁ (2 * Real.pi)]
  apply lattice_char_periodic_fst

/-- The patched potential is periodic in the second torus coordinate. -/
theorem sphereCorrection_periodic_snd (A : IncidentLabels N Λ) (r : ℕ) (ε t : ℝ)
    (v : Space) (θ₁ : ℝ) :
    Function.Periodic (fun θ₂ ↦ S.sphereCorrection P A r ε (t, v, (θ₁, θ₂)))
      (2 * Real.pi) := by
  intro θ₂
  unfold sphereCorrection
  apply congrArg (fun f : ℝ ↦ S.sphereSlow P r ε (t, v, (0, 0)) + f)
  apply Finset.sum_congr rfl
  intro k _
  unfold sphereTaperedFast
  apply congrArg (fun f : ℝ ↦ radialCutoff P.taper_pos P.taper_lt (v - (P.centers k : Space)) * f)
  unfold sphereChartFast
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (fun f : ℂ ↦ ε ^ (j + 2) * f.re)
  unfold latticeReconstruct latticeSeries
  apply tsum_congr
  intro q
  congr 1
  let u := ((Λ : ℝ) / (A.P : ℝ) / ε) • frameProjection (P.centers k) (J • v)
  change latticeChar A.d (θ₁ + u.1, θ₂ + 2 * Real.pi + u.2) ((t - 1) / ε) q =
    latticeChar A.d (θ₁ + u.1, θ₂ + u.2) ((t - 1) / ε) q
  rw [add_right_comm θ₂ (2 * Real.pi)]
  apply lattice_char_periodic_snd

/-- The stage's weighted coefficient bounds imply rapid representatives at every
retained fast order, including its partially completed top coefficient. -/
theorem Bounds.rapid_sphere_fast {D₁ : ℝ} {A : IncidentLabels N Λ}
    {p : ∀ (_ : Unit) k, InitialProfile a A (P.envelope k)} {r : ℕ}
    (h : Bounds (fun _ : Unit ↦ P) (fun _ ↦ D₁) A p r S)
    (ha : 0 ≤ a) (k : Fin P.count) {j : ℕ} (hj : j ≤ r + 2) :
    RapidProfile a univ (S.fast () k j).representative := by
  apply SlowProfile.rapid_representative_of_weighted_jets
  intro n w b c
  obtain ⟨C, _, hC⟩ := h.fast_jets n w b
  refine ⟨C * D₁ ^ (8 * j), fun z ↦ ?_⟩
  have hz : 0 ≤ z.val.1 := ha.trans z.property.1
  have hw : 0 < (1 + z.val.1) ^ b := pow_pos (by positivity) _
  rw [profileSlowWeight, abs_of_nonneg hz, Metric.infDist_zero_of_mem (mem_univ z.val.2), add_zero, one_pow, mul_one,
    mul_comm]
  exact (le_div_iff₀ hw).mp (hC () k j hj n le_rfl w le_rfl z)

/-- Every retained slow term is jointly smooth on the closed slab. -/
theorem contDiffOn_sphereSlow (r : ℕ) (ε : ℝ) :
    ContDiffOn ℝ ∞ (S.sphereSlow P r ε) (inwardSphereDomain a) := by
  apply ContDiffOn.sum
  intro j _
  apply contDiffOn_const.mul
  exact (S.slow () j).smooth.comp (contDiff_fst.prodMk
    (contDiff_fst.comp contDiff_snd)).contDiffOn (fun _ hz ↦ ⟨hz.1, mem_univ _⟩)

/-- The uncut fast sum is jointly smooth in the physical radius, position and
torus angles, with one-sided jets at the same start as the history. -/
theorem contDiffOn_sphereChartFast (A : IncidentLabels N Λ) (r : ℕ) (ε : ℝ)
    (k : Fin P.count)
    (hF : ∀ j ≤ r + 2, RapidProfile a univ (S.fast () k j).representative) :
    ContDiffOn ℝ ∞ (S.sphereChartFast P A r ε k) (inwardSphereDomain a) := by
  apply ContDiffOn.sum
  intro j hj
  apply contDiffOn_const.mul
  exact (contDiffOn_and_norm_iteratedFDerivWithin_inwardSphereFastCoefficient
    (S.fast () k j) (hF j (Finset.mem_range_succ_iff.mp hj)) A.d
    (P.centers k) J ((Λ : ℝ) / A.P / ε) ε).1

private theorem contDiff_sphereCutoff (k : Fin P.count) :
    ContDiff ℝ ∞ (fun z : InwardSpherePoint ↦
      radialCutoff P.taper_pos P.taper_lt (z.2.1 - (P.centers k : Space))) :=
  (contDiff_radialCutoff _ _).comp ((contDiff_fst.comp contDiff_snd).sub contDiff_const)

/-- The tapered chart sum is jointly smooth up to the physical start. -/
theorem contDiffOn_sphereTaperedFast (A : IncidentLabels N Λ) (r : ℕ) (ε : ℝ)
    (k : Fin P.count)
    (hF : ∀ j ≤ r + 2, RapidProfile a univ (S.fast () k j).representative) :
    ContDiffOn ℝ ∞ (S.sphereTaperedFast P A r ε k) (inwardSphereDomain a) :=
  (contDiff_sphereCutoff P k).contDiffOn.mul (S.contDiffOn_sphereChartFast P A r ε k hF)

/-- The actual correction of a bounded singleton stage is jointly smooth all
the way to its own initial radial endpoint. -/
theorem Bounds.contDiffOn_sphereCorrection {D₁ : ℝ} {A : IncidentLabels N Λ}
    {p : ∀ (_ : Unit) k, InitialProfile a A (P.envelope k)} {r : ℕ}
    (h : Bounds (fun _ : Unit ↦ P) (fun _ ↦ D₁) A p r S) (ha : 0 ≤ a) (ε : ℝ) :
    ContDiffOn ℝ ∞ (S.sphereCorrection P A r ε) (inwardSphereDomain a) :=
  (S.contDiffOn_sphereSlow P r ε).add
    (ContDiffOn.sum fun k _ ↦ S.contDiffOn_sphereTaperedFast P A r ε k
      (fun _ hj ↦ h.rapid_sphere_fast P S ha k hj))

private theorem iteratedFDeriv_sphereCutoff_eq_zero {N Λ : ℕ} {aStar J D d : ℝ}
    (P : InwardPacketData N Λ aStar J D d) (k : Fin P.count) (n : ℕ)
    (z : InwardSpherePoint)
    (hz : 4 * D / J ≤ dist z.2.1 (P.centers k : Space)) :
    iteratedFDeriv ℝ n (fun w : InwardSpherePoint ↦
      radialCutoff P.taper_pos P.taper_lt (w.2.1 - (P.centers k : Space))) z = 0 := by
  let v : Space := P.centers k
  let f := fun x : Space ↦ radialCutoff P.taper_pos P.taper_lt (x - v)
  have hf : ContDiff ℝ ∞ f := (contDiff_radialCutoff _ _).comp (contDiff_id.sub contDiff_const)
  have hzero : EqOn (iteratedFDeriv ℝ n f) 0 (closedBall v (4 * D / J))ᶜ := by
    intro x hx
    have he : f =ᶠ[𝓝 x] (0 : Space → ℝ) := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
      exact radialCutoff_eq_zero _ _ (by
        have hlt : 4 * D / J < dist y v := not_le.mp hy
        rw [dist_eq_norm] at hlt
        exact hlt.le)
    simpa using (he.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds
  have hz' : z.2.1 ∈ closure (closedBall v (4 * D / J))ᶜ := by
    rw [closure_compl, interior_closedBall v (P.taper_pos.trans P.taper_lt).ne']
    exact not_lt.mpr hz
  have hval := hzero.closure (hf.continuous_iteratedFDeriv (by simp)) continuous_const hz'
  let L := spherePositionProjection
  change iteratedFDeriv ℝ n (f ∘ L) z = 0
  rw [L.iteratedFDeriv_comp_right hf z (by simp)]
  have hzL : L z = z.2.1 := rfl
  rw [hzL, show iteratedFDeriv ℝ n f z.2.1 = 0 from hval]
  ext m
  rfl

/-- The cutoff costs the binomial convolution of its own chord jets and
the raw mixed jets. All derivatives are taken within the physical half-space. -/
theorem norm_iteratedFDerivWithin_sphereTaperedFast_le
    (A : IncidentLabels N Λ) (r : ℕ) (ε : ℝ) (k : Fin P.count)
    (hF : ∀ j ≤ r + 2, RapidProfile a univ (S.fast () k j).representative)
    (n : ℕ) (z : InwardSpherePoint) (hz : z ∈ inwardSphereDomain a) :
    ‖iteratedFDerivWithin ℝ n (S.sphereTaperedFast P A r ε k) (inwardSphereDomain a) z‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i (fun w : InwardSpherePoint ↦
          radialCutoff P.taper_pos P.taper_lt (w.2.1 - (P.centers k : Space))) z‖ *
        ‖iteratedFDerivWithin ℝ (n - i) (S.sphereChartFast P A r ε k) (inwardSphereDomain a) z‖ := by
  let χ := fun w : InwardSpherePoint ↦
    radialCutoff P.taper_pos P.taper_lt (w.2.1 - (P.centers k : Space))
  have hχ : ContDiff ℝ ∞ χ := contDiff_sphereCutoff P k
  refine (norm_iteratedFDerivWithin_mul_le hχ.contDiffOn
    (S.contDiffOn_sphereChartFast P A r ε k hF) (uniqueDiffOn_inwardSphereDomain a) hz
    (n := n) (by simp)).trans_eq ?_
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_inwardSphereDomain a)
    (hχ.contDiffAt.of_le (by simp)) hz]

/-- Every ambient mixed jet of the patch agrees with the slow jet at and
beyond the outer radii. Smooth flatness of the cutoff includes the boundaries. -/
theorem Bounds.iteratedFDerivWithin_sphereCorrection_eq_slow_of_outer_le
    {D₁ : ℝ} {A : IncidentLabels N Λ}
    {p : ∀ (_ : Unit) k, InitialProfile a A (P.envelope k)} {r : ℕ}
    (h : Bounds (fun _ : Unit ↦ P) (fun _ ↦ D₁) A p r S) (ha : 0 ≤ a)
    (ε : ℝ) (n : ℕ) (z : InwardSpherePoint) (hz : z ∈ inwardSphereDomain a)
    (houter : ∀ k, 4 * D / J ≤ dist z.2.1 (P.centers k : Space)) :
    iteratedFDerivWithin ℝ n (S.sphereCorrection P A r ε) (inwardSphereDomain a) z =
      iteratedFDerivWithin ℝ n (S.sphereSlow P r ε) (inwardSphereDomain a) z := by
  let s := inwardSphereDomain a
  have hu := uniqueDiffOn_inwardSphereDomain a
  have hg (k : Fin P.count) := (S.contDiffOn_sphereTaperedFast P A r ε k
    (fun _ hj ↦ h.rapid_sphere_fast P S ha k hj)).of_le (show (n : WithTop ℕ∞) ≤ ∞ by simp)
  have hH := ((S.contDiffOn_sphereSlow P r ε) z hz).of_le (show (n : WithTop ℕ∞) ≤ ∞ by simp)
  unfold sphereCorrection
  rw [fun_iteratedFDerivWithin_add_apply hH
    ((ContDiffOn.sum fun k _ ↦ hg k) z hz) hu hz,
    iteratedFDerivWithin_fun_sum_apply hu hz (fun k _ ↦ hg k z hz)]
  suffices hzero : ∀ k : Fin P.count,
      iteratedFDerivWithin ℝ n (S.sphereTaperedFast P A r ε k) s z = 0 by
    have hsum : (∑ k : Fin P.count, iteratedFDerivWithin ℝ n
        (S.sphereTaperedFast P A r ε k) (inwardSphereDomain a) z) = 0 :=
      Finset.sum_eq_zero (fun k _ ↦ hzero k)
    rw [hsum, add_zero]
  intro k
  apply norm_eq_zero.mp
  refine le_antisymm ((S.norm_iteratedFDerivWithin_sphereTaperedFast_le P A r ε k
    (fun _ hj ↦ h.rapid_sphere_fast P S ha k hj) n z hz).trans_eq ?_) (norm_nonneg _)
  simp only [iteratedFDeriv_sphereCutoff_eq_zero P k _ z (houter k), norm_zero, mul_zero,
    zero_mul, Finset.sum_const_zero]

/-- The fast sum is bounded by the pointwise seminorms of the retained profiles. -/
theorem norm_iteratedFDerivWithin_sphereChartFast_le
    (A : IncidentLabels N Λ) (r : ℕ) (ε : ℝ) (k : Fin P.count)
    (hF : ∀ j ≤ r + 2, RapidProfile a univ (S.fast () k j).representative)
    (n : ℕ) (z : InwardSpherePoint) (hz : z ∈ inwardSphereDomain a) :
    let ρ := (Λ : ℝ) / A.P / ε
    ‖iteratedFDerivWithin ℝ n (S.sphereChartFast P A r ε k) (inwardSphereDomain a) z‖ ≤
      (inwardSpherePhaseCost J ρ ε) ^ n *
        ∑ j ∈ Finset.range (r + 3), |ε| ^ (j + 2) *
          ∑ i ∈ Finset.range (n + 1), ((n.choose i : ℝ) * 3 ^ (n - i)) *
            profileJetSeminorm a (S.fast () k j).representative i (n - i)
              (z.1, frameProjection (P.centers k) (J • z.2.1)) := by
  intro ρ
  let s := inwardSphereDomain a
  let f j := inwardSphereFastCoefficient (S.fast () k j) A.d (P.centers k) J ρ ε
  have hf (j : ℕ) (hj : j ∈ Finset.range (r + 3)) :=
    contDiffOn_and_norm_iteratedFDerivWithin_inwardSphereFastCoefficient
      (S.fast () k j) (hF j (Finset.mem_range_succ_iff.mp hj)) A.d (P.centers k) J ρ ε
  have hu := uniqueDiffOn_inwardSphereDomain a
  change ‖iteratedFDerivWithin ℝ n (fun w ↦ ∑ j ∈ Finset.range (r + 3), ε ^ (j + 2) * f j w)
    s z‖ ≤ _
  rw [iteratedFDerivWithin_fun_sum_apply hu hz (fun j hj ↦
    ((contDiffOn_const.mul (hf j hj).1) z hz).of_le (by simp)), Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hfz : ContDiffWithinAt ℝ n (f j) s z := ((hf j hj).1 z hz).of_le (by simp)
  change ‖iteratedFDerivWithin ℝ n ((ε ^ (j + 2)) • f j) s z‖ ≤ _
  rw [iteratedFDerivWithin_const_smul_apply hfz hu hz, norm_smul, Real.norm_eq_abs, abs_pow]
  rw [← mul_assoc, mul_comm ((inwardSpherePhaseCost J ρ ε) ^ n), mul_assoc]
  refine mul_le_mul_of_nonneg_left (((hf j hj).2 n z hz).trans ?_) (pow_nonneg (abs_nonneg _) _)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
    (norm_inwardSpherePhaseLinear_le (P.centers k) J ρ ε) _)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)) (tsum_nonneg fun q ↦
        mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_lattice_weight q)) _) (norm_nonneg _)))

/-- Simultaneous mixed fast-potential bounds through order `n` on the closed
slab. The profile decay and the powers of `D₁` are precisely those of the
stage, and the sole phase loss is the stated power of the coordinate map. -/
theorem Bounds.exists_norm_iteratedFDerivWithin_sphereChartFast_le
    {D₁ : ℝ} {A : IncidentLabels N Λ}
    {p : ∀ (_ : Unit) k, InitialProfile a A (P.envelope k)} {r : ℕ}
    (h : Bounds (fun _ : Unit ↦ P) (fun _ ↦ D₁) A p r S) (ha : 0 ≤ a)
    (n b : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ ε (k : Fin P.count) i, i ≤ n → ∀ z ∈ inwardSphereDomain a,
      ‖iteratedFDerivWithin ℝ i (S.sphereChartFast P A r ε k) (inwardSphereDomain a) z‖ ≤
        (inwardSpherePhaseCost J ((Λ : ℝ) / A.P / ε) ε) ^ i *
          ∑ j ∈ Finset.range (r + 3), |ε| ^ (j + 2) *
            ∑ l ∈ Finset.range (i + 1), ((i.choose l : ℝ) * 3 ^ (i - l)) *
              (C * D₁ ^ (8 * j) / (1 + z.1) ^ b) := by
  obtain ⟨C, hC, hweight⟩ := h.fast_jets n n b
  refine ⟨C, hC, ?_⟩
  intro ε k i hi z hz
  apply (S.norm_iteratedFDerivWithin_sphereChartFast_le P A r ε k
    (fun _ hj ↦ h.rapid_sphere_fast P S ha k hj) i z hz).trans
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (inwardSpherePhaseCost_nonneg _ _ _) _)
  refine Finset.sum_le_sum (fun j hj ↦ mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun l hl ↦ mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _))))
    (pow_nonneg (abs_nonneg _) _))
  exact hweight () k j (Finset.mem_range_succ_iff.mp hj) l
    ((Finset.mem_range_succ_iff.mp hl).trans hi) (i - l) ((Nat.sub_le i l).trans hi)
    ⟨(z.1, frameProjection (P.centers k) (J • z.2.1)), hz.1, mem_univ _⟩

/-- In a chord core, the physical point is the lift of its projected coordinates.
The chart remains valid throughout the entire closed outer ball. -/
theorem frameChart_frameProjection_of_mem_inward_taper
    (k : Fin P.count) (v : UnitSphere)
    (hv : dist v (P.centers k) ≤ 4 * D / J) :
    frameChart (P.centers k) J (frameProjection (P.centers k) (J • (v : Space))) =
      J • (v : Space) := by
  have hJ : 0 < J := zero_lt_one.trans_le P.radius_ge_one
  have hD : 0 < D := by
    have hd := (div_pos_iff_of_pos_right hJ).mp P.taper_pos
    linarith only [hd]
  have hh : dist (sphereDilation hJ v) (sphereDilation hJ (P.centers k)) < J := by
    rw [dist_sphereDilation]
    refine (mul_le_mul_of_nonneg_left hv hJ.le).trans_lt ?_
    rw [mul_comm J, div_mul_cancel₀ _ hJ.ne']
    linarith only [hD, P.chart_inside]
  exact frameChart_frameProjection (mem_frameChartHemisphere_of_dist_lt hJ (P.centers k)
    (sphereDilation hJ v) hh)

/-- Disjointness bounds each patched mixed jet by the slow jet plus the largest
tapered jet. In the exterior the fast contribution vanishes. -/
theorem Bounds.norm_iteratedFDerivWithin_sphereCorrection_le
    {D₁ : ℝ} {A : IncidentLabels N Λ}
    {p : ∀ (_ : Unit) k, InitialProfile a A (P.envelope k)} {r : ℕ}
    (h : Bounds (fun _ : Unit ↦ P) (fun _ ↦ D₁) A p r S) (ha : 0 ≤ a)
    (ε : ℝ) (n : ℕ) (z : InwardSpherePoint) (hz : z ∈ inwardSphereDomain a) :
    ‖iteratedFDerivWithin ℝ n (S.sphereCorrection P A r ε) (inwardSphereDomain a) z‖ ≤
      ‖iteratedFDerivWithin ℝ n (S.sphereSlow P r ε) (inwardSphereDomain a) z‖ +
        Finset.univ.sup' ⟨⟨0, P.count_pos⟩, Finset.mem_univ _⟩ (fun k : Fin P.count ↦
          ‖iteratedFDerivWithin ℝ n (S.sphereTaperedFast P A r ε k) (inwardSphereDomain a) z‖) := by
  classical
  let s := inwardSphereDomain a
  let F := S.sphereCorrection P A r ε
  let H := S.sphereSlow P r ε
  let f := S.sphereTaperedFast P A r ε
  let b (k : Fin P.count) := ‖iteratedFDerivWithin ℝ n (f k) s z‖
  let K := Finset.univ.sup' ⟨⟨0, P.count_pos⟩, Finset.mem_univ _⟩ b
  have hK (k : Fin P.count) : b k ≤ K := Finset.le_sup' b (Finset.mem_univ k)
  have h0 : 0 ≤ K := (norm_nonneg _).trans (hK ⟨0, P.count_pos⟩)
  change ‖iteratedFDerivWithin ℝ n F s z‖ ≤ ‖iteratedFDerivWithin ℝ n H s z‖ + K
  by_cases hin : ∃ k : Fin P.count, dist z.2.1 (P.centers k : Space) ≤ 4 * D / J
  · obtain ⟨k, hk⟩ := hin
    have he : F =ᶠ[𝓝 z] fun w ↦ H w + f k w :=
      S.sphereCorrection_eventuallyEq_add_taperedFast P A r ε k z hk
    have hH := ((S.contDiffOn_sphereSlow P r ε) z hz).of_le
      (show (n : WithTop ℕ∞) ≤ ∞ by simp)
    have hf := ((S.contDiffOn_sphereTaperedFast P A r ε k
      (fun _ hj ↦ h.rapid_sphere_fast P S ha k hj)) z hz).of_le
      (show (n : WithTop ℕ∞) ≤ ∞ by simp)
    rw [(he.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq he.eq_of_nhds n,
      fun_iteratedFDerivWithin_add_apply hH hf (uniqueDiffOn_inwardSphereDomain a) hz]
    exact (norm_add_le _ _).trans (add_le_add_right (hK k) _)
  · have he := S.sphereCorrection_eventuallyEq_sphereSlow P A r ε z
      (fun k ↦ lt_of_not_ge (fun hk ↦ hin ⟨k, hk⟩))
    rw [(he.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq he.eq_of_nhds n]
    exact le_add_of_nonneg_right h0

/-- The patched mixed jet obeys a pointwise bound from the history's fast
seminorm budget and the scale of the cutoffs. The slow jet is kept explicitly,
and the bound has no multiplier for the number of charts. -/
theorem Bounds.exists_norm_iteratedFDerivWithin_sphereCorrection_le
    {D₁ : ℝ} {A : IncidentLabels N Λ}
    {p : ∀ (_ : Unit) k, InitialProfile a A (P.envelope k)} {r : ℕ}
    (h : Bounds (fun _ : Unit ↦ P) (fun _ ↦ D₁) A p r S) (ha : 0 ≤ a) (hD : 0 < D)
    (n b : ℕ) :
    ∃ Ccut ≥ (0 : ℝ), ∃ Cfast ≥ (0 : ℝ), ∀ ε z, z ∈ inwardSphereDomain a →
      ‖iteratedFDerivWithin ℝ n (S.sphereCorrection P A r ε) (inwardSphereDomain a) z‖ ≤
        ‖iteratedFDerivWithin ℝ n (S.sphereSlow P r ε) (inwardSphereDomain a) z‖ +
          ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (Ccut * (J / D) ^ i) *
            ((inwardSpherePhaseCost J ((Λ : ℝ) / A.P / ε) ε) ^ (n - i) *
              ∑ j ∈ Finset.range (r + 3), |ε| ^ (j + 2) *
                ∑ l ∈ Finset.range (n - i + 1),
                  (((n - i).choose l : ℝ) * 3 ^ (n - i - l)) *
                    (Cfast * D₁ ^ (8 * j) / (1 + z.1) ^ b)) := by
  obtain ⟨Ccut, hCcut, hcut⟩ := exists_bound_iteratedFDerivWithin_inwardSphereCutoff n
  obtain ⟨Cfast, hCfast, hfast⟩ := h.exists_norm_iteratedFDerivWithin_sphereChartFast_le P S ha n b
  refine ⟨Ccut, hCcut, Cfast, hCfast, fun ε z hz ↦ ?_⟩
  apply (h.norm_iteratedFDerivWithin_sphereCorrection_le P S ha ε n z hz).trans
  apply add_le_add_right
  refine Finset.sup'_le (s := (Finset.univ : Finset (Fin P.count))) _ _ (fun k _ ↦ ?_)
  refine (S.norm_iteratedFDerivWithin_sphereTaperedFast_le P A r ε k
    (fun _ hj ↦ h.rapid_sphere_fast P S ha k hj) n z hz).trans ?_
  refine Finset.sum_le_sum (fun i hi ↦ ?_)
  have hcuti := hcut P hD k i (Finset.mem_range_succ_iff.mp hi) z hz
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_inwardSphereDomain a)
    ((contDiff_sphereCutoff P k).contDiffAt.of_le (by simp)) hz] at hcuti
  have hJ : 0 ≤ J := zero_le_one.trans P.radius_ge_one
  exact mul_le_mul (mul_le_mul_of_nonneg_left hcuti (Nat.cast_nonneg _))
    (hfast ε k (n - i) (Nat.sub_le n i) z hz) (norm_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hCcut (pow_nonneg (div_nonneg hJ hD.le) _)))

end InwardSequenceStage

/-- Twice the total radial derivative of a graph on the closed inward slab. -/
@[expose] noncomputable def inwardSphereVelocity (a : ℝ)
    (G : InwardSpherePoint → ℝ) (z : InwardSpherePoint) : ℝ :=
  2 * (fderivWithin ℝ G (inwardSphereDomain a) z) (1, 0)

/-- The graph velocity defined by the joint differential is twice the
one-sided derivative of the radial slice with position and angles fixed. -/
theorem inwardSphereVelocity_eq_derivWithin {a : ℝ} {G : InwardSpherePoint → ℝ}
    (hG : DifferentiableOn ℝ G (inwardSphereDomain a)) {z : InwardSpherePoint}
    (hz : z ∈ inwardSphereDomain a) :
    inwardSphereVelocity a G z =
      2 * derivWithin (fun t ↦ G (t, z.2)) (Ici a) z.1 := by
  have hline : HasDerivWithinAt (fun t : ℝ ↦ (t, z.2))
      (1, 0) (Ici a) z.1 :=
    by simpa using ((hasDerivWithinAt_id z.1 (Ici a)).hasFDerivWithinAt.prodMk
      (hasDerivWithinAt_const z.1 (Ici a) z.2).hasFDerivWithinAt).hasDerivWithinAt
  have hmaps : MapsTo (fun t : ℝ ↦ (t, z.2)) (Ici a) (inwardSphereDomain a) :=
    fun _ ht ↦ ⟨ht, mem_univ _⟩
  have h := (hG z hz).hasFDerivWithinAt.comp_hasDerivWithinAt z.1 hline hmaps
  exact congrArg (fun c : ℝ ↦ 2 * c) (h.derivWithin (uniqueDiffOn_Ici a z.1 hz.1)).symm

/-- The velocity of one reconstructed mode differentiates the independent
slow and axial variables with rates one and `ε⁻¹`. At a fixed sphere
point the translated angles have zero radial rate, including at the start. -/
theorem inwardSphereVelocity_fastCoefficient
    {a : ℝ} (f : SlowProfile a) {K : Set (ℝ × ℝ)}
    (hf : RapidProfile a K f.representative) (d₀ : ℕ) (p : UnitSphere) (J ρ ε : ℝ)
    (z : InwardSpherePoint) (hz : z ∈ inwardSphereDomain a) :
    let y := frameProjection p (J • z.2.1)
    let G : SphereTracePoint → ℝ := fun w ↦
      (latticeReconstruct d₀ (f.representative (w.1.1, w.2.1)) w.2.2 w.1.2).re
    inwardSphereVelocity a (inwardSphereFastCoefficient f d₀ p J ρ ε) z =
      2 * fderivWithin ℝ G ((Ici a ×ˢ (univ : Set ℝ)) ×ˢ univ)
        ((z.1, (z.1 - 1) / ε), y, z.2.2 + ρ • y) ((1, ε⁻¹), 0) := by
  intro y G
  let s := (Ici a ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set InwardTraceParameters)
  let g : ℝ → SphereTracePoint := fun t ↦ ((t, (t - 1) / ε), y, z.2.2 + ρ • y)
  have hm : MapsTo g (Ici a) s := fun _ ht ↦ ⟨⟨ht, mem_univ _⟩, mem_univ _⟩
  have hg : HasDerivWithinAt g ((1, ε⁻¹), 0) (Ici a) z.1 := by
    have hId := hasDerivWithinAt_id z.1 (Ici a)
    have hAx : HasDerivWithinAt (fun t : ℝ ↦ (t - 1) / ε) ε⁻¹ (Ici a) z.1 := by
      simpa only [one_div, Function.id_def] using (hId.sub_const 1).div_const ε
    exact (hId.prodMk hAx).prodMk (hasDerivWithinAt_const _ _ _)
  have hG : ContDiffOn ℝ ∞ G s :=
    (hf.contDiffOn_and_norm_iteratedFDerivWithin_inward_reconstruct_patch d₀).1
  have hd := (hG.differentiableOn (by simp) _ (hm hz.1)).hasFDerivWithinAt
  have hcomp := (hd.comp_hasDerivWithinAt z.1 hg hm).derivWithin
    (uniqueDiffOn_Ici a z.1 hz.1)
  rw [inwardSphereVelocity_eq_derivWithin
    ((contDiffOn_and_norm_iteratedFDerivWithin_inwardSphereFastCoefficient
      f hf d₀ p J ρ ε).1.differentiableOn (by simp)) hz]
  exact congrArg (fun v : ℝ ↦ 2 * v) hcomp

/-- All joint velocity jets are controlled by the next potential jet with
factor two. This applies to mixed space, phase and radial directions. -/
theorem norm_iteratedFDerivWithin_inwardSphereVelocity_le {a : ℝ} {G : InwardSpherePoint → ℝ}
    (hG : ContDiffOn ℝ ∞ G (inwardSphereDomain a)) {z : InwardSpherePoint}
    (hz : z ∈ inwardSphereDomain a) (n : ℕ) :
    ‖iteratedFDerivWithin ℝ n (inwardSphereVelocity a G) (inwardSphereDomain a) z‖ ≤
      2 * ‖iteratedFDerivWithin ℝ (n + 1) G (inwardSphereDomain a) z‖ := by
  let s := inwardSphereDomain a
  have hu : UniqueDiffOn ℝ s := uniqueDiffOn_inwardSphereDomain a
  have hf : ContDiffOn ℝ ∞ (fderivWithin ℝ G s) s := hG.fderivWithin hu (by simp)
  have hval : ContDiffOn ℝ ∞ (fun y ↦ fderivWithin ℝ G s y (1, 0)) s :=
    (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : InwardSpherePoint)).contDiff.comp_contDiffOn hf
  change ‖iteratedFDerivWithin ℝ n ((2 : ℝ) • fun y ↦ fderivWithin ℝ G s y (1, 0)) s z‖ ≤ _
  rw [iteratedFDerivWithin_const_smul_apply ((hval z hz).of_le (by simp)) hu hz, norm_smul]
  have hnorm : ‖((1, 0) : InwardSpherePoint)‖ = 1 := by
    rw [Prod.norm_def, norm_one, norm_zero, max_eq_left zero_le_one]
  have hb := norm_iteratedFDerivWithin_clm_apply_const (c := ((1, 0) : InwardSpherePoint))
    (hf z hz) hu hz (n := n) (by simp)
  rw [hnorm, one_mul, norm_iteratedFDerivWithin_fderivWithin hu hz] at hb
  simpa only [Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))] using
    mul_le_mul_of_nonneg_left hb (by norm_num : 0 ≤ (2 : ℝ))

/-- Equal ambient germs give equal germs of the one-sided graph velocities. -/
theorem inwardSphereVelocity_eventuallyEq {a : ℝ} {G H : InwardSpherePoint → ℝ}
    {z : InwardSpherePoint} (h : G =ᶠ[𝓝 z] H) :
    inwardSphereVelocity a G =ᶠ[𝓝 z] inwardSphereVelocity a H := by
  filter_upwards [eventually_eventually_nhds.2 h] with w hw
  have hgerm : G =ᶠ[𝓝 w] H := hw
  have he := hgerm.fderivWithin_eq_of_nhds (𝕜 := ℝ) (s := inwardSphereDomain a)
  rw [inwardSphereVelocity, inwardSphereVelocity, he]

/-- The velocity of the patched graph has the chartwise mixed jets throughout
each core, with its radial derivative taken after composition. -/
theorem InwardSequenceStage.iteratedFDerivWithin_sphereCorrection_velocity_core
    {a aStar J D d : ℝ} {N Λ : ℕ} (P : InwardPacketData N Λ aStar J D d)
    (S : InwardSequenceStage a (fun _ : Unit ↦ P.count)) (A : IncidentLabels N Λ)
    (r : ℕ) (ε : ℝ) (i : Fin P.count) (Gb : ℝ → ℝ) {z : InwardSpherePoint}
    (hz : dist z.2.1 (P.centers i : Space) < 3 * D / J) (n : ℕ) :
    iteratedFDerivWithin ℝ n
        (inwardSphereVelocity a (fun w ↦ Gb w.1 + S.sphereCorrection P A r ε w))
        (inwardSphereDomain a) z =
      iteratedFDerivWithin ℝ n (inwardSphereVelocity a
        (fun w ↦ Gb w.1 + (S.sphereSlow P r ε w + S.sphereChartFast P A r ε i w)))
        (inwardSphereDomain a) z := by
  have h := S.sphereCorrection_eventuallyEq_add_chartFast P A r ε i z hz
  have hv := inwardSphereVelocity_eventuallyEq (a := a)
    ((Filter.EventuallyEq.rfl (f := fun w : InwardSpherePoint ↦ Gb w.1)).add h)
  exact (hv.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq hv.eq_of_nhds n

/-- Outside the closed chart supports, the graph velocity has the mixed jets
of the radial background and the global slow sum. -/
theorem InwardSequenceStage.iteratedFDerivWithin_sphereCorrection_velocity_exterior
    {a aStar J D d : ℝ} {N Λ : ℕ} (P : InwardPacketData N Λ aStar J D d)
    (S : InwardSequenceStage a (fun _ : Unit ↦ P.count)) (A : IncidentLabels N Λ)
    (r : ℕ) (ε : ℝ) (Gb : ℝ → ℝ) {z : InwardSpherePoint}
    (hz : ∀ k, 4 * D / J < dist z.2.1 (P.centers k : Space)) (n : ℕ) :
    iteratedFDerivWithin ℝ n
        (inwardSphereVelocity a (fun w ↦ Gb w.1 + S.sphereCorrection P A r ε w))
        (inwardSphereDomain a) z =
      iteratedFDerivWithin ℝ n
        (inwardSphereVelocity a (fun w ↦ Gb w.1 + S.sphereSlow P r ε w))
        (inwardSphereDomain a) z := by
  have h := S.sphereCorrection_eventuallyEq_sphereSlow P A r ε z hz
  have hv := inwardSphereVelocity_eventuallyEq (a := a)
    ((Filter.EventuallyEq.rfl (f := fun w : InwardSpherePoint ↦ Gb w.1)).add h)
  exact (hv.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq hv.eq_of_nhds n

/-- The graph's intrinsic scaled rotation word at a unit direction, as a
joint function of the radial and torus variables. -/
@[expose] noncomputable def inwardSphereWord (J : ℝ) (w : List (Fin 3 × Fin 3))
    (G : InwardSpherePoint → ℝ) (v : UnitSphere) (z : ℝ × (ℝ × ℝ)) : ℝ :=
  scaledSphereWord J w (fun u ↦ G (z.1, (u : Space), z.2)) v

private theorem inwardSphereWord_eq_of_eventuallyEq (J : ℝ) (w : List (Fin 3 × Fin 3))
    {G H : InwardSpherePoint → ℝ} (v : UnitSphere)
    (h : ∀ t θ, G =ᶠ[𝓝 (t, (v : Space), θ)] H) :
    inwardSphereWord J w G v = inwardSphereWord J w H v := by
  funext z
  have hc : ContinuousAt (fun u : UnitSphere ↦ (z.1, (u : Space), z.2)) v :=
    (continuous_const.prodMk (continuous_subtypeVal.prodMk continuous_const)).continuousAt
  exact (eventuallyEq_scaledSphereWord J w ((h z.1 z.2).comp_tendsto hc)).eq_of_nhds

/-- Every intrinsic scaled rotation word on the open core is that of its
chart reconstruction as a function of radius and torus angles. -/
theorem InwardSequenceStage.inwardSphereWord_sphereCorrection_core
    {a aStar J D d : ℝ} {N Λ : ℕ} (P : InwardPacketData N Λ aStar J D d)
    (S : InwardSequenceStage a (fun _ : Unit ↦ P.count)) (A : IncidentLabels N Λ)
    (r : ℕ) (ε : ℝ) (i : Fin P.count) (v : UnitSphere)
    (hv : dist v (P.centers i) < 3 * D / J) (w : List (Fin 3 × Fin 3)) :
    inwardSphereWord J w (S.sphereCorrection P A r ε) v =
      inwardSphereWord J w
        (fun z ↦ S.sphereSlow P r ε z + S.sphereChartFast P A r ε i z) v :=
  inwardSphereWord_eq_of_eventuallyEq J w v
    (fun t θ ↦ S.sphereCorrection_eventuallyEq_add_chartFast P A r ε i (t, (v : Space), θ) hv)

/-- Every intrinsic scaled rotation word outside the closed supports is that
of the global slow sum throughout the radial and torus variables. -/
theorem InwardSequenceStage.inwardSphereWord_sphereCorrection_exterior
    {a aStar J D d : ℝ} {N Λ : ℕ} (P : InwardPacketData N Λ aStar J D d)
    (S : InwardSequenceStage a (fun _ : Unit ↦ P.count)) (A : IncidentLabels N Λ)
    (r : ℕ) (ε : ℝ) (v : UnitSphere)
    (hv : ∀ k, 4 * D / J < dist v (P.centers k)) (w : List (Fin 3 × Fin 3)) :
    inwardSphereWord J w (S.sphereCorrection P A r ε) v =
      inwardSphereWord J w (S.sphereSlow P r ε) v :=
  inwardSphereWord_eq_of_eventuallyEq J w v
    (fun t θ ↦ S.sphereCorrection_eventuallyEq_sphereSlow P A r ε (t, (v : Space), θ) hv)

end NLW
