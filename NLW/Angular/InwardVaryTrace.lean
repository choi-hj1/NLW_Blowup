module

public import NLW.Angular.InwardTraceMixed
public import NLW.Angular.InwardTraceReconstruction
public import NLW.Angular.ProfileSeminorm
public import NLW.Angular.InwardVarySharp

import NLW.Angular.CharacterDerivative
import NLW.Angular.InwardVaryInduction

import NLW.Angular.InwardHistoryTrace
import NLW.Angular.UniformPullback
import NLW.Angular.MixedLaplacian
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Joint jets of physical inward traces at varying starts -/

public section

open Set
open scoped BigOperators ContDiff Pointwise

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
theorem RapidProfile.contDiffOn_and_norm_iteratedFDerivWithin_reconstruct_phase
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


/-- The independent radial, axial, spatial and torus coordinates of a packet trace. -/
abbrev InwardTracePoint := (ℝ × ℝ) × InwardTraceParameters

private noncomputable def traceSlowProjection : InwardTracePoint →L[ℝ] ProfilePoint :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ _ _) |>.prod
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

private theorem norm_traceSlowProjection_le : ‖traceSlowProjection‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  rw [one_mul]
  change ‖(z.1.1, z.2.1)‖ ≤ ‖z‖
  exact max_le ((norm_fst_le z.1).trans (norm_fst_le z))
    ((norm_fst_le z.2).trans (norm_snd_le z))

private noncomputable def tracePhase (d : ℕ) (q : WaveLattice) : InwardTracePoint →L[ℝ] ℝ :=
  let angles : InwardTracePoint →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let axial : InwardTracePoint →L[ℝ] ℝ :=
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
theorem RapidProfile.contDiffOn_and_norm_iteratedFDerivWithin_inward_reconstruct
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
  obtain ⟨hsm, hjet⟩ := hf.contDiffOn_and_norm_iteratedFDerivWithin_reconstruct_phase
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

/-- The exact within-derivative chain rule for substitution of the physical
axial variable, including the initial endpoint of the slow slab. -/
theorem iteratedFDerivWithin_inwardTraceMixedEval_apply {a ε : ℝ} {f : InwardTracePoint → ℝ}
    (hf : ContDiffOn ℝ ∞ f ((Ici a ×ˢ (univ : Set ℝ)) ×ˢ univ))
    {z : ℝ × InwardTraceParameters} (hz : a ≤ z.1) (n : ℕ)
    (v : Fin n → ℝ × InwardTraceParameters) :
    iteratedFDerivWithin ℝ n (inwardTraceMixedEval ε f) (Ici a ×ˢ univ) z v =
      iteratedFDerivWithin ℝ n f ((Ici a ×ˢ (univ : Set ℝ)) ×ˢ univ)
        ((z.1, ε⁻¹ * (z.1 - 1)), z.2) (fun i ↦ (((v i).1, ε⁻¹ * (v i).1), (v i).2)) := by
  let L : (ℝ × InwardTraceParameters) →L[ℝ] InwardTracePoint :=
    ((ContinuousLinearMap.fst ℝ ℝ InwardTraceParameters).prod
      (ε⁻¹ • ContinuousLinearMap.fst ℝ ℝ InwardTraceParameters)).prod
      (ContinuousLinearMap.snd ℝ ℝ InwardTraceParameters)
  let b : InwardTracePoint := ((0, -ε⁻¹), 0)
  let t : Set InwardTracePoint := (Ici a ×ˢ (univ : Set ℝ)) ×ˢ univ
  let s : Set (ℝ × InwardTraceParameters) := Ici a ×ˢ univ
  have ht : UniqueDiffOn ℝ t := ((uniqueDiffOn_Ici a).prod uniqueDiffOn_univ).prod uniqueDiffOn_univ
  have hs : UniqueDiffOn ℝ s := (uniqueDiffOn_Ici a).prod uniqueDiffOn_univ
  have hp : L ⁻¹' t = s := by
    ext w
    change (a ≤ w.1 ∧ ε⁻¹ * w.1 ∈ univ) ∧ w.2 ∈ univ ↔ a ≤ w.1 ∧ w.2 ∈ univ
    simp only [mem_univ, and_true]
  have hb : b +ᵥ t = t := by
    ext w
    rw [mem_vadd_set_iff_neg_vadd_mem]
    change (a ≤ -b.1.1 + w.1.1 ∧ (-b + w).1.2 ∈ univ) ∧ (-b + w).2 ∈ univ ↔ w ∈ t
    simp [b, t]
  have htrans : ContDiffOn ℝ ∞ (fun w ↦ f (w + b)) t :=
    hf.comp (contDiff_id.add contDiff_const).contDiffOn (fun w hw ↦ by
      change (a ≤ w.1.1 + 0 ∧ (w + b).1.2 ∈ univ) ∧ (w + b).2 ∈ univ
      exact ⟨⟨by simpa only [add_zero] using (mem_Ici.mp hw.1.1), mem_univ _⟩, mem_univ _⟩)
  have he (w : ℝ × InwardTraceParameters) : L w + b = ((w.1, ε⁻¹ * (w.1 - 1)), w.2) := by
    change ((w.1 + 0, ε⁻¹ * w.1 + -ε⁻¹), w.2 + 0) = _
    rw [add_zero, add_zero, mul_sub, mul_one, sub_eq_add_neg]
  have heq : inwardTraceMixedEval ε f = (fun w ↦ f (w + b)) ∘ L :=
    funext fun w ↦ congrArg f (he w).symm
  have hd := L.iteratedFDerivWithin_comp_right htrans ht (hp.symm ▸ hs)
    (show L z ∈ t from ⟨⟨hz, mem_univ _⟩, mem_univ _⟩) (i := n) (by simp)
  rw [hp, iteratedFDerivWithin_comp_add_right, hb, he z] at hd
  rw [heq]
  exact congrArg (fun u : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ ℝ × InwardTraceParameters) ℝ ↦
    u v) hd

/-- In the mixed physical differential each radial slot costs at most the
inverse scale, and the spatial and torus slots have unit cost. -/
theorem abs_iteratedFDerivWithin_inwardTraceMixedEval_le {a ε : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) {f : InwardTracePoint → ℝ}
    (hf : ContDiffOn ℝ ∞ f ((Ici a ×ˢ (univ : Set ℝ)) ×ˢ univ))
    {z : ℝ × InwardTraceParameters} (hz : a ≤ z.1) (r n : ℕ)
    (v : Fin n → InwardTraceParameters) (hv : ∀ i, ‖v i‖ ≤ 1) :
    |iteratedFDerivWithin ℝ (r + n) (inwardTraceMixedEval ε f) (Ici a ×ˢ univ) z
        (Fin.append (fun _ : Fin r ↦ (1, 0)) (fun i ↦ (0, v i)))| ≤
      ‖iteratedFDerivWithin ℝ (r + n) f ((Ici a ×ˢ (univ : Set ℝ)) ×ˢ univ)
        ((z.1, ε⁻¹ * (z.1 - 1)), z.2)‖ * ε⁻¹ ^ r := by
  rw [iteratedFDerivWithin_inwardTraceMixedEval_apply hf hz, ← Real.norm_eq_abs]
  let B := Fin.append (fun _ : Fin r ↦ ε⁻¹) (fun _ : Fin n ↦ (1 : ℝ))
  let w := Fin.append (fun _ : Fin r ↦ ((1, 0) : ℝ × InwardTraceParameters)) (fun i ↦ (0, v i))
  have hrad : ‖(((1, ε⁻¹), 0) : InwardTracePoint)‖ ≤ ε⁻¹ := by
    simp only [Prod.norm_def, norm_zero, Real.norm_eq_abs, abs_one, abs_of_pos (inv_pos.mpr hε)]
    exact max_le (max_le ((one_le_inv₀ hε).2 hε₁) le_rfl) (inv_nonneg.mpr hε.le)
  have hb (i : Fin (r + n)) : ‖(((w i).1, ε⁻¹ * (w i).1), (w i).2)‖ ≤ B i := by
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simpa only [B, w, Fin.append_left, mul_one] using hrad
    · simpa only [B, w, Fin.append_right, mul_zero, Prod.norm_def, norm_zero,
        max_self] using (max_le zero_le_one (hv j : ‖v j‖ ≤ 1))
  convert ContinuousMultilinearMap.le_opNorm_mul_prod_of_le _ hb using 1
  simp only [B, Fin.prod_univ_add, Fin.append_left, Fin.append_right, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, one_pow, mul_one]

/-- The normalized physical mixed differential differs from the pure axial
one by an extra epsilon. For the leading potential weighted by epsilon
squared this gives the trace errors of orders two and one when there are
respectively one and two radial slots. -/
theorem abs_normalized_inwardTraceMixedEval_sub_axial_le {a ε : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) {f : InwardTracePoint → ℝ}
    (hf : ContDiffOn ℝ ∞ f ((Ici a ×ˢ (univ : Set ℝ)) ×ˢ univ))
    {z : ℝ × InwardTraceParameters} (hz : a ≤ z.1) (r n : ℕ)
    (v : Fin n → InwardTraceParameters) (hv : ∀ i, ‖v i‖ ≤ 1) :
    let D := iteratedFDerivWithin ℝ (r + n) f ((Ici a ×ˢ (univ : Set ℝ)) ×ˢ univ)
      ((z.1, ε⁻¹ * (z.1 - 1)), z.2)
    |ε ^ r * iteratedFDerivWithin ℝ (r + n) (inwardTraceMixedEval ε f)
        (Ici a ×ˢ univ) z (Fin.append (fun _ : Fin r ↦ (1, 0)) (fun i ↦ (0, v i))) -
      D (Fin.append (fun _ : Fin r ↦ ((0, 1), 0)) (fun i ↦ ((0, 0), v i)))| ≤
      ‖D‖ * (r + n : ℕ) * ε := by
  intro D
  rw [iteratedFDerivWithin_inwardTraceMixedEval_apply hf hz]
  let b : Fin (r + n) → InwardTracePoint :=
    Fin.append (fun _ : Fin r ↦ ((ε, 1), 0)) (fun i ↦ ((0, 0), v i))
  let c : Fin (r + n) → InwardTracePoint :=
    Fin.append (fun _ : Fin r ↦ ((0, 1), 0)) (fun i ↦ ((0, 0), v i))
  let w : Fin (r + n) → ℝ × InwardTraceParameters :=
    Fin.append (fun _ : Fin r ↦ (1, 0)) (fun i ↦ (0, v i))
  let x : Fin (r + n) → InwardTracePoint := fun i ↦ (((w i).1, ε⁻¹ * (w i).1), (w i).2)
  let e := Fin.append (fun _ : Fin r ↦ ε) (fun _ : Fin n ↦ (1 : ℝ))
  have hx : (fun i ↦ e i • x i) = b := by
    funext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simp only [e, x, w, b, Fin.append_left, mul_one, Prod.smul_mk, smul_eq_mul,
        smul_zero, mul_inv_cancel₀ hε.ne']
    · simp only [e, x, w, b, Fin.append_right, mul_zero, one_smul]
  have he : (∏ i, e i) = ε ^ r := by
    simp only [e, Fin.prod_univ_add, Fin.append_left, Fin.append_right, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, one_pow, mul_one]
  have hnorm (u : ℝ) (hu : 0 ≤ u) (hu₁ : u ≤ 1) : ‖(((u, 1), 0) : InwardTracePoint)‖ ≤ 1 := by
    simp only [Prod.norm_def, Real.norm_eq_abs, abs_one, norm_zero, abs_of_nonneg hu]
    exact max_le (max_le hu₁ le_rfl) zero_le_one
  have hpar (i : Fin n) : ‖(((0, 0), v i) : InwardTracePoint)‖ ≤ 1 := by
    rw [show ((0, 0) : ℝ × ℝ) = 0 from rfl, Prod.norm_def, norm_zero]
    exact max_le zero_le_one (hv i)
  have hb : ‖b‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦
    Fin.addCases (fun j ↦ by simpa only [b, Fin.append_left] using hnorm ε hε.le hε₁)
      (fun j ↦ by simpa only [b, Fin.append_right] using hpar j) i
  have hc : ‖c‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦
    Fin.addCases (fun j ↦ by simpa only [c, Fin.append_left] using hnorm 0 le_rfl zero_le_one)
      (fun j ↦ by simpa only [c, Fin.append_right] using hpar j) i
  have hbc : ‖b - c‖ ≤ ε := (pi_norm_le_iff_of_nonneg hε.le).2 fun i ↦ by
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simp only [Pi.sub_apply, b, c, Fin.append_left, Prod.mk_sub_mk, sub_zero, sub_self,
        Prod.norm_def, Real.norm_eq_abs, norm_zero, max_eq_left hε.le,
        abs_of_nonneg hε.le, le_rfl]
    · simp only [Pi.sub_apply, b, c, Fin.append_right, sub_self, norm_zero, hε.le]
  have hmul := D.map_smul_univ e x
  rw [hx, he, smul_eq_mul] at hmul
  change |ε ^ r * D x - D c| ≤ _
  rw [← hmul, ← Real.norm_eq_abs]
  refine (D.norm_image_sub_le b c).trans ?_
  simp only [Fintype.card_fin]
  calc
    _ ≤ ‖D‖ * (r + n : ℕ) * 1 * ε :=
      mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_one₀ (le_max_of_le_left (norm_nonneg _)) (max_le hb hc)) (by positivity))
        hbc (norm_nonneg _) (by positivity)
    _ = _ := by rw [mul_one]

/-- From order one onward, each weighted fast potential contributes at most epsilon cubed times the
radial chain-rule loss. Order one uses the sharp bound and the higher orders use the history power
at the paper scale. -/
theorem abs_weighted_iteratedFDerivWithin_inwardTraceMixedEval_le
    {a ε C : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hC : 0 ≤ C)
    {f : InwardTracePoint → ℝ} (hf : ContDiffOn ℝ ∞ f ((Ici a ×ˢ (univ : Set ℝ)) ×ˢ univ))
    {z : ℝ × InwardTraceParameters} (hz : a ≤ z.1) (r n m : ℕ) (hm : 1 ≤ m)
    (v : Fin n → InwardTraceParameters) (hv : ∀ i, ‖v i‖ ≤ 1)
    (hjet : ‖iteratedFDerivWithin ℝ (r + n) f ((Ici a ×ˢ (univ : Set ℝ)) ×ˢ univ)
      ((z.1, ε⁻¹ * (z.1 - 1)), z.2)‖ ≤
      C * (if m = 1 then 1 else (ε ^ (-1 / 128 : ℝ)) ^ (8 * m))) :
    ε ^ (m + 2) * |iteratedFDerivWithin ℝ (r + n) (inwardTraceMixedEval ε f)
      (Ici a ×ˢ univ) z (Fin.append (fun _ : Fin r ↦ (1, 0)) (fun i ↦ (0, v i)))| ≤
      C * ε ^ 3 * ε⁻¹ ^ r := by
  have hscale : ε ^ (m + 2) * (if m = 1 then 1 else (ε ^ (-1 / 128 : ℝ)) ^ (8 * m)) ≤
      ε ^ (3 : ℕ) := by
    split_ifs with hm₁
    · subst m
      rw [mul_one]
    · rw [inward_trace_power_mul_scale_eq hε, ← Real.rpow_natCast ε 3]
      apply Real.rpow_le_rpow_of_exponent_ge hε hε₁
      push_cast
      have hm₂ : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
      linarith only [hm₂]
  have h := (abs_iteratedFDerivWithin_inwardTraceMixedEval_le hε hε₁ hf hz r n v hv).trans
    (mul_le_mul_of_nonneg_right hjet (pow_nonneg (inv_nonneg.mpr hε.le) _))
  refine (mul_le_mul_of_nonneg_left h (pow_nonneg hε.le _)).trans ?_
  calc
    _ = C * (ε ^ (m + 2) * (if m = 1 then 1 else (ε ^ (-1 / 128 : ℝ)) ^ (8 * m))) *
        ε⁻¹ ^ r := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale hC)
      (pow_nonneg (inv_nonneg.mpr hε.le) _)

/-- The higher fast potential sum has the same uniform scale as its summands.
Taking one, two or three radial slots gives respectively the scales for the
velocity correction and its first two radial derivatives. -/
theorem abs_iteratedFDerivWithin_inwardTraceHigherFast_le
    {a ε C : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hC : 0 ≤ C)
    {G : ℕ → InwardTracePoint → ℝ} (M : ℕ)
    {z : ℝ × InwardTraceParameters} (hz : a ≤ z.1)
    (r n : ℕ) (v : Fin n → InwardTraceParameters) (hv : ∀ i, ‖v i‖ ≤ 1)
    (hG : ∀ m, 1 ≤ m → m ≤ M + 1 →
      ContDiffOn ℝ ∞ (G m) ((Ici a ×ˢ (univ : Set ℝ)) ×ˢ univ))
    (hjet : ∀ m, 1 ≤ m → m ≤ M + 1 →
      ‖iteratedFDerivWithin ℝ (r + n) (G m) ((Ici a ×ˢ (univ : Set ℝ)) ×ˢ univ)
        ((z.1, ε⁻¹ * (z.1 - 1)), z.2)‖ ≤
        C * (if m = 1 then 1 else (ε ^ (-1 / 128 : ℝ)) ^ (8 * m))) :
    |iteratedFDerivWithin ℝ (r + n)
      (fun b ↦ ∑ k ∈ Finset.range (M + 1),
        ε ^ (k + 1 + 2) * inwardTraceMixedEval ε (G (k + 1)) b)
      (Ici a ×ˢ univ) z (Fin.append (fun _ : Fin r ↦ (1, 0)) (fun i ↦ (0, v i)))| ≤
      (M + 1 : ℕ) * (C * ε ^ 3 * ε⁻¹ ^ r) := by
  let s : Set (ℝ × InwardTraceParameters) := Ici a ×ˢ univ
  have hs : UniqueDiffOn ℝ s := (uniqueDiffOn_Ici a).prod uniqueDiffOn_univ
  have hzs : z ∈ s := ⟨hz, mem_univ _⟩
  let w : Fin (r + n) → ℝ × InwardTraceParameters :=
    Fin.append (fun _ : Fin r ↦ (1, 0)) (fun i ↦ (0, v i))
  let E (k : ℕ) := inwardTraceMixedEval ε (G (k + 1))
  have hord (k : ℕ) (hk : k ∈ Finset.range (M + 1)) : k + 1 ≤ M + 1 :=
    Nat.succ_le_of_lt (Finset.mem_range.mp hk)
  have hd (k : ℕ) (hk : k ∈ Finset.range (M + 1)) : ContDiffOn ℝ ∞ (E k) s :=
    (hG (k + 1) (Nat.succ_pos k) (hord k hk)).comp
      ((contDiff_fst.prodMk (contDiff_const.mul (contDiff_fst.sub contDiff_const))).prodMk
        contDiff_snd).contDiffOn (fun b hb ↦ ⟨⟨hb.1, mem_univ _⟩, mem_univ _⟩)
  have ht (k : ℕ) (hk : k ∈ Finset.range (M + 1)) :
      ContDiffWithinAt ℝ (r + n : ℕ) (E k) s z := ((hd k hk) z hzs).of_le (by simp)
  have hl (k : ℕ) (hk : k ∈ Finset.range (M + 1)) :
      ‖(iteratedFDerivWithin ℝ (r + n) (fun b ↦ ε ^ (k + 1 + 2) * E k b) s z) w‖ ≤
        C * ε ^ 3 * ε⁻¹ ^ r := by
    change ‖(iteratedFDerivWithin ℝ (r + n) (ε ^ (k + 1 + 2) • E k) s z) w‖ ≤ _
    rw [iteratedFDerivWithin_const_smul_apply (ht k hk) hs hzs,
      smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (pow_nonneg hε.le _)]
    exact abs_weighted_iteratedFDerivWithin_inwardTraceMixedEval_le hε hε₁ hC
      (hG _ (Nat.succ_pos k) (hord k hk)) hz r n _ (Nat.succ_pos k) v hv
      (hjet _ (Nat.succ_pos k) (hord k hk))
  change |iteratedFDerivWithin ℝ (r + n)
    (fun b ↦ ∑ k ∈ Finset.range (M + 1), ε ^ (k + 1 + 2) * E k b) s z w| ≤ _
  rw [iteratedFDerivWithin_fun_sum_apply hs hzs
    (fun k hk ↦ contDiffWithinAt_const.mul (ht k hk)), sum_apply]
  calc
    _ ≤ ∑ k ∈ Finset.range (M + 1),
        |iteratedFDerivWithin ℝ (r + n) (fun b ↦ ε ^ (k + 1 + 2) * E k b) s z w| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range (M + 1), C * ε ^ 3 * ε⁻¹ ^ r :=
      Finset.sum_le_sum fun k hk ↦ by simpa only [Real.norm_eq_abs] using hl k hk
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The physical fast potential uses the finite sum through fast degree M+1. -/
@[expose] noncomputable def inwardTraceFastPotential (M : ℕ) (ε : ℝ)
    (G : ℕ → InwardTracePoint → ℝ) (z : ℝ × InwardTraceParameters) : ℝ :=
  ∑ j ∈ Finset.range (M + 2), ε ^ (j + 2) * inwardTraceMixedEval ε (G j) z

/-- The physical fast potential has the joint axial leading term and a
remainder with one additional power of epsilon. The same contraction
handles the velocity and both radial derivatives, by taking one, two and
three radial slots respectively. -/
theorem abs_iteratedFDerivWithin_inwardTraceFastPotential_sub_axial_le
    {a ε C : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hC : 0 ≤ C)
    {G : ℕ → InwardTracePoint → ℝ} (M : ℕ)
    {z : ℝ × InwardTraceParameters} (hz : a ≤ z.1)
    (r n : ℕ) (v : Fin n → InwardTraceParameters) (hv : ∀ i, ‖v i‖ ≤ 1)
    (hG : ∀ m ≤ M + 1, ContDiffOn ℝ ∞ (G m) ((Ici a ×ˢ (univ : Set ℝ)) ×ˢ univ))
    (hjet : ∀ m ≤ M + 1,
      ‖iteratedFDerivWithin ℝ (r + n) (G m) ((Ici a ×ˢ (univ : Set ℝ)) ×ˢ univ)
        ((z.1, ε⁻¹ * (z.1 - 1)), z.2)‖ ≤
        C * (if m ≤ 1 then 1 else (ε ^ (-1 / 128 : ℝ)) ^ (8 * m))) :
    let D := iteratedFDerivWithin ℝ (r + n) (G 0) ((Ici a ×ˢ (univ : Set ℝ)) ×ˢ univ)
      ((z.1, ε⁻¹ * (z.1 - 1)), z.2)
    |iteratedFDerivWithin ℝ (r + n) (inwardTraceFastPotential M ε G) (Ici a ×ˢ univ) z
        (Fin.append (fun _ : Fin r ↦ (1, 0)) (fun i ↦ (0, v i))) -
      ε ^ 2 * ε⁻¹ ^ r * D (Fin.append (fun _ : Fin r ↦ ((0, 1), 0)) (fun i ↦ ((0, 0), v i)))| ≤
      ((r + n : ℕ) + (M + 1 : ℕ)) * C * ε ^ 3 * ε⁻¹ ^ r := by
  intro D
  let s : Set (ℝ × InwardTraceParameters) := Ici a ×ˢ univ
  have hs : UniqueDiffOn ℝ s := (uniqueDiffOn_Ici a).prod uniqueDiffOn_univ
  have hzs : z ∈ s := ⟨hz, mem_univ _⟩
  let w := Fin.append (fun _ : Fin r ↦ ((1, 0) : ℝ × InwardTraceParameters))
    (fun i ↦ (0, v i))
  let x := Fin.append (fun _ : Fin r ↦ (((0, 1), 0) : InwardTracePoint))
    (fun i ↦ ((0, 0), v i))
  let E (m : ℕ) := inwardTraceMixedEval ε (G m)
  let T := fun b ↦ ∑ k ∈ Finset.range (M + 1), ε ^ (k + 1 + 2) * E (k + 1) b
  have hE (m : ℕ) (hm : m ≤ M + 1) : ContDiffOn ℝ ∞ (E m) s :=
    (hG m hm).comp
      ((contDiff_fst.prodMk (contDiff_const.mul (contDiff_fst.sub contDiff_const))).prodMk
        contDiff_snd).contDiffOn (fun b hb ↦ ⟨⟨hb.1, mem_univ _⟩, mem_univ _⟩)
  have hT : ContDiffOn ℝ ∞ T s :=
    ContDiffOn.sum fun k hk ↦ contDiffOn_const.mul
      (hE _ (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))
  have hp : inwardTraceFastPotential M ε G = (ε ^ 2 • E 0) + T := by
    funext b
    rw [inwardTraceFastPotential, Finset.sum_range_succ']
    change T b + ε ^ 2 * E 0 b = ε ^ 2 * E 0 b + T b
    exact add_comm _ _
  have hEd : ContDiffWithinAt ℝ (r + n : ℕ) (E 0) s z :=
    ((hE 0 (Nat.zero_le _)) z hzs).of_le (by simp)
  have hTd : ContDiffWithinAt ℝ (r + n : ℕ) T s z := (hT z hzs).of_le (by simp)
  have hsplit :
      iteratedFDerivWithin ℝ (r + n) (inwardTraceFastPotential M ε G) s z w =
      ε ^ 2 * iteratedFDerivWithin ℝ (r + n) (E 0) s z w + iteratedFDerivWithin ℝ (r + n) T s z w := by
    have hsEd : ContDiffWithinAt ℝ (r + n : ℕ) (ε ^ 2 • E 0) s z :=
      contDiffWithinAt_const.mul hEd
    rw [hp, iteratedFDerivWithin_add_apply hsEd hTd hs hzs,
      iteratedFDerivWithin_const_smul_apply hEd hs hzs, add_apply, smul_apply, smul_eq_mul]
  have hD : ‖D‖ ≤ C := by simpa only [D, Nat.zero_le, ite_true, mul_one] using hjet 0 (Nat.zero_le _)
  have hlead := abs_normalized_inwardTraceMixedEval_sub_axial_le hε hε₁
    (hG 0 (Nat.zero_le _)) hz r n v hv
  change |ε ^ r * iteratedFDerivWithin ℝ (r + n) (E 0) s z w - D x| ≤ _ at hlead
  have hinv : ε⁻¹ ^ r * ε ^ r = 1 := by rw [← mul_pow, inv_mul_cancel₀ hε.ne', one_pow]
  have heq :
      ε ^ 2 * iteratedFDerivWithin ℝ (r + n) (E 0) s z w - ε ^ 2 * ε⁻¹ ^ r * D x =
        (ε ^ 2 * ε⁻¹ ^ r) *
          (ε ^ r * iteratedFDerivWithin ℝ (r + n) (E 0) s z w - D x) := by
    rw [mul_sub, ← mul_assoc (ε ^ 2 * ε⁻¹ ^ r),
      mul_assoc (ε ^ 2) (ε⁻¹ ^ r) (ε ^ r), hinv, mul_one]
  have htail : |iteratedFDerivWithin ℝ (r + n) T s z w| ≤ (M + 1 : ℕ) * (C * ε ^ 3 * ε⁻¹ ^ r) := by
    apply abs_iteratedFDerivWithin_inwardTraceHigherFast_le hε hε₁ hC M hz r n v hv
    · exact fun m _ hm ↦ hG m hm
    · intro m hm hm'
      simpa only [show (m ≤ 1) = (m = 1) from propext ⟨fun h ↦ le_antisymm h hm,
        fun h ↦ h.le⟩] using hjet m hm'
  change |iteratedFDerivWithin ℝ (r + n) (inwardTraceFastPotential M ε G) s z w -
    ε ^ 2 * ε⁻¹ ^ r * D x| ≤ _
  rw [hsplit, add_sub_right_comm, heq]
  have hfac : 0 ≤ ε ^ 2 * ε⁻¹ ^ r :=
    mul_nonneg (sq_nonneg ε) (pow_nonneg (inv_nonneg.mpr hε.le) _)
  have hlead' : |(ε ^ 2 * ε⁻¹ ^ r) *
      (ε ^ r * iteratedFDerivWithin ℝ (r + n) (E 0) s z w - D x)| ≤
      (ε ^ 2 * ε⁻¹ ^ r) * (C * (r + n : ℕ) * ε) := by
    rw [abs_mul, abs_of_nonneg hfac]
    exact mul_le_mul_of_nonneg_left (hlead.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg _)) hε.le)) hfac
  exact ((abs_add_le _ _).trans (add_le_add hlead' htail)).trans_eq (by ring)

namespace InwardSequenceStage

open SlowProfile

variable {ι : Type*} {a J D d D₁ : ι → ℝ} {aStar : ℝ} {N Λ M : ℕ}
variable {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ}
variable (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
variable {p : ∀ u k, InitialProfile (a u) (incidentLabels hN hΛ) ((P u).envelope k)}
variable {S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count)}

/-- The real oscillatory potential on the independent trace coordinates of a
singleton history. -/
@[expose] noncomputable def fastTrace (d₀ : ℕ) {u : ι}
    (T : InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count))
    (k : Fin (P u).count) (m : ℕ) (z : (ℝ × ℝ) × InwardTraceParameters) : ℝ :=
  (latticeReconstruct d₀ ((T.fast () k m).representative (z.1.1, z.2.1)) z.2.2 z.1.2).re

/-- The weighted history induction gives uniform joint jets of the real fast
potential. The short-slab estimate for the completed first correction sharpens
its nominal scale to one. Both conclusions include within-jets at the start. -/
theorem History.exists_uniform_fastTrace_jets_of_varying_starts
    (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
      (fun _ ↦ p u) c ℓ M (S u))
    (ha : ∀ u, a u ∈ Icc (1 / 2 : ℝ) 1)
    (hD : ∀ u, 1 ≤ D u) (hJ : ∀ u, 12 * D u ≤ J u) (hD₁ : ∀ u, 1 ≤ D₁ u)
    (B : ℕ → ℝ)
    (hB : ∀ u k n y, ‖iteratedFDeriv ℝ n ((P u).envelope k) y‖ ≤ B n)
    (K : ∀ u, Fin (P u).count → Set (ℝ × ℝ))
    (hfast₀ : ∀ n j b s : ℕ, ∃ C ≥ (0 : ℝ), ∀ u k m, m ≤ 2 →
      ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain (a u),
        profileSlowWeight (K u k) b s z * ((S u 0).fast () k m).jetSeminorm l w z ≤
          C * D₁ u ^ (8 * m))
    (hslow₀ : ∀ n b : ℕ, ∃ C ≥ (0 : ℝ), ∀ u l (w : List (Fin 3 × Fin 3)),
      l + w.length ≤ n → ∀ t ≥ a u, ∀ y : UnitSphere,
        |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin l
          (fun s ↦ ((S u 0).slow () 0).value (s, x)) (Ici (a u)) t) y| ≤
          C * D₁ u ^ 2 / (1 + t / D₁ u ^ 2) ^ b)
    (H₀ : ∀ u, InwardSmoothBackground (a u))
    (hE : ∀ n, 0 ≤ B n)
    (hquarter : ∀ u k (j : AngularIndex N), ∀ t ∈ Ici (a u), ∀ y,
      |angularTemporal N j * incidentAmplitude N Λ ((P u).envelope k) y *
        burgIntegral (angularDamping N Λ j) t| ≤ 1 / 4)
    (hinit : ∀ u,
      let A := incidentLabels hN hΛ
      let V := fun k (_ : ℕ) ↦ (H₀ u).chart ((P u).centers k)
        (P u).chart_pos (P u).chart_lt (P u).chart_inside
      let F := fun k ↦ (p u k).firstInwardInput
      let Gb := radialPotentialCoeff (a u) c ℓ
      let R := fun k ↦ inwardResonantKnownResidual A ℓ 2 (F k) (V k) Gb
      ∃ hR : ∀ k, RapidProfile (a u) univ (R k).representative,
        let G := fun k ↦ inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2
          (inwardAxialPotentialUpdate A.P A.d Λ 2 (F k) (V k) Gb) (V k) Gb
          (IncidentLabels.incidentTransportVelocity hN hΛ ((P u).envelope_smooth k)
            ((P u).envelope_compact k) (hquarter u k)
            ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (ha u).1) (hR k))
        S u 0 = initial (fun _ : Unit ↦ P u) (fun _ ↦ p u)
          (fun _ k ↦ G k 1) (fun _ k ↦ G k 2) (fun _ ↦ H₀ u))
    (Q : ℕ → ℕ → ℝ) (hQ : ∀ n m, 0 ≤ Q n m)
    (hheat : ∀ u n m (w : List (Fin 3 × Fin 3)), w.length ≤ n →
      ∀ t ≥ a u, ∀ y : UnitSphere,
        |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin (m + 1)
          (fun s ↦ (H₀ u).value (s, x)) (Ici (a u)) t) y| ≤ Q n m) :
    let s := fun u ↦ (Ici (a u) ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set InwardTraceParameters)
    let F := fun u r k m ↦ fastTrace P (incidentLabels hN hΛ).d (S u r) k m
    (∀ r ≤ M, ∀ u k m, m ≤ r + 2 → ContDiffOn ℝ ∞ (F u r k m) (s u)) ∧
    (∀ n j, ∃ C ≥ (0 : ℝ), ∀ u r, r ≤ M → ∀ k (z : profileDomain (a u)),
      (kappaDerivation (a u) (((S u r).slow () 0).chart ((P u).centers k)
        (P u).chart_pos (P u).chart_lt (P u).chart_inside)).jetSeminorm n j z ≤ C) ∧
    (∀ n b, ∃ C ≥ (0 : ℝ), ∀ r ≤ M, ∀ u m, m ≤ r →
      ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n →
      ∀ t ≥ a u, ∀ y : UnitSphere,
        |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin l
          (fun s ↦ ((S u r).slow () m).value (s, x)) (Ici (a u)) t) y| ≤
          C * D₁ u ^ (8 * m + 2) / (1 + t / D₁ u ^ 2) ^ b) ∧
    ∀ n, ∃ C ≥ (0 : ℝ), ∀ r ≤ M, ∀ u k z, z ∈ s u →
      (∀ m ≤ r + 2, ‖iteratedFDerivWithin ℝ n (F u r k m) (s u) z‖ ≤
        C * D₁ u ^ (8 * m)) ∧
      (z.1.1 ≤ 2 → ‖iteratedFDerivWithin ℝ n (F u r k 1) (s u) z‖ ≤ C) ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ 1 → D₁ u = ε ^ (-1 / 128 : ℝ) →
        z.1.1 ≤ 2 → z.1.2 = ε⁻¹ * (z.1.1 - 1) →
        ∀ (j l : ℕ), j + l = n →
        ∀ (v : Fin l → InwardTraceParameters), (∀ i, ‖v i‖ ≤ 1) →
          |iteratedFDerivWithin ℝ (j + l) (inwardTraceFastPotential r ε (F u r k))
            (Ici (a u) ×ˢ univ) (z.1.1, z.2)
            (Fin.append (fun _ : Fin j ↦ (1, 0)) (fun i ↦ (0, v i))) -
            ε ^ 2 * ε⁻¹ ^ j * iteratedFDerivWithin ℝ (j + l) (F u r k 0) (s u) z
              (Fin.append (fun _ : Fin j ↦ ((0, 1), 0)) (fun i ↦ ((0, 0), v i)))| ≤
            ((j + l : ℕ) + (r + 1 : ℕ)) * C * ε ^ 3 * ε⁻¹ ^ j) := by
  intro s F
  have hweighted := History.exists_uniform_weighted_jets_of_varying_starts P
    hist ha hD hJ hD₁ B hB K hfast₀ hslow₀
  have hsharp := exists_uniform_first_jets_of_varying_starts hN hΛ c ℓ P ha
    (fun u ↦ (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (ha u).1) hD hJ p H₀ S hist
    B hE hB hquarter hinit Q hQ hheat
  have hrec (r : ℕ) (hr : r ≤ M) (u : ι) (k : Fin (P u).count) (m : ℕ)
      (hm : m ≤ r + 2) :=
    (SlowProfile.rapid_representative_of_weighted_jets ((S u r).fast () k m) (K u k)
      (fun n j b w ↦ by
        obtain ⟨C, _, hF, _⟩ := hweighted n j b w
        exact ⟨C * D₁ u ^ (8 * m), fun z ↦ hF r hr u k m hm n le_rfl j le_rfl z⟩)
      ).contDiffOn_and_norm_iteratedFDerivWithin_inward_reconstruct (incidentLabels hN hΛ).d
  refine ⟨fun r hr u k m hm ↦ (hrec r hr u k m hm).1, ?_, ?_, fun n ↦ ?_⟩
  · intro n j
    obtain ⟨_, C, _, hC, hb⟩ := hsharp n j
    exact ⟨C, hC, fun u r hr k z ↦ (hb u r hr k z).1⟩
  · intro n b
    obtain ⟨C, hC, _, hb⟩ := hweighted n 0 b 0
    exact ⟨C, hC, hb⟩
  · obtain ⟨C, hC, hgeneral, _⟩ := hweighted n n 0 0
    have hsharpOrders (j : ℕ) : ∃ A ≥ (0 : ℝ), ∀ l ≤ j, ∀ u r, r ≤ M →
        ∀ k (z : profileDomain (a u)), z.val.1 ≤ 2 →
          ((S u r).fast () k 1).jetSeminorm l (j - l) z ≤ A := by
      choose A Aheat hjet using fun l : ℕ ↦ hsharp l (j - l)
      refine ⟨∑ i ∈ Finset.range (j + 1), A i, Finset.sum_nonneg (fun i _ ↦ (hjet i).1), ?_⟩
      intro l hl u r hr k z hz
      exact (((hjet l).2.2 u r hr k z).2 hz).trans
        (Finset.single_le_sum (fun i _ ↦ (hjet i).1) (Finset.mem_range_succ_iff.mpr hl))
    obtain ⟨A, hA, hfirst⟩ := hsharpOrders n
    let W := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * 3 ^ (n - i)
    have hW : 0 ≤ W := Finset.sum_nonneg fun i _ ↦ by positivity
    refine ⟨W * (C + A), mul_nonneg hW (add_nonneg hC hA), ?_⟩
    intro r hr u k z hz
    let x : profileDomain (a u) := ⟨(z.1.1, z.2.1), hz.1.1, mem_univ _⟩
    have estimate (m : ℕ) (hm : m ≤ r + 2) (G : ℝ)
        (hG : ∀ i ≤ n, ((S u r).fast () k m).jetSeminorm i (n - i) x ≤ G) :
        ‖iteratedFDerivWithin ℝ n (F u r k m) (s u) z‖ ≤ W * G := by
      refine ((hrec r hr u k m hm).2 n z hz).trans ?_
      change _ ≤ (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * 3 ^ (n - i)) * G
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
        (hG i (Finset.mem_range_succ_iff.mp hi)) (by positivity)
    have hgeneral' (m : ℕ) (hm : m ≤ r + 2) :
        ‖iteratedFDerivWithin ℝ n (F u r k m) (s u) z‖ ≤ W * (C + A) * D₁ u ^ (8 * m) := by
      refine (estimate m hm ((C + A) * D₁ u ^ (8 * m)) (fun i hi ↦ ?_)).trans_eq (by ring)
      have hb := hgeneral r hr u k m hm i hi (n - i) (Nat.sub_le n i) x
      simp only [profileSlowWeight, pow_zero, mul_one, one_mul] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hA)
        (pow_nonneg (zero_le_one.trans (hD₁ u)) _))
    have hfirst' (hz₂ : z.1.1 ≤ 2) :
        ‖iteratedFDerivWithin ℝ n (F u r k 1) (s u) z‖ ≤ W * (C + A) :=
      estimate 1 (by omega) (C + A) (fun i hi ↦
        (hfirst i hi u r hr k x hz₂).trans (le_add_of_nonneg_left hC))
    refine ⟨hgeneral', hfirst', ?_⟩
    intro ε hε hε₁ hscale hb₂ haxial j l hjl v hv
    have he : ((z.1.1, ε⁻¹ * (z.1.1 - 1)), z.2) = z := by
      obtain ⟨⟨κ, ξ⟩, y⟩ := z
      exact congrArg (fun t ↦ ((κ, t), y)) haxial.symm
    have hsm (m : ℕ) (hm : m ≤ r + 1) : ContDiffOn ℝ ∞ (F u r k m) (s u) :=
      (hrec r hr u k m (by omega)).1
    have hmix (m : ℕ) (hm : m ≤ r + 1) :
        ‖iteratedFDerivWithin ℝ (j + l) (F u r k m) (s u)
          ((z.1.1, ε⁻¹ * (z.1.1 - 1)), z.2)‖ ≤ W * (C + A) *
          (if m ≤ 1 then 1 else (ε ^ (-1 / 128 : ℝ)) ^ (8 * m)) := by
      rw [he, hjl, ← hscale]
      split_ifs with hsmall
      · rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
        · simpa only [Nat.mul_zero, pow_zero, mul_one] using hgeneral' 0 (by omega)
        · simpa only [mul_one] using hfirst' hb₂
      · exact hgeneral' m (by omega)
    have hphysical := abs_iteratedFDerivWithin_inwardTraceFastPotential_sub_axial_le
      (a := a u) (C := W * (C + A)) (G := F u r k) (z := (z.1.1, z.2)) hε hε₁
      (mul_nonneg hW (add_nonneg hC hA)) r (mem_Ici.mp hz.1.1) j l v hv hsm hmix
    rw [he] at hphysical
    exact hphysical

/-- At the matching slice, the completed history retains the exact incident
velocity for every axial argument. Its axial derivative at zero is the
prescribed phase term. -/
theorem History.fastTrace_incident_value_and_phase_of_varying_starts
    (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
      (fun _ ↦ p u) c ℓ M (S u))
    (hNlarge : 56033280 ≤ N) (u : ι) (ha₀ : 0 ≤ a u) (ha : a u < 1)
    (r : ℕ) (hr : r ≤ M) (k : Fin (P u).count) (y θ : ℝ × ℝ) :
    let f := fun b : ℝ × ℝ ↦ fastTrace P (incidentLabels hN hΛ).d (S u r) k 0 (b, y, θ)
    let Q := angularPotential N (incidentAmplitude N Λ ((P u).envelope k) y)
    (fun x ↦ inwardTraceFast f (1, x)) = qIn N Λ ((P u).envelope k) 1 y θ ∧
    inwardTraceFast f (1, 0) = fderiv ℝ Q θ (angularTime N) ∧
    fderiv ℝ (inwardTraceFast f) (1, 0) (0, 1) =
      -(angularSecond Q (angularX N Λ) θ + angularSecond Q (angularY N Λ) θ) / 4 := by
  intro f Q
  let F := (S u r).fast () k 0
  have hF : RapidProfile (a u) (univ : Set (ℝ × ℝ)) F.representative :=
    SlowProfile.rapid_representative_of_weighted_jets F univ (fun n j b w ↦ by
      obtain ⟨C, _, hC⟩ := ((hist u).bounds r hr).fast_jets n j b
      refine ⟨C, fun z ↦ ?_⟩
      have hz : 0 ≤ z.val.1 := ha₀.trans (mem_Ici.mp z.property.1)
      have h := hC () k 0 (Nat.zero_le _) n le_rfl j le_rfl z
      simp only [Nat.mul_zero, pow_zero, mul_one] at h
      rw [profileSlowWeight, Metric.infDist_zero_of_mem (mem_univ _), add_zero, one_pow, mul_one,
        abs_of_nonneg hz, mul_comm]
      exact (le_div_iff₀ (by positivity)).mp h)
  have hfull := (hF.contDiffOn_and_norm_iteratedFDerivWithin_inward_reconstruct
    (incidentLabels hN hΛ).d).1
  have hdiff (x : ℝ) : ContDiffAt ℝ ∞ f (1, x) := by
    have hslice : ContDiffOn ℝ ∞ f (Ioi (a u) ×ˢ (univ : Set ℝ)) :=
      hfull.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun b hb ↦ ⟨⟨hb.1.le, mem_univ _⟩, mem_univ _⟩)
    exact hslice.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ha, mem_univ _⟩)
  have hre (x : ℝ) : f (1, x) = 0 +
      (latticeReconstruct (incidentLabels hN hΛ).d
        ((p u k).F0 ⟨(1, y), ha.le, mem_univ _⟩) θ x).re := by
    change (latticeReconstruct _ (F.representative (1, y)) θ x).re = _
    rw [zero_add, show F.representative (1, y) = F ⟨(1, y), ha.le, mem_univ _⟩ from
      funext (F.representative_apply ⟨(1, y), ha.le, mem_univ _⟩)]
    rw [show F = (p u k).F0 from ((hist u).bounds r hr).leading () k]
  have he := inwardTraceFast_one_eq_qIn (p u k) ha.le y θ
    (fun x ↦ (hdiff x).differentiableAt (by simp)) hre
  obtain ⟨δ, _, hwave⟩ := exists_incident_wave_family (Λ := (Λ : ℝ)) (Nat.cast_le.mpr hΛ) hNlarge
  have hw := hwave ((P u).envelope k) ((P u).envelope_smooth k) ((P u).envelope_range k)
  refine ⟨he, (congrFun he 0).trans (qIn_one_zero hN hw y θ), ?_⟩
  have hfast : DifferentiableAt ℝ (inwardTraceFast f) (1, 0) :=
    (contDiffAt_const.mul (((hdiff 0).fderiv_right (m := 1) (by simp)).clm_apply
      contDiffAt_const)).differentiableAt (by norm_num)
  have hline : HasDerivAt (fun t : ℝ ↦ ((1 : ℝ), t)) (0, 1) 0 :=
    (hasDerivAt_const (0 : ℝ) (1 : ℝ)).prodMk (hasDerivAt_id' (0 : ℝ))
  have hd := (hfast.hasFDerivAt.comp_hasDerivAt 0 hline).deriv
  change deriv (fun x ↦ inwardTraceFast f (1, x)) 0 =
    fderiv ℝ (inwardTraceFast f) (1, 0) (0, 1) at hd
  rw [← hd, he]
  exact deriv_qIn_one_zero hw y θ

private theorem varying_weighted_background_power_le {ε L : ℝ} (hε : 0 ≤ ε)
    (hsmall : ε * L ^ 8 ≤ 1) (k : ℕ) :
    ε ^ (k + 1 + 2) * L ^ (8 * (k + 1) + 2) ≤ ε ^ 3 * L ^ 10 := by
  have hfactor : ε ^ (k + 1 + 2) * L ^ (8 * (k + 1) + 2) =
      (ε ^ 3 * L ^ 10) * (ε * L ^ 8) ^ k := by
    rw [show k + 1 + 2 = 3 + k by omega,
      show 8 * (k + 1) + 2 = 10 + 8 * k by omega,
      pow_add ε 3 k, pow_add L 10 (8 * k), pow_mul L 8 k, mul_pow]
    ring
  rw [hfactor]
  exact mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (by positivity) hsmall)

/-- Uniform spherical slow jets bound the higher-background trace after the
degree-zero trace is subtracted. This estimate uses the same rotation-word
constant for every start and every allowed scale. -/
theorem History.abs_scaledSphereWord_trace_sub_le_of_uniform_jets
    (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
      (fun _ ↦ p u) c ℓ M (S u))
    (ha : ∀ u, a u ≤ 1) {n : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hjet : ∀ u m, m ≤ M → ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n →
      ∀ t ≥ a u, ∀ y : UnitSphere,
        |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin l
          (fun s ↦ ((S u M).slow () m).value (s, x)) (Ici (a u)) t) y| ≤
          C * D₁ u ^ (8 * m + 2)) :
    ∀ (u : ι) (ε : ℝ), 0 ≤ ε → ε * D₁ u ^ 8 ≤ 1 →
      ∀ (w : List (Fin 3 × Fin 3)), w.length ≤ n → ∀ y : UnitSphere,
        |scaledSphereWord (J u) w (fun x ↦
          (∑ m ∈ Finset.range (M + 1), ε ^ (m + 2) * ((S u M).slow () m).value (1, x)) -
          ε ^ 2 * ((S u 0).slow () 0).value (1, x)) y| ≤
          (M : ℝ) * C * ε ^ 3 * D₁ u ^ 10 := by
  intro u ε hε hsmall w hw y
  let H (m : ℕ) (x : Space) := ((S u M).slow () m).value (1, x)
  let F (k : ℕ) (x : Space) := ε ^ (k + 1 + 2) * H (k + 1) x
  have hH (m : ℕ) : ContDiff ℝ ∞ (H m) := ((S u M).slow () m).smooth.comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun x ↦ ⟨ha u, mem_univ x⟩)
  have hF (k : ℕ) : ContDiff ℝ ∞ (F k) := contDiff_const.mul (hH (k + 1))
  have hzero := ((hist u).agree_completed (fun _ : Unit ↦ P u) (Nat.zero_le M) le_rfl).2 () 0 le_rfl
  have hsplit : (fun x : UnitSphere ↦
      (∑ m ∈ Finset.range (M + 1), ε ^ (m + 2) * H m x) -
        ε ^ 2 * ((S u 0).slow () 0).value (1, x)) =
      (fun x : UnitSphere ↦ ∑ k ∈ Finset.range M, F k x) := by
    funext x
    rw [← hzero, Finset.sum_range_succ']
    change (∑ k ∈ Finset.range M, F k x) + ε ^ 2 * H 0 x -
      ε ^ 2 * H 0 x = _
    exact add_sub_cancel_right _ _
  change |scaledSphereWord (J u) w (fun x ↦
    (∑ m ∈ Finset.range (M + 1), ε ^ (m + 2) * H m x) -
      ε ^ 2 * ((S u 0).slow () 0).value (1, x)) y| ≤ _
  rw [hsplit, scaledSphereWord_restrict (J u) w (ContDiff.sum (fun k _ ↦ hF k)),
    scaledAngularWord_finset_sum (Finset.range M) (J u) w (fun k _ ↦ hF k)]
  have hterm (k : ℕ) (hk : k ∈ Finset.range M) :
      |scaledAngularWord (J u) w (F k) y| ≤ C * (ε ^ 3 * D₁ u ^ 10) := by
    have hm : k + 1 ≤ M := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    have hj : |scaledSphereWord (J u) w (fun x ↦ H (k + 1) x) y| ≤
        C * D₁ u ^ (8 * (k + 1) + 2) := by
      simpa only [H, iteratedDerivWithin_zero, pow_zero, div_one] using
        hjet u (k + 1) hm 0 w (by simpa only [Nat.zero_add] using hw) 1 (ha u) y
    rw [show F k = (fun x ↦ ε ^ (k + 1 + 2) * H (k + 1) x) from rfl,
      scaledAngularWord_const_mul (J u) _ w (hH (k + 1)), abs_mul,
      abs_of_nonneg (pow_nonneg hε _)]
    rw [scaledSphereWord_restrict (J u) w (hH (k + 1))] at hj
    calc
      _ ≤ ε ^ (k + 1 + 2) * (C * D₁ u ^ (8 * (k + 1) + 2)) :=
        mul_le_mul_of_nonneg_left hj (pow_nonneg hε _)
      _ = C * (ε ^ (k + 1 + 2) * D₁ u ^ (8 * (k + 1) + 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (varying_weighted_background_power_le hε hsmall k) hC
  calc
    _ ≤ ∑ k ∈ Finset.range M, |scaledAngularWord (J u) w (F k) y| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range M, C * (ε ^ 3 * D₁ u ^ 10) := Finset.sum_le_sum hterm
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- At the paper scale, every higher slow potential retains more than two powers of epsilon after
its coefficient growth is included. -/
theorem weighted_slowTrace_power_le {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) :
    ε ^ (m + 2) * (ε ^ (-1 / 128 : ℝ)) ^ (8 * m + 2) ≤
      ε ^ (2 : ℕ) * ε ^ (59 / 64 : ℝ) := by
  rw [inward_trace_power_mul_scale_eq hε, ← Real.rpow_natCast ε 2, ← Real.rpow_add hε]
  apply Real.rpow_le_rpow_of_exponent_ge hε hε₁
  push_cast
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  linarith only [hmr]

/-- At the paper scale the spherical trace separates the exact first heat contribution and a
remainder of order epsilon to the power 189/64, uniformly in the start and in the allowed rotation
words. -/
theorem History.abs_scaledSphereWord_trace_sub_initial_le_of_varying_starts
    {ε : ι → ℝ} (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hscale : ∀ u, D₁ u = ε u ^ (-1 / 128 : ℝ))
    (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
      (fun _ ↦ p u) c ℓ M (S u))
    (ha : ∀ u, a u ≤ 1) {n : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (H₀ : ∀ u, InwardSmoothBackground (a u))
    {F₁ F₂ : ∀ u, Fin (P u).count → SlowProfile (a u)}
    (hinit : ∀ u, S u 0 = initial (fun _ : Unit ↦ P u) (fun _ ↦ p u)
      (fun _ ↦ F₁ u) (fun _ ↦ F₂ u) (fun _ ↦ H₀ u))
    (hjet : ∀ u m, m ≤ M → ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n →
      ∀ t ≥ a u, ∀ y : UnitSphere,
        |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin l
          (fun s ↦ ((S u M).slow () m).value (s, x)) (Ici (a u)) t) y| ≤
          C * D₁ u ^ (8 * m + 2)) :
    ∀ u (w : List (Fin 3 × Fin 3)), w.length ≤ n → ∀ y : UnitSphere,
      |scaledSphereWord (J u) w (fun x ↦
        (∑ m ∈ Finset.range (M + 1), ε u ^ (m + 2) * ((S u M).slow () m).value (1, x)) -
        ε u ^ 2 * (H₀ u).value (1, x)) y| ≤
        (M : ℝ) * C * (ε u ^ 2 * ε u ^ (59 / 64 : ℝ)) := by
  intro u w hw y
  have hsmall : ε u * D₁ u ^ (8 : ℕ) ≤ 1 := by
    rw [hscale u]
    conv_lhs => enter [1]; rw [← pow_one (ε u)]
    rw [inward_trace_power_mul_scale_eq (hε u) 1 8]
    exact Real.rpow_le_one (hε u).le (hε₁ u) (by norm_num)
  have hzero : (S u 0).slow () 0 = H₀ u := by
    rw [← ((hist u).agree_completed (fun _ : Unit ↦ P u) (Nat.zero_le M) le_rfl).2 () 0 le_rfl]
    exact (hist u).slow_zero_eq_initial (hinit u) ()
  have hb := History.abs_scaledSphereWord_trace_sub_le_of_uniform_jets P hist ha hC hjet
    u (ε u) (hε u).le hsmall w hw y
  rw [hzero, hscale u, mul_assoc ((M : ℝ) * C)] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (by
    simpa only [Nat.reduceAdd, Nat.reduceMul] using weighted_slowTrace_power_le (hε u) (hε₁ u)
      (m := 1) le_rfl) (mul_nonneg (Nat.cast_nonneg M) hC))

/-- Uniform spherical history estimates transfer to mixed derivatives of the
actual slow packet potential. A positive time derivative of order zero in
the expansion has scale one, as supplied by the first heat solution. -/
theorem exists_uniform_mixed_chartSlowTrace_jets
    (hD : ∀ u, 1 ≤ D u) (hJ : ∀ u, 12 * D u ≤ J u)
    (hD₁ : ∀ u, 1 ≤ D₁ u)
    (hjet : ∀ N, ∃ C ≥ (0 : ℝ), ∀ u m, m ≤ M →
      ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ N →
      ∀ t ≥ a u, ∀ x : UnitSphere,
        |scaledSphereWord (J u) w (fun z ↦ iteratedDerivWithin l
          (fun s ↦ ((S u M).slow () m).value (s, z)) (Ici (a u)) t) x| ≤
          C * D₁ u ^ (8 * m + 2))
    (hheat : ∀ N, ∃ C ≥ (0 : ℝ), ∀ u l, 1 ≤ l →
      ∀ (w : List (Fin 3 × Fin 3)), l + w.length ≤ N →
      ∀ t ≥ a u, ∀ x : UnitSphere,
        |scaledSphereWord (J u) w (fun z ↦ iteratedDerivWithin l
          (fun s ↦ ((S u M).slow () 0).value (s, z)) (Ici (a u)) t) x| ≤ C) :
    ∀ n l, ∃ C ≥ (0 : ℝ), ∀ u (k : Fin (P u).count) m, m ≤ M →
      ∀ t ≥ a u, ∀ y : ℝ × ℝ,
        let X := ‖iteratedFDeriv ℝ n (fun z ↦ iteratedDerivWithin l
          (fun s ↦ inwardChartSlowPotential ((P u).centers k) (J u)
            (P u).chart_pos (P u).chart_lt
            (fun q ↦ (((S u M).slow () m).value q : ℂ)) (s, z)) (Ici (a u)) t) y‖
        X ≤ C * (if m = 0 ∧ 1 ≤ l then 1 else D₁ u ^ (8 * m + 2)) ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ 1 → D₁ u = ε ^ (-1 / 128 : ℝ) →
          (1 ≤ l → ε ^ (m + 2) * X ≤ C * ε ^ 2) ∧
          (1 ≤ m → ε ^ (m + 2) * X ≤ C * (ε ^ 2 * ε ^ (59 / 64 : ℝ)))) := by
  intro n l
  obtain ⟨A, hA, hgeneral⟩ := hjet (l + n)
  obtain ⟨B, hB, hfirst⟩ := hheat (l + n)
  obtain ⟨K, hK, hpull⟩ :=
    exists_norm_iteratedFDeriv_iteratedDerivWithin_inwardChartSlowPotential_le n
  refine ⟨K * (A + B), mul_nonneg hK (add_nonneg hA hB), ?_⟩
  intro u k m hm t ht y X
  let H := (S u M).slow () m
  let U := fun x : UnitSphere ↦ iteratedDerivWithin l (fun s ↦ H.value (s, x)) (Ici (a u)) t
  let V := if m = 0 ∧ 1 ≤ l then 1 else D₁ u ^ (8 * m + 2)
  have hsup : scaledSphereWordSup (J u) n U
      (sphereNormalize (frameChart ((P u).centers k) (J u) y)) ≤ (A + B) * V := by
    apply csSup_le
    · exact ⟨_, [], Nat.zero_le _, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      have hw' : l + w.length ≤ l + n := Nat.add_le_add_left hw l
      by_cases hz : m = 0 ∧ 1 ≤ l
      · have he := hfirst u l hz.2 w hw' t ht (sphereNormalize (frameChart ((P u).centers k) (J u) y))
        have hU : U = (fun x : UnitSphere ↦ iteratedDerivWithin l
            (fun s ↦ ((S u M).slow () 0).value (s, x)) (Ici (a u)) t) := by
          simp only [U, H, hz.1]
        rw [hU]
        exact he.trans (by simp only [V, ite_eq_left hz, mul_one]; exact le_add_of_nonneg_left hA)
      · have he := hgeneral u m hm l w hw' t ht
          (sphereNormalize (frameChart ((P u).centers k) (J u) y))
        exact he.trans (by
          rw [show V = D₁ u ^ (8 * m + 2) by simp only [V, ite_eq_right hz]]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB)
            (pow_nonneg (zero_le_one.trans (hD₁ u)) _))
  have hX : X ≤ (K * (A + B)) * V := by
    refine (hpull ((P u).centers k) (hD u) (hJ u) H.smooth
      (fun _ _ _ ↦ rfl) l t ht y).trans ?_
    exact (mul_le_mul_of_nonneg_left hsup hK).trans_eq (mul_assoc _ _ _).symm
  refine ⟨hX, fun ε hε hε₁ hscale ↦ ?_⟩
  have hconst := mul_nonneg hK (add_nonneg hA hB)
  have hpos (hm₁ : 1 ≤ m) : ε ^ (m + 2) * X ≤ (K * (A + B)) * (ε ^ 2 * ε ^ (59 / 64 : ℝ)) := by
    have hV : V = (ε ^ (-1 / 128 : ℝ)) ^ (8 * m + 2) := by
      simp [V, show m ≠ 0 by omega, hscale]
    calc
      _ ≤ ε ^ (m + 2) * ((K * (A + B)) * V) :=
        mul_le_mul_of_nonneg_left hX (pow_nonneg hε.le _)
      _ = (K * (A + B)) * (ε ^ (m + 2) * V) := by ring
      _ ≤ _ := by rw [hV]; exact mul_le_mul_of_nonneg_left (weighted_slowTrace_power_le hε hε₁ hm₁) hconst
  refine ⟨fun hl ↦ ?_, hpos⟩
  by_cases hm₀ : m = 0
  · have hV : V = 1 := by simp [V, hm₀, hl]
    simpa only [hm₀, Nat.zero_add, hV, mul_one, mul_comm] using
      (mul_le_mul_of_nonneg_left hX (pow_nonneg hε.le (m + 2)))
  · exact (hpos (by omega)).trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (sq_nonneg ε)
        (Real.rpow_le_one hε.le hε₁ (by norm_num))) hconst)

end InwardSequenceStage


end NLW
