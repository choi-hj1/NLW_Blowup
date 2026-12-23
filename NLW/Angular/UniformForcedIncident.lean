module

public import NLW.Angular.ProfileDivision
public import NLW.Angular.LineRapid
public import NLW.Angular.ProfileSeminorm

import NLW.Angular.UniformForcedWave
import NLW.Angular.UniformIncidentCover
import NLW.Angular.UniformLineSource
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform estimates for forced incident line profiles

The residual normalization contributes the quadratic damping scale. For fixed
incident frequencies, the Burgers evolution and extraction on the primitive
cover preserve any positive scalar loss in the nonzero-pair residual.
-/

public section

open Set
open scoped BigOperators ContDiff

namespace NLW

local notation "WavePoint" => ℝ × (ℝ × ℝ) × ℝ
local notation "Slab[" a "]" => Set.prod (Ici a) (univ : Set ((ℝ × ℝ) × ℝ))

private theorem forcedBurgWave_smul_source (b n a : ℝ) (v : ℝ × ℝ)
    (A : ℝ × ℝ → ℝ) (r : ℝ) (g : WavePoint → ℝ) :
    forcedBurgWave b n a v A (r • g) = r • forcedBurgWave b n a v A g := by
  funext p
  simp only [forcedBurgWave, forcedBurgCharacteristic, dampedIntegral,
    Pi.smul_apply, smul_eq_mul]
  rw [← mul_div_assoc, ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  ring

private theorem exists_uniform_positive_scale_forcedBurgWave_le
    {d ν : ℝ} (hd : 0 < d) (v : ℝ × ℝ) (B : ℕ → ℝ) (m b c : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ {a L : ℝ} {A : ℝ × ℝ → ℝ} {g : WavePoint → ℝ}
      {S : Set (ℝ × ℝ)}, a ∈ Icc (1 / 2 : ℝ) 1 → 0 < L → ContDiff ℝ ∞ A →
      (∀ k y, ‖iteratedFDeriv ℝ k A y‖ ≤ B k) →
      (∀ t ≥ a, ∀ y, |ν * A y * burgIntegral d t| ≤ 1 / 4) →
      ContDiffOn ℝ ∞ g Slab[a] →
      (∀ k ≤ m, ∀ p ∈ Slab[a], profileSlowWeight S (b + c + c) c (p.1, p.2.1) *
        ‖iteratedFDerivWithin ℝ k g Slab[a] p‖ ≤ L) →
      ∀ p ∈ Slab[a], profileSlowWeight S b c (p.1, p.2.1) *
        ‖iteratedFDerivWithin ℝ m (forcedBurgWave d ν a v A g) Slab[a] p‖ ≤ K * L := by
  obtain ⟨K, hK, hwave⟩ :=
    exists_uniform_weighted_iteratedFDerivWithin_forcedBurgWave_le (n := ν) hd v B m b c
  refine ⟨K, hK, ?_⟩
  intro a L A g S ha hL hA hB hquarter hg hjets p hp
  have hD : UniqueDiffOn ℝ Slab[a] := (uniqueDiffOn_Ici a).prod uniqueDiffOn_univ
  have heq := forcedBurgWave_smul_source d ν a v A L⁻¹ g
  have hsmall (t : ℝ) (ht : t ∈ Ici a) (y : ℝ × ℝ) :=
    (hquarter t ht y).trans_lt (by norm_num : (1 : ℝ) / 4 < 1)
  have hU : ContDiffOn ℝ ∞ (forcedBurgWave d ν a v A g) Slab[a] :=
    contDiffOn_forcedBurgWave (convex_Ici a) (uniqueDiffOn_Ici a)
      (mem_Ici.mpr (le_refl a)) hA hg hsmall (κ₀ := a) (v := v)
  have hg' : ContDiffOn ℝ ∞ (fun q ↦ L⁻¹ • g q) Slab[a] := hg.const_smul _
  have hjets' (k : ℕ) (hk : k ≤ m) (q : WavePoint) (hq : q ∈ Slab[a]) :
      profileSlowWeight S (b + c + c) c (q.1, q.2.1) *
        ‖iteratedFDerivWithin ℝ k (L⁻¹ • g) Slab[a] q‖ ≤ 1 := by
    rw [iteratedFDerivWithin_const_smul_apply ((hg q hq).of_le (by simp)) hD hq,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL), mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (hjets k hk q hq) (inv_nonneg.mpr hL.le)).trans_eq
      (inv_mul_cancel₀ hL.ne')
  have hout := hwave (g := L⁻¹ • g) ha (le_refl (1 : ℝ)) hA hB hquarter hg' hjets' p hp
  rw [heq, iteratedFDerivWithin_const_smul_apply ((hU p hp).of_le (by simp)) hD hp,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL), mul_left_comm, mul_one] at hout
  have hres := mul_le_mul_of_nonneg_left hout hL.le
  simpa only [← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul, mul_comm L K] using hres

namespace IncidentLabels

variable {N Λ : ℕ} (labels : IncidentLabels N Λ)

/-- For fixed frequencies, joint within jets of the actual incident wave have a
uniform bound on the closed half-space. The residual normalization costs Λ²,
and the two spatial translations each cost c extra time powers. The envelope
hypothesis bounds the jets of the physical amplitude, including order zero.
Together with the quarter strip it supplies the characteristic bounds. -/
theorem exists_uniform_weighted_joint_jet_incidentLineWave_le
    (hN : 0 < N) (hΛ : 0 < Λ) (B : ℕ → ℝ) (m b c : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ {a L φ : ℝ} {lam : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
      (R : SlowProfile a) (i : AngularIndex N),
      a ∈ Icc (1 / 2 : ℝ) 1 → 0 < L → ContDiff ℝ ∞ lam →
      (∀ k y, ‖iteratedFDeriv ℝ k (incidentAmplitude N Λ lam) y‖ ≤ B k) →
      (∀ t ≥ a, ∀ y,
        |angularTemporal N i * incidentAmplitude N Λ lam y *
          burgIntegral (angularDamping N Λ i) t| ≤ 1 / 4) →
      (∀ n j, n + j ≤ m → ∀ z : profileDomain a,
        profileSlowWeight S (b + c + c) c z * R.jetSeminorm n j z ≤ L) →
      ∀ p ∈ Slab[a], profileSlowWeight S b c (p.1, p.2.1) *
        ‖iteratedFDerivWithin ℝ m (labels.incidentLineWave i a φ lam R.representative)
          Slab[a] p‖ ≤ K * ((Λ : ℝ) ^ 2 * L) := by
  classical
  have hΛpos : (0 : ℝ) < Λ := Nat.cast_pos.mpr hΛ
  have hd (i : AngularIndex N) : 0 < angularDamping N Λ i :=
    (div_pos (pow_pos hΛpos 2) (by norm_num)).trans_le
      (angular_damping_bounds hN Λ i).1
  choose C hC hest using fun i : AngularIndex N ↦
    exists_uniform_positive_scale_forcedBurgWave_le (ν := angularTemporal N i)
      (hd i) (incidentVelocity N Λ i) B m b c
  refine ⟨((2 : ℝ) ^ m * 5) * ∑ i, C i,
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hC i), ?_⟩
  intro a L φ lam S R i ha hL hlam hB hquarter hR p hp
  let G := lineForcing (labels.primitiveGenerator i) (labels.primitiveMultiplicity i) φ
    (labels.incidentLineSource i R.representative)
  let M : ℝ := (2 : ℝ) ^ m * 5 * ((Λ : ℝ) ^ 2 * L)
  have hM : 0 < M := by dsimp only [M]; positivity
  have hA : ContDiff ℝ ∞ (incidentAmplitude N Λ lam) :=
    (contDiff_const.mul hlam).div_const _
  have hG : ContDiffOn ℝ ∞ G Slab[a] := labels.contDiffOn_incidentLineSource i R φ
  have hGj (k : ℕ) (hk : k ≤ m) (q : WavePoint) (hq : q ∈ Slab[a]) :
      profileSlowWeight S (b + c + c) c (q.1, q.2.1) *
        ‖iteratedFDerivWithin ℝ k G Slab[a] q‖ ≤ M := by
    let z : profileDomain a := ⟨(q.1, q.2.1), hq.1, mem_univ _⟩
    have hj := uniform_weighted_joint_jet_incidentLineSource_le_damping_scale
      (ι := Unit) (U := fun _ ↦ univ) (S := fun _ ↦ S)
      (fun _ ↦ labels) (fun _ ↦ R) (C := 1) (L := fun _ ↦ L) k (b + c + c) c
      (fun n j h _ w _ ↦ by simpa only [one_mul] using hR n j (h.trans_le hk) w)
      () i φ z (mem_univ _) q.2.2
    simp only [mul_one] at hj
    refine hj.trans ?_
    calc
      _ = (2 : ℝ) ^ k * (5 * ((Λ : ℝ) ^ 2 * L)) := by ring
      _ ≤ M := by
        unfold M
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (by positivity)
  have h := hest i ha hM hA hB hquarter hG hGj p hp
  calc
    _ ≤ C i * M := h
    _ ≤ (∑ r, C r) * M := mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun r _ ↦ hC r) (Finset.mem_univ i)) hM.le
    _ = _ := by unfold M; ring


private theorem rapid_representative_of_weighted_jet_bounds {a L : ℝ}
    {S : Set (ℝ × ℝ)} (R : SlowProfile a) (C : ℕ → ℕ → ℕ → ℝ)
    (hR : ∀ n j b c (z : profileDomain a),
      profileSlowWeight S b c z * R.jetSeminorm n j z ≤ C (n + j) b c * L) :
    RapidProfile a S R.representative := by
  refine ⟨R.locallyRapid_representative.contDiffOn, fun n j b c ↦ ⟨C (n + j) b c * L, ?_⟩⟩
  intro z hz q
  let w : profileDomain a := ⟨z, hz⟩
  have hq := (R.summable_jetSeminorm n j w).le_tsum q
    (fun r _ ↦ mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_lattice_weight r)) _)
      (norm_nonneg _))
  rw [mul_comm (latticeWeight q ^ j), mul_assoc]
  exact (mul_le_mul_of_nonneg_left hq
    (zero_le_one.trans (one_le_profile_slow_weight S b c z))).trans (hR n j b c w)

/-- The actual zero-data incident line solution preserves the rapid weighted
slow jet seminorms of the nonzero-pair residual, with loss Λ² times the input
scale. The bound holds at the initial slice and uniformly in every incident
index, phase, reference set, and envelope with the prescribed physical
amplitude jet bounds and quarter-strip condition. The constants are chosen
before the residual and scale. Taking the scale to be any power of a positive
D₁ preserves the same power in the output. -/
theorem exists_uniform_weighted_jet_seminorm_incidentLineSolution_le
    (hN : 0 < N) (hΛ : 0 < Λ) (B : ℕ → ℝ) (C : ℕ → ℕ → ℕ → ℝ) :
    ∃ K : ℕ → ℕ → ℕ → ℕ → ℝ, (∀ n j b c, 0 ≤ K n j b c) ∧
      ∀ {a L : ℝ} {lam : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
        (R : SlowProfile a) (i : AngularIndex N) (φ : ℝ),
        a ∈ Icc (1 / 2 : ℝ) 1 → 0 < L → ContDiff ℝ ∞ lam →
        (∀ k y, ‖iteratedFDeriv ℝ k (incidentAmplitude N Λ lam) y‖ ≤ B k) →
        (∀ t ≥ a, ∀ y,
          |angularTemporal N i * incidentAmplitude N Λ lam y *
            burgIntegral (angularDamping N Λ i) t| ≤ 1 / 4) →
        (∀ n j b c (z : profileDomain a),
          profileSlowWeight S b c z * R.jetSeminorm n j z ≤ C (n + j) b c * L) →
        ∃ hU : RapidProfile a S (labels.incidentLineSolution i a φ lam R.representative),
          ∀ n j b c (z : profileDomain a),
            profileSlowWeight S b c z * (labels.incidentLineSlowProfile i hU).jetSeminorm n j z ≤
              K n j b c * ((Λ : ℝ) ^ 2 * L) := by
  classical
  choose J hJ hj using labels.exists_uniform_weighted_joint_jet_incidentLineWave_le hN hΛ B
  let M (m b c : ℕ) : ℝ := 1 + ∑ k ∈ Finset.range (m + 1), |C k (b + c + c) c|
  have hM (m b c : ℕ) : 0 < M m b c :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  let A (m b c : ℕ) : ℝ := J m b c * M m b c
  have hA (m b c : ℕ) : 0 ≤ A m b c := mul_nonneg (hJ m b c) (hM m b c).le
  let D (j : ℕ) (i : AngularIndex N) : ℝ :=
    latticeWeight (labels.primitiveGenerator i) ^ j *
      max 1 (2 ^ (j + 2) * (labels.primitiveMultiplicity i : ℝ) ^ (j + 2)) *
      lineFourierSummationConstant
  have hsum : 0 ≤ lineFourierSummationConstant := tsum_nonneg fun _ ↦ by positivity
  have hD (j : ℕ) (i : AngularIndex N) : 0 ≤ D j i :=
    mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_lattice_weight _)) _)
      (zero_le_one.trans (le_max_left _ _))) hsum
  refine ⟨fun n j b c ↦ (∑ i, D j i) * max (A n b c) (A (n + (j + 2)) b c),
    fun n j b c ↦ mul_nonneg (Finset.sum_nonneg fun i _ ↦ hD j i)
      ((hA n b c).trans (le_max_left _ _)), ?_⟩
  intro a L lam S R i φ ha hL hlam hB hquarter hR
  have hLΛ : 0 ≤ (Λ : ℝ) ^ 2 * L := by positivity
  have hf := rapid_representative_of_weighted_jet_bounds R C hR
  have hsmall (t : ℝ) (ht : t ∈ Ici a) (y : ℝ × ℝ) :=
    (hquarter t ht y).trans_lt (by norm_num : (1 : ℝ) / 4 < 1)
  have hwave (m b c : ℕ) (p : WavePoint) (hp : p ∈ Slab[a]) :
      profileSlowWeight S b c (p.1, p.2.1) *
        ‖iteratedFDerivWithin ℝ m (labels.incidentLineWave i a φ lam R.representative)
          Slab[a] p‖ ≤ A m b c * ((Λ : ℝ) ^ 2 * L) := by
    have h := hj m b c (φ := φ) (S := S) R i ha (mul_pos (hM m b c) hL)
      hlam hB hquarter (fun n j h z ↦ ?_) p hp
    · exact h.trans_eq (by dsimp only [A]; ring)
    · refine (hR n j (b + c + c) c z).trans (mul_le_mul_of_nonneg_right ?_ hL.le)
      exact (le_abs_self _).trans ((Finset.single_le_sum
        (fun k _ ↦ abs_nonneg (C k (b + c + c) c))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le h))).trans (le_add_of_nonneg_left zero_le_one))
  have hU := labels.rapid_incidentLineSolution i hlam hf hsmall (φ := φ) (fun m b c ↦
    ⟨A m b c * ((Λ : ℝ) ^ 2 * L), fun z hz θ _ ↦
      hwave m b c (z.1, z.2, θ) ⟨hz.1, mem_univ _⟩⟩)
  refine ⟨hU, fun n j b c z ↦ ?_⟩
  let T := max (A n b c) (A (n + (j + 2)) b c) * ((Λ : ℝ) ^ 2 * L)
  have hT : 0 ≤ T := mul_nonneg ((hA n b c).trans (le_max_left _ _)) hLΛ
  have hg := labels.contDiffOn_incidentLineWave i (φ := φ) hlam hf hsmall
  have hmix (m : ℕ) (hm : A (n + m) b c * ((Λ : ℝ) ^ 2 * L) ≤ T)
      (t : ℝ) (_ : t ∈ Icc 0 (2 * Real.pi * (labels.primitiveMultiplicity i : ℝ)))
      (v : Fin n → ProfilePoint) :
      profileSlowWeight S b c z *
        ‖lineMixedJet a (fun x ↦ labels.incidentLineWave i a φ lam R.representative
          (x.1.1, x.1.2, x.2)) n m z v t‖ ≤ T * ∏ l, ‖v l‖ := by
    refine (mul_le_mul_of_nonneg_left
      (labels.norm_line_mixed_jet_incident_line_wave_le i hg n m z v t)
      (zero_le_one.trans (one_le_profile_slow_weight S b c z))).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((hwave (n + m) b c (z.val.1, z.val.2, t) ⟨z.property.1, mem_univ _⟩).trans hm)
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  have h₀ : A (n + 0) b c * ((Λ : ℝ) ^ 2 * L) ≤ T := by
    rw [Nat.add_zero]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hLΛ
  have hₘ : A (n + (j + 2)) b c * ((Λ : ℝ) ^ 2 * L) ≤ T :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hLΛ
  refine (labels.weighted_jet_seminorm_incident_line_le_of_mixed_bounds i hlam hf hsmall hU
    n j z (zero_lt_one.trans_le (one_le_profile_slow_weight S b c z)) hT
    (hmix 0 h₀) (hmix (j + 2) hₘ)).trans ?_
  have hmax : max T (2 ^ (j + 2) * ((labels.primitiveMultiplicity i : ℝ) ^ (j + 2) * T)) =
      max 1 (2 ^ (j + 2) * (labels.primitiveMultiplicity i : ℝ) ^ (j + 2)) * T := by
    simpa only [one_mul, mul_assoc] using
      (max_mul_of_nonneg (1 : ℝ) (2 ^ (j + 2) * (labels.primitiveMultiplicity i : ℝ) ^ (j + 2)) hT).symm
  rw [hmax]
  calc
    _ = D j i * T := by dsimp only [D]; ring
    _ ≤ (∑ r, D j r) * T := mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun r _ ↦ hD j r) (Finset.mem_univ i)) hT
    _ = _ := by unfold T; ring


/-- Removing the joint constant before the incident projection leaves the
covered forced solution unchanged at every point of the slow half-space. -/
theorem eqOn_incidentLineSolution_mask_ne_zero {a φ : ℝ} {lam : ℝ × ℝ → ℝ}
    (i : AngularIndex N) (R : SlowProfile a) :
    EqOn (labels.incidentLineSolution i a φ lam
      (SlowProfile.mask {q | q ≠ 0} R).representative)
      (labels.incidentLineSolution i a φ lam R.representative) (profileDomain a) := by
  let R' := SlowProfile.mask {q | q ≠ 0} R
  have hs (z : profileDomain a) :
      labels.incidentLineSource i R'.representative z =
        labels.incidentLineSource i R.representative z := by
    funext q
    unfold incidentLineSource
    by_cases hq : q ∈ labels.incidentResonances i
    · have hne : q ∈ {r : WaveLattice | r ≠ 0} := fun h ↦ hq.1.1 (h ▸ rfl)
      rw [indicator_of_mem hq, indicator_of_mem hq, R'.representative_apply z,
        R.representative_apply z, SlowProfile.mask_apply, indicator_of_mem hne]
    · rw [indicator_of_notMem hq, indicator_of_notMem hq]
  have hw (z : ProfilePoint) (hz : z ∈ profileDomain a) (θ : ℝ) :
      labels.incidentLineWave i a φ lam R'.representative (z.1, z.2, θ) =
        labels.incidentLineWave i a φ lam R.representative (z.1, z.2, θ) := by
    simp only [incidentLineWave, forcedBurgWave, forcedBurgCharacteristic, dampedIntegral]
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hz.1] at ht
    have hslow (p : WavePoint) (hp : a ≤ p.1) :
        lineForcing (labels.primitiveGenerator i) (labels.primitiveMultiplicity i) φ
          (labels.incidentLineSource i R'.representative) p =
        lineForcing (labels.primitiveGenerator i) (labels.primitiveMultiplicity i) φ
          (labels.incidentLineSource i R.representative) p := by
      have h := hs ⟨(p.1, p.2.1), hp, mem_univ _⟩
      simp only [lineForcing, h]
    let ell := burgCharacteristicLabel (angularDamping N Λ i) (angularTemporal N i)
      (incidentVelocity N Λ i) (incidentAmplitude N Λ lam) (z.1, z.2, θ)
    have h := hslow (burgCharacteristic (angularDamping N Λ i) (angularTemporal N i)
      (incidentAmplitude N Λ lam ell.1) (incidentVelocity N Λ i) ell.1 ell.2 t) ht.1
    dsimp only
    rw [h]
  intro z hz
  rw [labels.incidentLineSolution_eq_covered i, labels.incidentLineSolution_eq_covered i]
  unfold coveredLineCoefficients
  exact congrArg (lineWaveCoefficients (labels.primitiveGenerator i))
    (funext fun θ ↦ congrArg Complex.ofReal (hw z hz _))

/-- Uniform incident line bounds require only seminorm control of the
nonzero-pair part of the residual. The bundle in the conclusion extracts the
covered solution of the full residual on the closed slow half-space. -/
theorem exists_uniform_weighted_jet_seminorm_incidentLineSolution_le_of_nonzero_pairs
    (hN : 0 < N) (hΛ : 0 < Λ) (B : ℕ → ℝ) (C : ℕ → ℕ → ℕ → ℝ) :
    ∃ K : ℕ → ℕ → ℕ → ℕ → ℝ, (∀ n j b c, 0 ≤ K n j b c) ∧
      ∀ {a L : ℝ} {lam : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
        (R : SlowProfile a) (i : AngularIndex N) (φ : ℝ),
        a ∈ Icc (1 / 2 : ℝ) 1 → 0 < L → ContDiff ℝ ∞ lam →
        (∀ k y, ‖iteratedFDeriv ℝ k (incidentAmplitude N Λ lam) y‖ ≤ B k) →
        (∀ t ≥ a, ∀ y,
          |angularTemporal N i * incidentAmplitude N Λ lam y *
            burgIntegral (angularDamping N Λ i) t| ≤ 1 / 4) →
        (∀ n j b c (z : profileDomain a), profileSlowWeight S b c z *
          (SlowProfile.mask {q | q ≠ 0} R).jetSeminorm n j z ≤ C (n + j) b c * L) →
        ∃ hU : RapidProfile a S (labels.incidentLineSolution i a φ lam R.representative),
          ∀ n j b c (z : profileDomain a),
            profileSlowWeight S b c z * (labels.incidentLineSlowProfile i hU).jetSeminorm n j z ≤
              K n j b c * ((Λ : ℝ) ^ 2 * L) := by
  obtain ⟨K, hK, hest⟩ := labels.exists_uniform_weighted_jet_seminorm_incidentLineSolution_le hN hΛ B C
  refine ⟨K, hK, ?_⟩
  intro a L lam S R i φ ha hL hlam hB hquarter hR
  obtain ⟨hU, hbound⟩ := hest (SlowProfile.mask {q | q ≠ 0} R) i φ ha hL hlam hB hquarter hR
  have he := labels.eqOn_incidentLineSolution_mask_ne_zero (φ := φ) (lam := lam) i R
  have hU' := hU.congr he.symm
  have hslow : labels.incidentLineSlowProfile i hU' = labels.incidentLineSlowProfile i hU := by
    apply SlowProfile.ext
    intro z q
    rw [labels.incidentLineSlowProfile_apply, labels.incidentLineSlowProfile_apply]
    exact congrFun (he z.property).symm q
  exact ⟨hU', hslow ▸ hbound⟩

end IncidentLabels
end NLW
