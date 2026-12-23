module

public import NLW.Angular.ProfileLine
public import NLW.Angular.IncidentSeries
public import NLW.Angular.LineRapid

import NLW.Angular.ForcedRapid
import NLW.Angular.IncidentComposition
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Rapid slow profiles for the incident series

The characteristic amplitude vanishes outside the translated envelope support.
On that support, distance to the initial support costs at most a polynomial in
elapsed time, which the exponential bounds on all mixed jets absorb.
For the forced incident line, compact support bounds the amplitude jets and
Fourier synthesis of the projected input bounds the forcing jets.
-/

public section

open Set Filter
open scoped ContDiff Topology

namespace NLW

private noncomputable def incidentParameterCutoff : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩

private noncomputable def extendedBurgCos (p : ℝ × ℝ) : ℝ :=
  incidentParameterCutoff p.1 * burgCosProfile p

private theorem contDiff_extendedBurgCos : ContDiff ℝ ∞ extendedBurgCos := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : |p.1| < 1
  · exact (incidentParameterCutoff.contDiff.comp contDiff_fst).contDiffAt.mul
      (contDiffAt_burgCosProfile hp)
  · have h : ∀ᶠ q : ℝ × ℝ in 𝓝 p, (3 / 4 : ℝ) < |q.1| :=
      continuousAt_const.eventually_lt continuous_fst.continuousAt.abs (by linarith)
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [h] with q hq
    have hz : incidentParameterCutoff q.1 = 0 :=
      incidentParameterCutoff.zero_of_le_dist (by
        simpa only [incidentParameterCutoff, dist_zero_right, Real.norm_eq_abs] using hq.le)
    simp only [extendedBurgCos, hz, zero_mul]

private theorem extendedBurgCos_eq {p : ℝ × ℝ} (hp : |p.1| ≤ 1 / 2) :
    extendedBurgCos p = burgCosProfile p := by
  have h : incidentParameterCutoff p.1 = 1 :=
    incidentParameterCutoff.one_of_mem_closedBall (by
      simpa only [incidentParameterCutoff, Metric.mem_closedBall, dist_zero_right,
        Real.norm_eq_abs] using hp)
  simp only [extendedBurgCos, h, one_mul]

private theorem exists_bound_poly_mul_exp (a : ℝ) {b : ℝ} (hb : 0 < b) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ t ≥ a, (1 + |t|) ^ m * Real.exp (-b * (t - 1)) ≤ C := by
  let K := (1 + |a|) ^ m
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K * ((m.factorial : ℝ) / b ^ m) * Real.exp (b * (2 - a)), by positivity, ?_⟩
  intro t ht
  let s := 1 + (t - a)
  have hs : 0 ≤ s := by dsimp [s]; linarith
  have habs : |t| ≤ |a| + (t - a) := by
    have h := abs_add_le a (t - a)
    rwa [abs_of_nonneg (sub_nonneg.mpr ht), show a + (t - a) = t by ring] at h
  have hbase : 1 + |t| ≤ (1 + |a|) * s := by
    dsimp [s]
    nlinarith only [habs, mul_nonneg (abs_nonneg a) (sub_nonneg.mpr ht)]
  have hfac : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hpow : s ^ m ≤ (m.factorial : ℝ) / b ^ m * Real.exp (b * s) := by
    have h := (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp (b * s) (mul_nonneg hb.le hs) m)
    rw [mul_pow] at h
    rw [show (m.factorial : ℝ) / b ^ m * Real.exp (b * s) =
        Real.exp (b * s) * (m.factorial : ℝ) / b ^ m by ring]
    exact (le_div_iff₀ (pow_pos hb m)).2 (by simpa only [mul_comm (s ^ m)] using h)
  calc
    _ ≤ ((1 + |a|) * s) ^ m * Real.exp (-b * (t - 1)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase _) (Real.exp_pos _).le
    _ ≤ K * ((m.factorial : ℝ) / b ^ m * Real.exp (b * s)) * Real.exp (-b * (t - 1)) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hK) (Real.exp_pos _).le
    _ = _ := by
      rw [mul_assoc K, mul_assoc ((m.factorial : ℝ) / b ^ m), ← Real.exp_add]
      rw [show b * s + -b * (t - 1) = b * (2 - a) by dsimp [s]; ring, ← mul_assoc]

private theorem profileSlowWeight_le_of_translated_mem
    {S : Set (ℝ × ℝ)} (z : ProfilePoint) (v : ℝ × ℝ) (j k : ℕ)
    (hz : z.2 - (z.1 - 1) • v ∈ S) :
    profileSlowWeight S j k z ≤ (1 + ‖v‖) ^ k * (1 + |z.1|) ^ (j + k) := by
  have hdist := Metric.infDist_le_dist_of_mem (x := z.2) hz
  rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_eq_abs] at hdist
  have ht : |z.1 - 1| ≤ 1 + |z.1| := by
    simpa only [sub_zero, zero_sub, abs_neg, abs_one, add_comm] using
      (abs_sub_le z.1 (0 : ℝ) 1)
  have hbase : 1 + Metric.infDist z.2 S ≤ (1 + ‖v‖) * (1 + |z.1|) := by
    have h := hdist.trans (mul_le_mul_of_nonneg_right ht (norm_nonneg v))
    linarith only [h, abs_nonneg z.1]
  unfold profileSlowWeight
  calc
    _ ≤ (1 + |z.1|) ^ j * ((1 + ‖v‖) * (1 + |z.1|)) ^ k :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (add_nonneg zero_le_one Metric.infDist_nonneg) hbase _) (by positivity)
    _ = _ := by rw [mul_pow, pow_add]; ring

/-- A damped Burgers characteristic on a cyclic line has rapid Fourier jets
on any slab where its inverse-angle parameter stays in the quarter strip.
The distance weight may use any set containing the initial amplitude support. -/
theorem rapid_profile_burgWave_line {a b n φ : ℝ} {v : ℝ × ℝ}
    {A : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} {q : WaveLattice}
    (hq : q.1 ≠ 0) (hb : 0 < b) (hA : ContDiff ℝ ∞ A) (hsupp : tsupport A ⊆ S)
    (hAJet : ∀ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ y, ‖iteratedFDeriv ℝ m A y‖ ≤ C)
    (hsmall : ∀ z ∈ profileDomain a,
      |n * A (z.2 - (z.1 - 1) • v) * burgIntegral b z.1| ≤ 1 / 4) :
    RapidProfile a S (fun z ↦ lineWaveCoefficients q
      (fun θ ↦ (burgWave b n v A (z.1, z.2, θ + φ) : ℂ))) := by
  let E := ProfilePoint × ℝ
  let T : E →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.fst ℝ ProfilePoint ℝ)
  let Y : E →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.fst ℝ ProfilePoint ℝ)
  let L := Y - T.smulRight v
  let Θ := ContinuousLinearMap.snd ℝ ProfilePoint ℝ
  let A₀ : E → ℝ := fun p ↦ A (L p + v)
  let u : E → ℝ := fun p ↦ n * A₀ p * burgIntegral b (T p)
  let F : E → ℝ := fun p ↦ (Real.exp (-b * (T p - 1)) * A₀ p) *
    burgCosProfile (u p, Θ p + φ)
  let G : E → ℝ := fun p ↦ (Real.exp (-b * (T p - 1)) * A₀ p) *
    extendedBurgCos (u p, Θ p + φ)
  have hL (p : E) : L p + v = p.1.2 - (p.1.1 - 1) • v := by
    change p.1.2 - p.1.1 • v + v = p.1.2 - (p.1.1 - 1) • v
    rw [sub_smul, one_smul, sub_sub_eq_add_sub, sub_add_eq_add_sub]
  have hA₀ : ContDiff ℝ ∞ A₀ := hA.comp (L.contDiff.add contDiff_const)
  have hu : ContDiff ℝ ∞ u :=
    (contDiff_const.mul hA₀).mul ((contDiff_burgIntegral b).comp T.contDiff)
  have huSmall (p : E) (hp : a ≤ T p) : |u p| ≤ 1 / 4 := by
    unfold u A₀
    rw [hL]
    exact hsmall p.1 ⟨hp, mem_univ _⟩
  have hF (p : E) : F p = burgWave b n v A (p.1.1, p.1.2, p.2 + φ) := by
    have hT : T p = p.1.1 := rfl
    have hΘ : Θ p = p.2 := rfl
    simp only [F, u, A₀, hL, hT, hΘ, burgWave, burgCosProfile]
    ac_rfl
  have hG : ContDiff ℝ ∞ G := by
    have he : ContDiff ℝ ∞ (fun p : E ↦ Real.exp (-b * (T p - 1))) :=
      (contDiff_const.mul (T.contDiff.sub contDiff_const)).exp
    exact (he.mul hA₀).mul
      (contDiff_extendedBurgCos.comp (hu.prodMk (Θ.contDiff.add contDiff_const)))
  have hGF (p : E) (hp : a ≤ T p) : G =ᶠ[𝓝 p] F := by
    have h := hu.continuous.continuousAt.abs.eventually_lt
      (continuousAt_const (y := (1 / 2 : ℝ))) ((huSmall p hp).trans_lt (by norm_num))
    filter_upwards [h] with x hx
    simp only [G, F, extendedBurgCos_eq (p := (u x, Θ x + φ)) hx.le]
  have hA₀Jet (m : ℕ) : ∃ C ≥ (0 : ℝ), ∀ p : E, a ≤ T p →
      ‖iteratedFDeriv ℝ m A₀ p‖ ≤ C := by
    obtain ⟨C, hC, hbound⟩ := hAJet m
    refine ⟨C * ‖L‖ ^ m, by positivity, fun p _ ↦ ?_⟩
    have htrans : ContDiff ℝ ∞ (fun y ↦ A (y + v)) :=
      hA.comp (contDiff_id.add contDiff_const)
    change ‖iteratedFDeriv ℝ m ((fun y ↦ A (y + v)) ∘ L) p‖ ≤ _
    rw [L.iteratedFDeriv_comp_right htrans p (by simp), iteratedFDeriv_comp_add_right]
    calc
      _ ≤ ‖iteratedFDeriv ℝ m A (L p + v)‖ * ‖L‖ ^ m := by
        simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
          (iteratedFDeriv ℝ m A (L p + v)).norm_compContinuousLinearMap_le (fun _ ↦ L)
      _ ≤ _ := mul_le_mul_of_nonneg_right (hbound _) (by positivity)
  have hFJet := exists_bound_iteratedFDeriv_incident_characteristic T Θ a n φ hb hA₀
    (fun p hp ↦ (huSmall p hp).trans (by norm_num)) hA₀Jet
  have hGJet (m j k : ℕ) : ∃ C : ℝ, ∀ z ∈ profileDomain a, ∀ θ ∈ Icc 0 (2 * Real.pi),
      profileSlowWeight S j k z * ‖iteratedFDeriv ℝ m G (z, θ)‖ ≤ C := by
    obtain ⟨D, hD, hDjet⟩ := hFJet m
    obtain ⟨B, hB, hBbound⟩ := exists_bound_poly_mul_exp a hb (j + k)
    refine ⟨(1 + ‖v‖) ^ k * D * B, fun z hz θ _ ↦ ?_⟩
    have hp : a ≤ T (z, θ) := hz.1
    by_cases hmem : L (z, θ) + v ∈ tsupport A
    · have hw := profileSlowWeight_le_of_translated_mem z v j k (hsupp (hL (z, θ) ▸ hmem))
      rw [((hGF (z, θ) hp).iteratedFDeriv ℝ m).eq_of_nhds]
      calc
        _ ≤ ((1 + ‖v‖) ^ k * (1 + |z.1|) ^ (j + k)) *
            (D * Real.exp (-b * (z.1 - 1))) :=
          mul_le_mul hw (hDjet (z, θ) hp) (norm_nonneg _) (by positivity)
        _ = ((1 + ‖v‖) ^ k * D) * ((1 + |z.1|) ^ (j + k) * Real.exp (-b * (z.1 - 1))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hBbound z.1 hz.1) (by positivity)
    · have hn : ∀ᶠ p : E in 𝓝 (z, θ), L p + v ∉ tsupport A :=
        (L.continuous.add continuous_const).continuousAt.preimage_mem_nhds
          ((isClosed_tsupport A).isOpen_compl.mem_nhds hmem)
      have heq : G =ᶠ[𝓝 (z, θ)] (fun _ ↦ 0) := by
        filter_upwards [hn] with p hp
        have ha : A (L p + v) = 0 := by
          by_contra hne
          exact hp (subset_closure (show L p + v ∈ Function.support A from hne))
        simp only [G, A₀, ha, mul_zero, zero_mul]
      rw [(heq.iteratedFDeriv ℝ m).eq_of_nhds]
      simp only [iteratedFDeriv_fun_zero, norm_zero, mul_zero]
      positivity
  have hEq (z : ProfilePoint) (hz : z ∈ profileDomain a) (θ : ℝ) :
      G (z, θ) = burgWave b n v A (z.1, z.2, θ + φ) :=
    (hGF (z, θ) hz.1).eq_of_nhds.trans (hF (z, θ))
  have hper (z : ProfilePoint) (hz : z ∈ profileDomain a) :
      Function.Periodic (fun θ ↦ G (z, θ)) (2 * Real.pi) := by
    intro θ
    simp only [hEq z hz, add_right_comm θ (2 * Real.pi) φ]
    exact periodic_burgWave ((hsmall z hz).trans_lt (by norm_num)) (θ + φ)
  apply (rapid_profile_line_wave_coefficients_real hq hG hper hGJet).congr
  intro z hz
  apply congrArg (lineWaveCoefficients q)
  funext θ
  rw [hEq z hz]

/-- The actual incident coefficients and their normalized primitive are rapid
for distance to the envelope support. The common slab is chosen before the
envelope, and the coefficient reconstruction there equals the incident field. -/
theorem exists_rapid_profile_incident_series {N Λ : ℕ} (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) :
    ∃ δ > (0 : ℝ), ∀ lam : ℝ × ℝ → ℝ, ContDiff ℝ ∞ lam →
      (∀ y, lam y ∈ Icc (0 : ℝ) 1) →
      (∀ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ y, ‖iteratedFDeriv ℝ m lam y‖ ≤ C) →
      let labels := incidentLabels ((by decide : 0 < (56033280 : ℕ)).trans_le hN) hΛ
      RapidProfile (1 - δ) (tsupport lam) (fun z ↦ incidentCoefficients labels lam z.1 z.2) ∧
      RapidProfile (1 - δ) (tsupport lam) (fun z ↦
        latticeRadialPrimitive labels.d (incidentCoefficients labels lam z.1 z.2)) ∧
      (∀ z ∈ profileDomain (1 - δ), ∀ θ x,
        latticeReconstruct labels.d (incidentCoefficients labels lam z.1 z.2) θ x =
          (qIn N Λ lam z.1 z.2 θ x : ℂ)) := by
  have hΛ' : (4 : ℝ) ≤ Λ := by exact_mod_cast hΛ
  have hΛpos : (0 : ℝ) < Λ := (by norm_num : (0 : ℝ) < 4).trans_le hΛ'
  have hN₁ : 1 ≤ N := (by decide : 1 ≤ (56033280 : ℕ)).trans hN
  have hden : (0 : ℝ) < (Λ : ℝ) ^ 2 * (N : ℝ) :=
    mul_pos (pow_pos hΛpos 2) (Nat.cast_pos.mpr hN₁)
  obtain ⟨d₁, hd₁, hquarter⟩ := exists_incident_common_slab hΛ' hN
  obtain ⟨d₂, hd₂, hseries⟩ := exists_incident_series hN hΛ
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, fun lam hlam hrange hlamJet ↦ ?_⟩
  let labels := incidentLabels ((by decide : 0 < (56033280 : ℕ)).trans_le hN) hΛ
  let M : ℝ := 245760 / ((Λ : ℝ) ^ 2 * (N : ℝ))
  have hM : 0 ≤ M := div_nonneg (by norm_num) hden.le
  have hA : incidentAmplitude N Λ lam = fun y ↦ M • lam y := by
    funext y
    simp only [incidentAmplitude, M, smul_eq_mul]
    ring
  have hAmplitude : ContDiff ℝ ∞ (incidentAmplitude N Λ lam) :=
    hA.symm ▸ hlam.const_smul M
  have hsupport : tsupport (incidentAmplitude N Λ lam) ⊆ tsupport lam := by
    rw [hA]
    exact tsupport_smul_subset_right (fun _ ↦ M) lam
  have hAmplitudeJet (m : ℕ) : ∃ C ≥ (0 : ℝ), ∀ y,
      ‖iteratedFDeriv ℝ m (incidentAmplitude N Λ lam) y‖ ≤ C := by
    obtain ⟨C, hC, hbound⟩ := hlamJet m
    refine ⟨‖M‖ * C, by positivity, fun y ↦ ?_⟩
    rw [hA, iteratedFDeriv_const_smul_apply' (hlam.contDiffAt.of_le (by simp)), norm_smul]
    exact mul_le_mul_of_nonneg_left (hbound y) (norm_nonneg _)
  have hamp (y : ℝ × ℝ) : |incidentAmplitude N Λ lam y| ≤ M := by
    simp only [hA, smul_eq_mul, abs_mul, abs_of_nonneg hM, abs_of_nonneg (hrange y).1]
    exact mul_le_of_le_one_right hM (hrange y).2
  have hline (i : AngularIndex N) : RapidProfile (1 - min d₁ d₂) (tsupport lam)
      (fun z ↦ incidentLineCoefficients labels i (incidentWave N Λ lam i) z.1 z.2
        (angularOffset N i)) := by
    apply rapid_profile_burgWave_line (labels.angular_ne_zero i)
      ((div_pos (pow_pos hΛpos 2) (by norm_num)).trans_le (angular_damping_bounds hN₁ Λ i).1)
      hAmplitude hsupport hAmplitudeJet
    intro z hz
    exact hquarter i (hamp _) ((sub_le_sub_left (min_le_left d₁ d₂) 1).trans hz.1)
  have hcoeff : RapidProfile (1 - min d₁ d₂) (tsupport lam)
      (fun z ↦ incidentCoefficients labels lam z.1 z.2) :=
    RapidProfile.finset_sum (I := Finset.univ) (fun i _ ↦ hline i)
  refine ⟨hcoeff, hcoeff.radial_primitive labels.d, fun z hz ↦ ?_⟩
  exact ((hseries lam hlam hrange).2 z.1
    ((sub_le_sub_left (min_le_right d₁ d₂) 1).trans hz.1) z.2).2.2.2.1

namespace IncidentLabels

variable {N Λ : ℕ} (labels : IncidentLabels N Λ) (i : AngularIndex N)
variable {κ₀ φ : ℝ} {lam : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
  {f : ProfilePoint → WaveLattice → ℂ}

/-- The forced incident wave has all weighted joint within-jet bounds on the
closed quarter slab, uniformly in the physical covering angle. The weights
use the same spatial set as the rapid input. -/
theorem profile_rapid_incidentLineWave (hN : 0 < N) (hΛ : 0 < Λ)
    (hlam : ContDiff ℝ ∞ lam) (hcompact : HasCompactSupport lam)
    (hf : RapidProfile κ₀ S f)
    (hquarter : ∀ s ∈ Ici κ₀, ∀ y,
      |angularTemporal N i * incidentAmplitude N Λ lam y *
        burgIntegral (angularDamping N Λ i) s| ≤ 1 / 4) :
    ContDiffOn ℝ ∞ (labels.incidentLineWave i κ₀ φ lam f) (Ici κ₀ ×ˢ univ) ∧
      ∀ m j c : ℕ, ∃ C : ℝ, ∀ z ∈ profileDomain κ₀, ∀ t : ℝ,
        profileSlowWeight S j c z *
          ‖iteratedFDerivWithin ℝ m (labels.incidentLineWave i κ₀ φ lam f)
            (Ici κ₀ ×ˢ univ) (z.1, z.2, t)‖ ≤ C := by
  have hΛreal : (0 : ℝ) < Λ := Nat.cast_pos.mpr hΛ
  have hb : 0 < angularDamping N Λ i :=
    (div_pos (pow_pos hΛreal 2) (by norm_num)).trans_le
      (angular_damping_bounds hN Λ i).1
  let M : ℝ := 245760 / ((Λ : ℝ) ^ 2 * (N : ℝ))
  have hAmplitude : incidentAmplitude N Λ lam = fun y ↦ M • lam y := by
    funext y
    simp only [incidentAmplitude, M, smul_eq_mul]
    ring
  have ha : ContDiff ℝ ∞ (incidentAmplitude N Λ lam) :=
    hAmplitude.symm ▸ hlam.const_smul M
  have haCompact : HasCompactSupport (incidentAmplitude N Λ lam) := by
    rw [hAmplitude]
    exact hcompact.smul_left (f := fun _ ↦ M)
  have haJet (m : ℕ) : ∃ A ≥ (0 : ℝ), ∀ y,
      ‖iteratedFDeriv ℝ m (incidentAmplitude N Λ lam) y‖ ≤ A := by
    obtain ⟨A, hA, hbound⟩ := haCompact.exists_bound_iteratedFDeriv ha m
    exact ⟨A, hA, hbound m le_rfl⟩
  have hg : RapidProfile κ₀ S (labels.incidentLineSource i f) :=
    (labels.rapid_profile_incident_indicator hf i).smul _
  have hp := labels.primitive_generator_angular_ne_zero i
  have hM := labels.primitive_multiplicity_pos i
  obtain ⟨hsmooth, hjet⟩ := profile_rapid_forcedBurgWave hb ha haJet hquarter
    (contDiffOn_lineForcing (φ := φ) hg hp hM) (by
      intro m j c
      obtain ⟨C, hC⟩ := exists_weighted_joint_jet_lineForcing_bound (φ := φ) hg hp hM m j c
      exact ⟨C, fun p hp ↦ hC (p.1, p.2.1) ⟨hp.1, mem_univ _⟩ p.2.2⟩)
  refine ⟨hsmooth, fun m j c ↦ ?_⟩
  obtain ⟨C, hC⟩ := hjet m j c
  exact ⟨C, fun z hz t ↦ hC (z.1, z.2, t) ⟨hz.1, mem_univ _⟩⟩

/-- The actual incident line solution preserves rapidity for a smooth,
compactly supported envelope on the quarter slab. -/
theorem rapid_incidentLineSolution_of_compact_support (hN : 0 < N) (hΛ : 0 < Λ)
    (hlam : ContDiff ℝ ∞ lam) (hcompact : HasCompactSupport lam)
    (hf : RapidProfile κ₀ S f)
    (hquarter : ∀ s ∈ Ici κ₀, ∀ y,
      |angularTemporal N i * incidentAmplitude N Λ lam y *
        burgIntegral (angularDamping N Λ i) s| ≤ 1 / 4) :
    RapidProfile κ₀ S (labels.incidentLineSolution i κ₀ φ lam f) := by
  obtain ⟨_, hjet⟩ :=
    labels.profile_rapid_incidentLineWave i (φ := φ) hN hΛ hlam hcompact hf hquarter
  apply labels.rapid_incidentLineSolution i hlam hf
    (fun s hs y ↦ (hquarter s hs y).trans_lt (by norm_num))
  intro m j c
  obtain ⟨C, hC⟩ := hjet m j c
  exact ⟨C, fun z hz t _ ↦ hC z hz t⟩

end IncidentLabels

/-- A common slab chosen from the frequency parameters alone gives bundled
solutions for every incident line of a smooth compactly supported envelope.
Each bundle represents the actual solution, has zero initial data and
punctured line support, and solves the projected equation. -/
theorem exists_incidentLineSlowProfile_common_slab_of_compact_support {N Λ : ℕ}
    (hΛ : 4 ≤ Λ) (hN : 56033280 ≤ N) :
    ∃ δ > (0 : ℝ), ∀ κ₀ : ℝ, 1 - δ ≤ κ₀ →
      ∀ (lam : ℝ × ℝ → ℝ), ContDiff ℝ ∞ lam → HasCompactSupport lam →
      (∀ y, lam y ∈ Icc (0 : ℝ) 1) →
      ∀ (labels : IncidentLabels N Λ) (i : AngularIndex N) (φ : ℝ)
        (S : Set (ℝ × ℝ)) (f : ProfilePoint → WaveLattice → ℂ),
        RapidProfile κ₀ S f →
        (∀ z ∈ profileDomain κ₀, LatticeConjSymmetric (f z)) →
        ∃ U : SlowProfile κ₀,
          (∀ z : profileDomain κ₀, (U z : WaveLattice → ℂ) =
            labels.incidentLineSolution i κ₀ φ lam f z) ∧
          (∀ z : profileDomain κ₀, Function.support (U z : WaveLattice → ℂ) ⊆
            labels.incidentResonances i) ∧
          (∀ z : profileDomain κ₀, LatticeConjSymmetric (U z : WaveLattice → ℂ)) ∧
          (∀ y : ℝ × ℝ, U ⟨(κ₀, y), le_rfl, mem_univ _⟩ = 0) ∧
          ∀ (z : profileDomain κ₀) (r : WaveLattice),
            let b := angularDamping N Λ i
            let v := incidentVelocity N Λ i
            let q := incidentLineCoefficients labels i (incidentWave N Λ lam i) z.val.1 z.val.2 φ
            (-(b : ℂ)⁻¹) * SlowProfile.directionalDerivation (1, v) U z r - U z r +
              (z.val.1 : ℂ) ^ 2 * latticeAxialDerivative labels.d (latticeConv q (U z)) r =
              (labels.incidentResonances i).indicator (f z) r := by
  obtain ⟨δ, hδ, hquarter⟩ := exists_incident_line_quarter_slab hΛ hN
  refine ⟨δ, hδ, fun κ₀ hκ₀ lam hlam hcompact hrange labels i φ S f hf hreal ↦ ?_⟩
  have hNpos : 0 < N := (by decide : 0 < (56033280 : ℕ)).trans_le hN
  have hΛpos : 0 < Λ := (by decide : 0 < (4 : ℕ)).trans_le hΛ
  have hsmall (s : ℝ) (hs : s ∈ Ici κ₀) (y : ℝ × ℝ) :
      |angularTemporal N i * incidentAmplitude N Λ lam y *
        burgIntegral (angularDamping N Λ i) s| < 1 :=
    (hquarter κ₀ hκ₀ lam hrange i s hs y).trans_lt (by norm_num)
  have hU := labels.rapid_incidentLineSolution_of_compact_support i (φ := φ)
    hNpos hΛpos hlam hcompact hf (hquarter κ₀ hκ₀ lam hrange i)
  exact ⟨labels.incidentLineSlowProfile i hU,
    labels.incidentLineSlowProfile_slice i hU,
    fun z ↦ labels.support_incidentLineSlowProfile i hU hf hreal z (fun s hs ↦ hsmall s hs.1),
    labels.conj_symmetric_incidentLineSlowProfile i hU,
    labels.incidentLineSlowProfile_initial i hU,
    labels.incidentLineSlowProfile_projected_residual i hU hNpos hΛpos hlam hf hreal hsmall⟩

end NLW
