module

public import NLW.Angular.LineRapid
public import NLW.Angular.UniformLineFourier

import NLW.Angular.IncidentRapid
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform weighted Fourier bounds on incident covers

The angular labels bound the degree of the primitive cover. The Fourier
estimate transfers physical-angle jets of the forced wave to the bundled
solution with the same slow time and distance weights.
-/

public section

open Set
open scoped BigOperators ContDiff

namespace NLW
namespace IncidentLabels

variable {N Λ : ℕ} (labels : IncidentLabels N Λ)

/-- The second angular coordinate bounds the degree of every incident cover.
In particular every degree is at most four times the angular denominator. -/
theorem primitive_multiplicity_le_four_mul (i : AngularIndex N) :
    labels.primitiveMultiplicity i ≤ 4 * labels.P := by
  have hN : 1 ≤ N := by
    have hP := labels.P_pos
    rw [labels.P_eq] at hP
    omega
  have hcoord := congrArg (fun q : WaveLattice ↦ q.1.2)
    (labels.eq_primitive_multiplicity_nsmul i)
  rw [← natCast_zsmul] at hcoord
  change (labels.q i).1.2 =
    (labels.primitiveMultiplicity i : ℤ) * (labels.primitiveGenerator i).1.2 at hcoord
  rw [labels.angular_eq i] at hcoord
  have hM : (0 : ℤ) < labels.primitiveMultiplicity i := by
    exact_mod_cast labels.primitive_multiplicity_pos i
  have hp : 1 ≤ (labels.primitiveGenerator i).1.2 := by
    have hprod : 0 < (labels.primitiveMultiplicity i : ℤ) *
        (labels.primitiveGenerator i).1.2 :=
      hcoord ▸ angular_label_snd_pos hN i
    have hpos := pos_of_mul_pos_right hprod hM.le
    omega
  have hi : (angularLabel N i).2 ≤ (4 * labels.P : ℕ) := by
    rw [labels.P_eq]
    rcases i with i | (i | i) <;>
      simp only [angular_label_inl, angular_label_inr_inl, angular_label_inr_inr,
        Nat.cast_mul, Nat.cast_ofNat] <;> omega
  exact_mod_cast (calc
    (labels.primitiveMultiplicity i : ℤ) =
        (labels.primitiveMultiplicity i : ℤ) * 1 := (mul_one _).symm
    _ ≤ (labels.primitiveMultiplicity i : ℤ) * (labels.primitiveGenerator i).1.2 :=
      mul_le_mul_of_nonneg_left hp hM.le
    _ = (angularLabel N i).2 := hcoord.symm
    _ ≤ ((4 * labels.P : ℕ) : ℤ) := hi)

/-- Passing to the primitive incident generator decreases the lattice weight. -/
theorem lattice_weight_primitive_generator_le (i : AngularIndex N) :
    latticeWeight (labels.primitiveGenerator i) ≤ latticeWeight (labels.q i) := by
  have h := lattice_weight_sub_one_eq_of_nsmul_eq_zsmul
    (k := 1) ((labels.eq_primitive_multiplicity_nsmul i).symm.trans
      (one_zsmul _).symm)
  simp only [Int.cast_one, abs_one, one_mul] at h
  have hM : (1 : ℝ) ≤ labels.primitiveMultiplicity i :=
    Nat.one_le_cast.mpr (labels.primitive_multiplicity_pos i)
  have hle := mul_le_mul_of_nonneg_right hM
    (sub_nonneg.mpr (one_le_lattice_weight (labels.primitiveGenerator i)))
  rw [one_mul, h] at hle
  exact (sub_le_sub_iff_right 1).mp hle

section Pointwise

variable (i : AngularIndex N)
variable {a φ : ℝ} {lam : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)}
  {f : ProfilePoint → WaveLattice → ℂ}

/-- Joint estimates of the incident wave in time, position and angle control its
evaluated mixed jets with the same constants. -/
theorem norm_line_mixed_jet_incident_line_wave_le
    (hg : ContDiffOn ℝ ∞ (labels.incidentLineWave i a φ lam f) (Ici a ×ˢ univ))
    (n m : ℕ) (z : profileDomain a) (v : Fin n → ProfilePoint) (t : ℝ) :
    ‖lineMixedJet a (fun x ↦ labels.incidentLineWave i a φ lam f (x.1.1, x.1.2, x.2))
        n m z v t‖ ≤
      ‖iteratedFDerivWithin ℝ (n + m) (labels.incidentLineWave i a φ lam f)
          (Ici a ×ˢ univ) (z.val.1, z.val.2, t)‖ * ∏ l, ‖v l‖ := by
  let E := LinearIsometryEquiv.prodAssoc ℝ ℝ (ℝ × ℝ) ℝ
  have hE : MapsTo E (profileDomain a ×ˢ univ) (Ici a ×ˢ univ) :=
    fun _ hx ↦ ⟨hx.1.1, mem_univ _⟩
  have hpre : E ⁻¹' (Ici a ×ˢ (univ : Set ((ℝ × ℝ) × ℝ))) = profileDomain a ×ˢ univ := by
    ext x
    simp [E, profileDomain]
  have hz : ((z : ProfilePoint), t) ∈ profileDomain a ×ˢ (univ : Set ℝ) :=
    ⟨z.property, mem_univ t⟩
  have hn := E.norm_iteratedFDerivWithin_comp_right (labels.incidentLineWave i a φ lam f)
    ((uniqueDiffOn_Ici a).prod uniqueDiffOn_univ) (hE hz) (n + m)
  rw [hpre] at hn
  exact (norm_lineMixedJet_le_joint (hg.comp E.contDiff.contDiffOn hE) n m z.property v t).trans_eq
    (congrArg (fun C : ℝ ↦ C * ∏ l, ‖v l‖) hn)

/-- The bundled seminorm is the ambient Fourier jet sum of the actual incident
solution, including on the initial slice. -/
theorem jet_seminorm_incident_line_eq
    (hU : RapidProfile a S (labels.incidentLineSolution i a φ lam f))
    (n j : ℕ) (z : profileDomain a) :
    (labels.incidentLineSlowProfile i hU).jetSeminorm n j z =
      profileJetSeminorm a (labels.incidentLineSolution i a φ lam f) n j z :=
  (labels.incidentLineSlowProfile i hU).jetSeminorm_eq_of_representative _
    (fun w q ↦ (labels.incidentLineSlowProfile_apply i hU w q).symm) n j z

/-- Physical angle orders zero and `j + 2` bound the order-`j` Fourier
seminorm of the actual covered solution. The weight may depend on the slow
point. The covering period and the Fourier generator come from the labels. -/
theorem weighted_jet_seminorm_incident_line_le_of_mixed_bounds
    (hlam : ContDiff ℝ ∞ lam) (hf : RapidProfile a S f)
    (hsmall : ∀ s ∈ Ici a, ∀ y,
      |angularTemporal N i * incidentAmplitude N Λ lam y *
        burgIntegral (angularDamping N Λ i) s| < 1)
    (hU : RapidProfile a S (labels.incidentLineSolution i a φ lam f))
    (n j : ℕ) (z : profileDomain a) {W B₀ Bₘ : ℝ} (hW : 0 < W) (hB₀ : 0 ≤ B₀)
    (h₀ : ∀ t ∈ Icc 0 (2 * Real.pi * (labels.primitiveMultiplicity i : ℝ)),
      ∀ v : Fin n → ProfilePoint,
        W * ‖lineMixedJet a
          (fun x ↦ labels.incidentLineWave i a φ lam f (x.1.1, x.1.2, x.2)) n 0 z v t‖ ≤
          B₀ * ∏ l, ‖v l‖)
    (hₘ : ∀ t ∈ Icc 0 (2 * Real.pi * (labels.primitiveMultiplicity i : ℝ)),
      ∀ v : Fin n → ProfilePoint,
        W * ‖lineMixedJet a
          (fun x ↦ labels.incidentLineWave i a φ lam f (x.1.1, x.1.2, x.2))
          n (j + 2) z v t‖ ≤ Bₘ * ∏ l, ‖v l‖) :
    W * (labels.incidentLineSlowProfile i hU).jetSeminorm n j z ≤
      latticeWeight (labels.primitiveGenerator i) ^ j *
        max B₀ (2 ^ (j + 2) * ((labels.primitiveMultiplicity i : ℝ) ^ (j + 2) * Bₘ)) *
        lineFourierSummationConstant := by
  let g : ProfilePoint × ℝ → ℝ :=
    fun x ↦ labels.incidentLineWave i a φ lam f (x.1.1, x.1.2, x.2)
  have hg : ContDiffOn ℝ ∞ g (profileDomain a ×ˢ univ) :=
    (labels.contDiffOn_incidentLineWave i hlam hf hsmall).comp
      contDiff_prodAssoc.contDiffOn (fun _ hx ↦ ⟨hx.1.1, mem_univ _⟩)
  have hT : 0 < 2 * Real.pi * (labels.primitiveMultiplicity i : ℝ) :=
    mul_pos Real.two_pi_pos (Nat.cast_pos.mpr (labels.primitive_multiplicity_pos i))
  have hcover : (labels.primitiveMultiplicity i : ℝ) * (2 * Real.pi) =
      (1 : ℕ) • (2 * Real.pi * (labels.primitiveMultiplicity i : ℝ)) := by
    rw [one_nsmul, mul_comm]
  have hper (y : ProfilePoint) (hy : y ∈ profileDomain a) :
      Function.Periodic (fun t ↦ g (y, t))
        (2 * Real.pi * (labels.primitiveMultiplicity i : ℝ)) :=
    labels.periodic_incidentLineWave i y hy (hsmall y.1 hy.1 _)
  rw [labels.jet_seminorm_incident_line_eq i hU,
    labels.incidentLineSolution_eq_covered i]
  exact (profileJetSeminorm_covered_line_le_of_mixed_bounds
    (labels.primitive_generator_angular_ne_zero i)
    hT hcover φ hg hper n j z.property hW hB₀ h₀ hₘ).2

end Pointwise

/-- One constant for a fixed label set controls all incident covers. It acts on
the two physical-angle jet bounds at each slow order, preserving the source
family's scalar loss and both polynomial weights. The compactly supported
envelopes and the quarter bound give rapidity of the actual solutions. -/
theorem exists_uniform_weighted_jet_seminorm_incident_line_le_of_mixed_bounds
    (hN : 0 < N) (hΛ : 0 < Λ) (n j b c : ℕ) :
    ∃ K ≥ (0 : ℝ),
      ∀ {ι : Type*} (i : ι → AngularIndex N) {a e φ L : ι → ℝ}
        {lam : ι → (ℝ × ℝ) → ℝ} {S : ι → Set (ℝ × ℝ)}
        {f : ι → ProfilePoint → WaveLattice → ℂ} {A : ℝ},
        (∀ u, ContDiff ℝ ∞ (lam u)) →
        (∀ u, HasCompactSupport (lam u)) →
        (∀ u, RapidProfile (a u) (S u) (f u)) →
        (∀ u, ∀ s ∈ Ici (a u), ∀ y,
          |angularTemporal N (i u) * incidentAmplitude N Λ (lam u) y *
            burgIntegral (angularDamping N Λ (i u)) s| ≤ 1 / 4) →
        0 ≤ A → (∀ u, 0 ≤ L u) →
        (∀ u k, k ≤ n → ∀ m, m = 0 ∨ m = j + 2 →
          ∀ z : profileDomain (a u), z.val.1 ≤ e u →
          ∀ t ∈ Icc 0 (2 * Real.pi * (labels.primitiveMultiplicity (i u) : ℝ)),
          ∀ v : Fin k → ProfilePoint,
            profileSlowWeight (S u) b c z *
              ‖lineMixedJet (a u) (fun x ↦ labels.incidentLineWave (i u) (a u) (φ u)
                (lam u) (f u) (x.1.1, x.1.2, x.2)) k m z v t‖ ≤
              (A * L u) * ∏ l, ‖v l‖) →
        ∃ hU : ∀ u, RapidProfile (a u) (S u)
          (labels.incidentLineSolution (i u) (a u) (φ u) (lam u) (f u)),
          ∀ u k, k ≤ n → ∀ z : profileDomain (a u), z.val.1 ≤ e u →
            profileSlowWeight (S u) b c z *
              (labels.incidentLineSlowProfile (i u) (hU u)).jetSeminorm k j z ≤ K * A * L u := by
  classical
  let H : ℝ := ∑ i : AngularIndex N, latticeWeight (labels.q i) ^ j
  let D : ℝ := 2 ^ (j + 2) * ((4 * labels.P : ℕ) : ℝ) ^ (j + 2)
  have hH : 0 ≤ H := Finset.sum_nonneg fun i _ ↦
    pow_nonneg (zero_le_one.trans (one_le_lattice_weight (labels.q i))) _
  have hD : 1 ≤ D := by
    have hP := labels.P_pos
    have hP' : (1 : ℝ) ≤ ((4 * labels.P : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ 4 * labels.P by omega)
    exact one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by norm_num)) (one_le_pow₀ hP')
  have hsum : 0 ≤ lineFourierSummationConstant := tsum_nonneg (fun _ ↦ by positivity)
  refine ⟨H * D * lineFourierSummationConstant,
    mul_nonneg (mul_nonneg hH (zero_le_one.trans hD)) hsum, ?_⟩
  intro ι i a e φ L lam S f A hlam hcompact hf hquarter hA hL hjets
  have hU (u : ι) := labels.rapid_incidentLineSolution_of_compact_support (i u)
    (φ := φ u) hN hΛ (hlam u) (hcompact u) (hf u) (hquarter u)
  refine ⟨hU, fun u k hk z hz ↦ ?_⟩
  have hsmall (s : ℝ) (hs : s ∈ Ici (a u)) (y : ℝ × ℝ) :=
    (hquarter u s hs y).trans_lt (by norm_num : (1 : ℝ) / 4 < 1)
  have hAL := mul_nonneg hA (hL u)
  have hbound := labels.weighted_jet_seminorm_incident_line_le_of_mixed_bounds (i u)
    (hlam u) (hf u) hsmall (hU u) k j z (zero_lt_one.trans_le
      (one_le_profile_slow_weight (S u) b c z)) hAL
    (hjets u k hk 0 (Or.inl rfl) z hz) (hjets u k hk (j + 2) (Or.inr rfl) z hz)
  have hw : latticeWeight (labels.primitiveGenerator (i u)) ^ j ≤ H := by
    refine (pow_le_pow_left₀ (zero_le_one.trans (one_le_lattice_weight _))
      (labels.lattice_weight_primitive_generator_le (i u)) j).trans ?_
    exact Finset.single_le_sum (fun r _ ↦
      pow_nonneg (zero_le_one.trans (one_le_lattice_weight (labels.q r))) j) (Finset.mem_univ _)
  have hdeg : (labels.primitiveMultiplicity (i u) : ℝ) ≤ ((4 * labels.P : ℕ) : ℝ) :=
    Nat.cast_le.mpr (labels.primitive_multiplicity_le_four_mul (i u))
  have hmax : max (A * L u)
      (2 ^ (j + 2) * ((labels.primitiveMultiplicity (i u) : ℝ) ^ (j + 2) * (A * L u))) ≤
      D * (A * L u) := by
    refine max_le ?_ ?_
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right hD hAL
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hdeg _) (by positivity)) hAL
  refine hbound.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul hw hmax (hAL.trans (le_max_left _ _)) hH) hsum).trans_eq ?_)
  ring

end IncidentLabels
end NLW
