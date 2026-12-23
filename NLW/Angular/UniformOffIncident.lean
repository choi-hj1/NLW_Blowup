module

public import NLW.Angular.OffIncidentSolution
public import NLW.Angular.ProfileSeminorm

import NLW.Angular.ComplexJetTransport
import NLW.Angular.JetMultipliers
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform weighted jets of off-incident transport

A weighted source seminorm controls the zero-data characteristic integral uniformly
over the initial time, final time, and reference support. The same estimate applies
to the bundled velocity used in the inward profile equations.
-/

public section

open Set
open scoped ContDiff

namespace NLW
namespace IncidentLabels

variable {N Λ : ℕ} (labels : IncidentLabels N Λ)

/-- The full lattice jet sum of the masked transport is its sum over the retained
off-incident resonances. The omitted coefficient functions vanish identically. -/
theorem profile_jet_seminorm_off_incident_damped_transport_eq (a : ℝ)
    (f : ProfilePoint → WaveLattice → ℂ) (k j : ℕ) (z : ProfilePoint) :
    profileJetSeminorm a (labels.offIncidentDampedTransport a f) k j z =
      ∑' m : labels.offIncidentResonances, latticeWeight m.val ^ j *
        ‖iteratedFDerivWithin ℝ k (fun w ↦ labels.offIncidentDampedTransport a f w m.val)
          (profileDomain a) z‖ := by
  classical
  rw [tsum_subtype labels.offIncidentResonances
    (fun m ↦ latticeWeight m ^ j *
      ‖iteratedFDerivWithin ℝ k (fun w ↦ labels.offIncidentDampedTransport a f w m)
        (profileDomain a) z‖)]
  unfold profileJetSeminorm
  refine tsum_congr fun m ↦ ?_
  by_cases hm : m ∈ labels.offIncidentResonances
  · rw [indicator_of_mem hm]
  · rw [indicator_of_notMem hm]
    rw [show (fun w ↦ labels.offIncidentDampedTransport a f w m) = 0 from
      funext (fun w ↦ labels.offIncidentDampedTransport_apply_of_notMem a f w hm)]
    simp only [iteratedFDerivWithin_zero, Pi.zero_apply, norm_zero, mul_zero]

/-- The bundled velocity seminorm is computed by the actual characteristic integral. -/
theorem jet_seminorm_off_incident_velocity_eq {a : ℝ} {S : Set (ℝ × ℝ)}
    {f : ProfilePoint → WaveLattice → ℂ} (ha : 0 ≤ a) (hf : RapidProfile a S f)
    (k j : ℕ) (z : profileDomain a) :
    (labels.offIncidentVelocity ha hf).jetSeminorm k j z =
      profileJetSeminorm a (labels.offIncidentDampedTransport a f) k j z := by
  exact (labels.offIncidentVelocity ha hf).jetSeminorm_eq_of_representative _
    (fun w m ↦ (labels.off_incident_velocity_apply ha hf w m).symm) k j z

/-- The actual masked characteristic integral preserves the time and distance
weights, with `8 + 4 * n + 2 * h` extra lattice powers on the source. The
constant is uniform in the labels, the slab, the reference set, and the source
and its bound `A`. Summability is required at the input weight. -/
theorem exists_uniform_weighted_profile_jet_seminorm_off_incident_damped_transport_le
    (hΛ : 0 < Λ) (n j b h : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {N : ℕ} (labels : IncidentLabels N Λ) {a e A : ℝ} {S : Set (ℝ × ℝ)}
        {f : ProfilePoint → WaveLattice → ℂ}, 0 ≤ a → 0 ≤ A →
        (∀ m ∈ labels.offIncidentResonances,
          ContDiffOn ℝ ∞ (fun w ↦ f w m) (profileDomain a)) →
        (∀ k ≤ n, ∀ z : ProfilePoint, z.1 ∈ Icc a e →
          Summable (fun m : WaveLattice ↦ latticeWeight m ^ (j + 8 + 4 * n + 2 * h) *
            ‖iteratedFDerivWithin ℝ k (fun w ↦ f w m) (profileDomain a) z‖)) →
        (∀ k ≤ n, ∀ z : ProfilePoint, z.1 ∈ Icc a e →
          profileSlowWeight S b h z *
            profileJetSeminorm a f k (j + 8 + 4 * n + 2 * h) z ≤ A) →
        ∀ k ≤ n, ∀ z : ProfilePoint, z.1 ∈ Icc a e →
          profileSlowWeight S b h z *
            profileJetSeminorm a (labels.offIncidentDampedTransport a f) k j z ≤ K * A := by
  obtain ⟨C, hC, htransport⟩ :=
    IncidentLabels.exists_tsum_weighted_iteratedFDerivWithin_offIncidentDampedTransport_le b h
  let K := 2 * ((3 : ℝ) ^ n * (1 + C) * (1 + (Λ : ℝ) / 2) ^ (2 * n + h)) *
    profileJetLatticeConstant
  have hlat : 0 ≤ profileJetLatticeConstant :=
    tsum_nonneg (fun _ ↦ by positivity)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro N labels a e A S f ha hA hf hs hsource k hk z hz
  have hpoint (l : ℕ) (hl : l ≤ n) (m : WaveLattice)
      (_ : m ∈ labels.offIncidentResonances) (x : ProfilePoint) (hx : x.1 ∈ Icc a e) :
      ((1 + x.1) ^ b * (1 + Metric.infDist x.2 S) ^ h *
        latticeWeight m ^ ((j : ℤ) + 8 + 4 * (n : ℤ) + 2 * (h : ℤ))) *
        ‖iteratedFDerivWithin ℝ l (fun w ↦ f w m) (profileDomain a) x‖ ≤ A * (1 : ℝ) ^ (0 : ℝ) := by
    have hterm := (hs l hl x hx).le_tsum m (fun r _ ↦
      mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_lattice_weight r)) _) (norm_nonneg _))
    have hweighted := mul_le_mul_of_nonneg_left hterm
      (zero_le_one.trans (one_le_profile_slow_weight S b h x))
    have hcast : (j : ℤ) + 8 + 4 * (n : ℤ) + 2 * (h : ℤ) =
        ((j + 8 + 4 * n + 2 * h : ℕ) : ℤ) := by norm_cast
    rw [hcast, zpow_natCast, Real.one_rpow, mul_one]
    rw [profileSlowWeight, abs_of_nonneg (ha.trans hx.1), ← mul_assoc] at hweighted
    exact hweighted.trans (by
      simpa only [profileSlowWeight, abs_of_nonneg (ha.trans hx.1), profileJetSeminorm]
        using hsource l hl x hx)
  have hsum := (htransport labels (q := (j : ℤ)) (S := S) (f := f) n hΛ ha hA
    zero_lt_one hf hpoint k hk z hz).2
  simp only [zpow_natCast, Real.one_rpow, mul_one] at hsum
  rw [labels.profile_jet_seminorm_off_incident_damped_transport_eq, ← tsum_mul_left]
  simp only [profileSlowWeight, abs_of_nonneg (ha.trans hz.1), ← mul_assoc]
  exact hsum.trans_eq (by dsimp only [K]; ring)

/-- A family of rapid sources with a common weighted jet bound up to its scalar
loss `L i` yields bundled velocities with the same loss. The family may vary the
initial time, slab endpoint, and reference support independently. The estimate
covers the initial slice and in particular includes initial times in `[1/2, 1]`. -/
theorem exists_uniform_weighted_jet_seminorm_off_incident_velocity_le
    (hΛ : 0 < Λ) (n j b h : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {ι : Type*} {N : ℕ} (labels : IncidentLabels N Λ)
        {a e L : ι → ℝ} {S : ι → Set (ℝ × ℝ)}
        {f : ι → ProfilePoint → WaveLattice → ℂ} {M : ℝ}
        (ha : ∀ i, 0 ≤ a i) (hf : ∀ i, RapidProfile (a i) (S i) (f i)),
        0 ≤ M → (∀ i, 1 ≤ L i) →
        (∀ i k, k ≤ n → ∀ z : profileDomain (a i), z.val.1 ≤ e i →
          profileSlowWeight (S i) b h z *
            profileJetSeminorm (a i) (f i) k (j + 8 + 4 * n + 2 * h) z ≤ M * L i) →
        ∀ i k, k ≤ n → ∀ z : profileDomain (a i), z.val.1 ≤ e i →
          profileSlowWeight (S i) b h z *
            (labels.offIncidentVelocity (ha i) (hf i)).jetSeminorm k j z ≤ K * M * L i := by
  obtain ⟨K, hK, htransport⟩ :=
    exists_uniform_weighted_profile_jet_seminorm_off_incident_damped_transport_le hΛ n j b h
  refine ⟨K, hK, ?_⟩
  intro ι N labels a e L S f M ha hf hM hL hsource i k hk z hz
  rw [labels.jet_seminorm_off_incident_velocity_eq, mul_assoc]
  exact htransport labels (ha i) (mul_nonneg hM (zero_le_one.trans (hL i)))
    (fun m _ ↦ (hf i).1 m)
    (fun l _ x hx ↦ (hf i).summable_jet_seminorm l _ ⟨hx.1, mem_univ _⟩)
    (fun l hl x hx ↦ hsource i l hl ⟨x, ⟨hx.1, mem_univ _⟩⟩ hx.2)
    k hk z ⟨z.property.1, hz⟩

/-- The off-incident potential used in the higher equations has the same uniform
family estimate, with one additional source lattice power for the radial primitive. -/
theorem exists_uniform_weighted_jet_seminorm_off_incident_potential_le
    (labels : IncidentLabels N Λ) (hΛ : 0 < Λ) (n j b h : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {ι : Type*} {a e L : ι → ℝ} {S : ι → Set (ℝ × ℝ)}
        {f : ι → ProfilePoint → WaveLattice → ℂ} {M : ℝ}
        (ha : ∀ i, 0 ≤ a i) (hf : ∀ i, RapidProfile (a i) (S i) (f i)),
        0 ≤ M → (∀ i, 1 ≤ L i) →
        (∀ i k, k ≤ n → ∀ z : profileDomain (a i), z.val.1 ≤ e i →
          profileSlowWeight (S i) b h z *
            profileJetSeminorm (a i) (f i) k (j + 1 + 8 + 4 * n + 2 * h) z ≤ M * L i) →
        ∀ i k, k ≤ n → ∀ z : profileDomain (a i), z.val.1 ≤ e i →
          profileSlowWeight (S i) b h z *
            (labels.offIncidentPotential (ha i) (hf i)).jetSeminorm k j z ≤ K * M * L i := by
  obtain ⟨K, hK, hvelocity⟩ :=
    exists_uniform_weighted_jet_seminorm_off_incident_velocity_le hΛ n (j + 1) b h
  have hd : 0 ≤ (labels.d : ℝ) / 2 := by positivity
  refine ⟨(labels.d : ℝ) / 2 * K, mul_nonneg hd hK, ?_⟩
  intro ι a e L S f M ha hf hM hL hsource i k hk z hz
  have hbound := hvelocity labels ha hf hM hL hsource i k hk z hz
  have hprim := SlowProfile.jetSeminorm_radialPrimitive_le labels.d
    (labels.offIncidentVelocity (ha i) (hf i)) k j z
  have hpotential : labels.offIncidentPotential (ha i) (hf i) =
      SlowProfile.radialPrimitive labels.d (labels.offIncidentVelocity (ha i) (hf i)) :=
    SlowProfile.ext (fun w m ↦ (labels.off_incident_potential_apply (ha i) (hf i) w m).trans
      (SlowProfile.radialPrimitive_apply labels.d _ w m).symm)
  rw [hpotential]
  calc
    _ ≤ profileSlowWeight (S i) b h z * ((labels.d : ℝ) / 2 *
          (labels.offIncidentVelocity (ha i) (hf i)).jetSeminorm k (j + 1) z) :=
      mul_le_mul_of_nonneg_left hprim (zero_le_one.trans (one_le_profile_slow_weight _ _ _ _))
    _ = ((labels.d : ℝ) / 2) * (profileSlowWeight (S i) b h z *
          (labels.offIncidentVelocity (ha i) (hf i)).jetSeminorm k (j + 1) z) :=
      mul_left_comm _ _ _
    _ ≤ ((labels.d : ℝ) / 2 * K) * M * L i := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hbound hd

end IncidentLabels
end NLW
