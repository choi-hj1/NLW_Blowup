module

public import NLW.Radial.JoinedActualWaveBudget

import all NLW.Radial.JoinedActualWaveBudget
import all NLW.Angular.InwardFirstPhysical
import NLW.Angular.UniformLineFourier
import NLW.Angular.InverseLabelJets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform bounds of the harmonics of the incident waves

(5.6), for the incident waves in Lemma 6.2. A chart contains a number of packets which grows as `ε →
0`, so its envelope is not a fixed function. The envelopes of all charts have common bounds of their
derivatives (Lemma 3.7). The constants of the bounds of the harmonics of the incident waves depend
on `N`, `Λ`, these common bounds, the direction and the requested orders; they are the same for all
envelopes with the same bounds. Smoothness and decay hold under the hypotheses of
`exists_uniform_incidentHarmonic_jets`.
-/

public section

open Set
open scoped ContDiff

namespace NLW

/-- An envelope of a chart in slow coordinates: a smooth function of compact support with values in
`[0, 1]` whose derivatives of order `m` are at most `B m`. The support may be large. -/
structure IsWavePacketEnvelope (B : ℕ → ℝ) (lam : ℝ × ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ lam
  compact : HasCompactSupport lam
  mem_Icc : ∀ y, lam y ∈ Icc (0 : ℝ) 1
  jets : ∀ m y, ‖iteratedFDeriv ℝ m lam y‖ ≤ B m

variable {N : ℕ} {Λ : ℝ}

private theorem amplitude_eq (lam : ℝ × ℝ → ℝ) : incidentAmplitude N Λ lam =
    fun y => (245760 / (Λ ^ 2 * (N : ℝ))) • lam y := by
  funext y
  rw [incidentAmplitude, smul_eq_mul]
  ring

private theorem abs_amplitude_le {B : ℕ → ℝ} {lam : ℝ × ℝ → ℝ} (h : IsWavePacketEnvelope B lam)
    (y : ℝ × ℝ) : |incidentAmplitude N Λ lam y| ≤ 245760 / (Λ ^ 2 * (N : ℝ)) := by
  have h₀ : 0 ≤ 245760 / (Λ ^ 2 * (N : ℝ)) := by positivity
  rw [amplitude_eq]
  change |245760 / (Λ ^ 2 * (N : ℝ)) * lam y| ≤ _
  rw [abs_mul, abs_of_nonneg h₀, abs_of_nonneg (h.mem_Icc y).1]
  exact mul_le_of_le_one_right h₀ (h.mem_Icc y).2

private theorem amplitude_jets {B : ℕ → ℝ} {lam : ℝ × ℝ → ℝ} (h : IsWavePacketEnvelope B lam)
    (m : ℕ) (y : ℝ × ℝ) : ‖iteratedFDeriv ℝ m (incidentAmplitude N Λ lam) y‖ ≤
      245760 / (Λ ^ 2 * (N : ℝ)) * B m := by
  have h₀ : 0 ≤ 245760 / (Λ ^ 2 * (N : ℝ)) := by positivity
  rw [amplitude_eq, iteratedFDeriv_const_smul_apply' (h.smooth.contDiffAt.of_le (by simp)),
    norm_smul, Real.norm_of_nonneg h₀]
  exact mul_le_mul_of_nonneg_left (h.jets m y) h₀

/-- The line of the lattice which carries the harmonics of one direction. -/
private def line : WaveLattice := ((1, 0), (0, 0))

private theorem line_ne : line.1 ≠ 0 := by decide

private theorem latticeWeight_line (l : ℤ) : latticeWeight (l • line) = 1 + |(l : ℝ)| := by
  have h := lattice_weight_sub_one_zsmul l line
  have h₁ : latticeWeight line = 2 := by norm_num [line, latticeWeight, quadHeight]
  rw [h₁, show (2 : ℝ) - 1 = 1 by norm_num, mul_one] at h
  linarith only [h]

private theorem harmonic_eq (lam : ℝ × ℝ → ℝ) (i : AngularIndex N) (l : ℤ) :
    (fun z : ProfilePoint => coveredLineCoefficients line 1 (angularOffset N i)
      (fun x => incidentWave N Λ lam i (x.1, x.2.1, x.2.2)) z (l • line)) =
        joinedActualWaveIncidentHarmonic N Λ lam i l := by
  funext z
  simp only [coveredLineCoefficients, Nat.cast_one, one_mul]
  exact line_wave_coefficients_apply_zsmul line_ne _ l

private theorem mixed_bound {a b : ℝ} {i : AngularIndex N} {lam : ℝ × ℝ → ℝ} {K : ℕ → ℝ} {E : ℝ}
    (hK : ∀ m, 0 ≤ K m)
    (hjet : ∀ m (x : ℝ × (ℝ × ℝ) × ℝ), a ≤ x.1 →
      ‖iteratedFDerivWithin ℝ m (incidentWave N Λ lam i) (Ici a ×ˢ (univ : Set ((ℝ × ℝ) × ℝ))) x‖ ≤
        K m * Real.exp (-b * (x.1 - 1)))
    (hg : ContDiffOn ℝ ∞ (incidentWave N Λ lam i ∘ LinearIsometryEquiv.prodAssoc ℝ ℝ (ℝ × ℝ) ℝ)
      (profileDomain a ×ˢ univ)) {z : ProfilePoint} (hz : z ∈ profileDomain a) {r : ℕ}
    (hE : (1 + |z.1|) ^ r * Real.exp (-b * (z.1 - 1)) ≤ E) (n m : ℕ) (t : ℝ)
    (v : Fin n → ProfilePoint) :
    (1 + |z.1|) ^ r * ‖lineMixedJet a (incidentWave N Λ lam i ∘
      LinearIsometryEquiv.prodAssoc ℝ ℝ (ℝ × ℝ) ℝ) n m z v t‖ ≤ K (n + m) * E * ∏ j, ‖v j‖ := by
  let e := LinearIsometryEquiv.prodAssoc ℝ ℝ (ℝ × ℝ) ℝ
  let s := Ici a ×ˢ (univ : Set ((ℝ × ℝ) × ℝ))
  have hs : UniqueDiffOn ℝ s := (uniqueDiffOn_Ici a).prod uniqueDiffOn_univ
  have hpre : e ⁻¹' s = profileDomain a ×ˢ (univ : Set ℝ) := by
    ext x
    exact ⟨fun hx => ⟨⟨hx.1, trivial⟩, trivial⟩, fun hx => ⟨hx.1.1, trivial⟩⟩
  have hh := norm_lineMixedJet_le_joint hg n m hz v t
  have hnorm : ‖iteratedFDerivWithin ℝ (n + m) (incidentWave N Λ lam i ∘ e)
      (profileDomain a ×ˢ univ) (z, t)‖ ≤ K (n + m) * Real.exp (-b * (z.1 - 1)) := by
    rw [← hpre, e.norm_iteratedFDerivWithin_comp_right _ hs (x := (z, t)) ⟨hz.1, mem_univ _⟩]
    exact hjet _ _ hz.1
  have hv : 0 ≤ ∏ j, ‖v j‖ := Finset.prod_nonneg fun j _ => norm_nonneg (v j)
  have hW : 0 ≤ (1 + |z.1|) ^ r := by positivity
  calc
    _ ≤ (1 + |z.1|) ^ r * ((K (n + m) * Real.exp (-b * (z.1 - 1))) * ∏ j, ‖v j‖) :=
      mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right hnorm hv)) hW
    _ = K (n + m) * ((1 + |z.1|) ^ r * Real.exp (-b * (z.1 - 1))) * ∏ j, ‖v j‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE (hK _)) hv

/-- The constant of the bounds of the harmonics. -/
private noncomputable def lineConstant (K : ℕ → ℝ) (E : ℝ) (n j : ℕ) : ℝ :=
  latticeWeight line ^ j * max (K n * E)
    (2 ^ (j + 2) * (((1 : ℕ) : ℝ) ^ (j + 2) * (K (n + (j + 2)) * E))) * lineFourierSummationConstant

private theorem lineConstant_nonneg {K : ℕ → ℝ} (hK : ∀ m, 0 ≤ K m) {E : ℝ} (hE : 0 ≤ E)
    (n j : ℕ) : 0 ≤ lineConstant K E n j :=
  mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_lattice_weight line)) j)
    ((mul_nonneg (hK n) hE).trans (le_max_left _ _))) (tsum_nonneg fun _ => by positivity)

private theorem harmonic_bound {a b : ℝ} {i : AngularIndex N} {lam : ℝ × ℝ → ℝ} {K : ℕ → ℝ} {E : ℝ}
    (hK : ∀ m, 0 ≤ K m) (hE₀ : 0 ≤ E)
    (hjet : ∀ m (x : ℝ × (ℝ × ℝ) × ℝ), a ≤ x.1 →
      ‖iteratedFDerivWithin ℝ m (incidentWave N Λ lam i) (Ici a ×ˢ (univ : Set ((ℝ × ℝ) × ℝ))) x‖ ≤
        K m * Real.exp (-b * (x.1 - 1)))
    (hg : ContDiffOn ℝ ∞ (incidentWave N Λ lam i ∘ LinearIsometryEquiv.prodAssoc ℝ ℝ (ℝ × ℝ) ℝ)
      (profileDomain a ×ˢ univ))
    (hper : ∀ y ∈ profileDomain a, Function.Periodic (fun t => (incidentWave N Λ lam i ∘
      LinearIsometryEquiv.prodAssoc ℝ ℝ (ℝ × ℝ) ℝ) (y, t)) (2 * Real.pi))
    {z : ProfilePoint} (hz : z ∈ profileDomain a) {r : ℕ}
    (hE : (1 + |z.1|) ^ r * Real.exp (-b * (z.1 - 1)) ≤ E) (n j : ℕ) (l : ℤ) :
    (1 + |z.1|) ^ r * ((1 + |(l : ℝ)|) ^ j *
      ‖iteratedFDerivWithin ℝ n (joinedActualWaveIncidentHarmonic N Λ lam i l)
        (profileDomain a) z‖) ≤ lineConstant K E n j := by
  have hmix := mixed_bound hK hjet hg hz hE n
  have h := profileJetSeminorm_covered_line_le_of_mixed_bounds line_ne (M := 1) (N := 1)
    Real.two_pi_pos (by simp) (angularOffset N i) hg hper n j hz (W := (1 + |z.1|) ^ r)
    (by positivity) (mul_nonneg (hK n) hE₀)
    (fun t _ v => by simpa only [Nat.add_zero] using hmix 0 t v)
    (fun t _ v => hmix (j + 2) t v)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h.2
  have h₁ := h.1.le_tsum (l • line) fun q _ =>
    mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_lattice_weight q)) _) (norm_nonneg _)
  rw [latticeWeight_line] at h₁
  refine le_trans (le_of_eq ?_) h₁
  rw [← harmonic_eq]
  rfl

private theorem wave_regular {a b : ℝ} {i : AngularIndex N} {lam : ℝ × ℝ → ℝ}
    (hb : b = angularDamping N Λ i) (hA : ContDiff ℝ ∞ (incidentAmplitude N Λ lam))
    (hq : ∀ t ≥ a, ∀ y, |angularTemporal N i * incidentAmplitude N Λ lam y * burgIntegral b t| ≤
      1 / 4) :
    ContDiffOn ℝ ∞ (incidentWave N Λ lam i ∘ LinearIsometryEquiv.prodAssoc ℝ ℝ (ℝ × ℝ) ℝ)
      (profileDomain a ×ˢ univ) ∧
    ∀ y ∈ profileDomain a, Function.Periodic (fun t => (incidentWave N Λ lam i ∘
      LinearIsometryEquiv.prodAssoc ℝ ℝ (ℝ × ℝ) ℝ) (y, t)) (2 * Real.pi) := by
  subst hb
  constructor
  · have h₁ : ContDiffOn ℝ ∞ (incidentWave N Λ lam i) {x | a ≤ x.1} := fun x hx =>
      (contDiffAt_burgWave hA ((hq x.1 hx _).trans_lt (by norm_num))).contDiffWithinAt
    refine h₁.comp (LinearIsometryEquiv.prodAssoc ℝ ℝ (ℝ × ℝ) ℝ).contDiff.contDiffOn ?_
    intro x hx
    exact hx.1.1
  · intro y hy
    change Function.Periodic (fun t => burgWave (angularDamping N Λ i) (angularTemporal N i)
      (incidentVelocity N Λ i) (incidentAmplitude N Λ lam) (y.1, y.2, t)) _
    exact periodic_burgWave ((hq y.1 hy.1 _).trans_lt (by norm_num))

/-- (5.6), for the incident waves in Lemma 6.2: the derivatives of the harmonics of the incident
waves decrease rapidly in the harmonic and in `κ` (on `κ ≥ 1 - δ`). The constant `C` depends on `N`,
`Λ`, the common bounds `B` of the derivatives of the envelopes, the direction `i` and the orders
`r`, `n`, `j`, and is the same for all envelopes with the bounds `B`. The number `δ > 0` depends on
`N`, `Λ`; it is not the damping parameter. -/
theorem exists_uniform_incidentHarmonic_jets (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) :
    ∃ δ > (0 : ℝ), ∀ B : ℕ → ℝ, (∀ m, 0 ≤ B m) → ∀ (i : AngularIndex N) (r n j : ℕ),
      ∃ C ≥ (0 : ℝ), ∀ lam : ℝ × ℝ → ℝ, IsWavePacketEnvelope B lam →
        (∀ l, ContDiffOn ℝ ∞ (joinedActualWaveIncidentHarmonic N Λ lam i l)
          (profileDomain (1 - δ))) ∧
        ∀ z ∈ profileDomain (1 - δ), ∀ l : ℤ, (1 + |z.1|) ^ r * ((1 + |(l : ℝ)|) ^ j *
          ‖iteratedFDerivWithin ℝ n (joinedActualWaveIncidentHarmonic N Λ lam i l)
            (profileDomain (1 - δ)) z‖) ≤ C := by
  obtain ⟨δ₁, hδ₁, hquarter⟩ := exists_incident_common_slab hΛ hN
  obtain ⟨δ₂, hδ₂, hsmooth⟩ := exists_joinedActualWave_incident_harmonic_jets hN hΛ
  have hN₁ : 1 ≤ N := (by decide : 1 ≤ (56033280 : ℕ)).trans hN
  have hΛp : 0 < Λ := (by norm_num : (0 : ℝ) < 4).trans_le hΛ
  let δ := min (1 / 2) (min δ₁ δ₂)
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min hδ₁ hδ₂)
  have hd₀ : δ ≤ 1 / 2 := min_le_left _ _
  have hd₁ : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hd₂ : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδ, fun B hB i r n j => ?_⟩
  let a := 1 - δ
  let b := angularDamping N Λ i
  have ha : 1 / 2 ≤ a := by linarith only [hd₀]
  have hb : 0 < b := (show 0 < Λ ^ 2 / 256 by positivity).trans_le
    (angular_damping_bounds hN₁ Λ i).1
  have hc : 0 ≤ 245760 / (Λ ^ 2 * (N : ℝ)) := by positivity
  obtain ⟨K, hK, hjet⟩ := exists_uniform_burgWave_jet (ν := angularTemporal N i) hb
    (incidentVelocity N Λ i) (fun m => 245760 / (Λ ^ 2 * (N : ℝ)) * B m)
    fun m => mul_nonneg hc (hB m)
  obtain ⟨E, hE, hexp⟩ := exists_weighted_exp_bound hb r
  refine ⟨lineConstant K E n j, lineConstant_nonneg hK hE n j, fun lam hlam => ?_⟩
  have hA : ContDiff ℝ ∞ (incidentAmplitude N Λ lam) := by
    rw [amplitude_eq]
    exact hlam.smooth.const_smul _
  have hq (t : ℝ) (ht : t ≥ a) (y : ℝ × ℝ) : |angularTemporal N i * incidentAmplitude N Λ lam y *
      burgIntegral b t| ≤ 1 / 4 := hquarter i (abs_amplitude_le hlam y)
    ((sub_le_sub_left hd₁ 1).trans ht)
  have hjet' (m : ℕ) (x : ℝ × (ℝ × ℝ) × ℝ) (hx : a ≤ x.1) :
      ‖iteratedFDerivWithin ℝ m (incidentWave N Λ lam i) (Ici a ×ˢ (univ : Set ((ℝ × ℝ) × ℝ))) x‖ ≤
        K m * Real.exp (-b * (x.1 - 1)) :=
    hjet a (incidentAmplitude N Λ lam) ha hA (amplitude_jets hlam) hq m x hx
  obtain ⟨hg, hper⟩ := wave_regular rfl hA hq
  exact ⟨fun l => ((hsmooth lam hlam.smooth hlam.compact hlam.mem_Icc i).1 l).mono
    fun z hz => ⟨(sub_le_sub_left hd₂ 1).trans hz.1, hz.2⟩,
    fun z hz l => harmonic_bound hK hE hjet' hg hper hz (hexp z.1 (ha.trans hz.1)) n j l⟩

end NLW
