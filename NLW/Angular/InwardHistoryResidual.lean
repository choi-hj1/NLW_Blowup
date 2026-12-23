module

public import NLW.Angular.InwardSequence
public import NLW.Angular.DefectIteration

import NLW.Angular.HeatCausality
import NLW.Angular.LineEmbedding
import NLW.Angular.PrincipalSuccessor

/-! # Endpoint residuals in a finite inward history

The axial and transported increments lie in the principal kernel. Together
with the earlier heat agreements, this preserves the residual through the
top order of each stage.
-/

public section

open Set
open scoped ContDiff BigOperators

namespace NLW

open SlowProfile

/-- Every mode of the assembled transport velocity has zero inward symbol.
The covered formula is supported on the entire primitive line, whose constant
harmonic also has zero symbol. -/
theorem IncidentLabels.incident_transport_velocity_apply_of_symbol_ne_zero
    {N Λ : ℕ} {a : ℝ} {E : Set (ℝ × ℝ)} {lam : ℝ × ℝ → ℝ}
    {R : ProfilePoint → WaveLattice → ℂ} (hN : 0 < N) (hΛ : 4 ≤ Λ)
    (hlam : ContDiff ℝ ∞ lam) (hcompact : HasCompactSupport lam)
    (hquarter : ∀ (i : AngularIndex N), ∀ t ∈ Ici a, ∀ y,
      |angularTemporal N i * incidentAmplitude N Λ lam y *
        burgIntegral (angularDamping N Λ i) t| ≤ 1 / 4)
    (ha : 0 ≤ a) (hR : RapidProfile a E R) (z : profileDomain a) {q : WaveLattice}
    (hq : latticeInwardSymbol (incidentLabels hN hΛ).P (incidentLabels hN hΛ).d Λ q ≠ 0) :
    IncidentLabels.incidentTransportVelocity hN hΛ hlam hcompact hquarter ha hR z q = 0 := by
  let A := incidentLabels hN hΛ
  rw [IncidentLabels.incident_transport_velocity_apply]
  have hoff : A.offIncidentVelocity ha (hR.mul_lattice_damping Λ) z q = 0 := by
    by_contra hn
    exact hq ((A.support_off_incident_velocity ha _ z hn).1.2)
  rw [hoff, zero_add]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  unfold IncidentLabels.incidentLineSolution coveredLineCoefficients lineWaveCoefficients
  apply line_embedding_apply_of_not_mem_range
  rintro ⟨k, rfl⟩
  exact hq (A.primitive_harmonic_inward_symbol_eq_zero i k)

private theorem axial_update_pred_apply_of_symbol_ne_zero {a : ℝ} {P d Λ i : ℕ}
    (F H Gb : ℕ → SlowProfile a) (z : profileDomain a) {q : WaveLattice}
    (hq : latticeInwardSymbol P d Λ q ≠ 0) :
    inwardAxialPotentialUpdate P d Λ i F H Gb (i - 1) z q = F (i - 1) z q := by
  have hm : q ∉ meanOscillationModes := by
    intro h
    exact hq (by simp [latticeInwardSymbol, planarNormSq, h.1, quadValue])
  unfold inwardAxialPotentialUpdate
  rw [Function.update_self, SlowProfile.add_apply, mask_apply, indicator_of_mem hm,
    axial_mean_potential_apply_of_notMem _ _ _ _ z hm, add_zero]

private theorem profile_sub_apply {a : ℝ} (f g : SlowProfile a) (z : profileDomain a)
    (q : WaveLattice) : (f - g) z q = f z q - g z q := by
  change SlowProfile.eval z (f - g) q = _
  rw [map_sub, RapidSeries.sub_apply, SlowProfile.eval_apply, SlowProfile.eval_apply]

namespace InwardSequenceStage

variable {ι : Type*} {a aStar : ℝ} {J D d D₁ : ι → ℝ} {N Λ : ℕ}
variable (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
variable {hN₀ : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ}

/-- Completing the fast coefficient at order `r + 2` adds only principal
kernel modes. The axial replacement and the primitive of the transported
velocity both preserve every coefficient off the zero set of the symbol. -/
theorem Step.principal_increment_eq_zero {r : ℕ}
    {S T : InwardSequenceStage a (fun u ↦ (P u).count)}
    (step : Step P D₁ hN₀ hΛ c ℓ (r + 3) S T) (u : ι) (k : Fin (P u).count) :
    let A := incidentLabels hN₀ hΛ
    let O := inwardProfileOperators a A.P A.d Λ
    profilePrincipal O (T.fast u k (r + 2) - S.fast u k (r + 2)) = 0 := by
  intro A O
  obtain ⟨ha₀, hquarter, hR, hupdate, _⟩ := step.fast_update
  let V (m : ℕ) := (T.slow u m).chart ((P u).centers k)
    (P u).chart_pos (P u).chart_lt (P u).chart_inside
  let Gb := radialPotentialCoeff a c ℓ
  let Fz := Function.update (S.fast u k) (r + 3) (0 : SlowProfile a)
  let Fa := inwardAxialPotentialUpdate A.P A.d Λ (r + 3) Fz V Gb
  let U := IncidentLabels.incidentTransportVelocity hN₀ hΛ
    ((P u).envelope_smooth k) ((P u).envelope_compact k) (hquarter u k) ha₀ (hR u k)
  have hup : T.fast u k = inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ
      (r + 3) Fa V Gb U := hupdate u k
  have hpred : r + 3 - 1 = r + 2 := by omega
  have hprim : T.fast u k (r + 2) - Fa (r + 2) = radialPrimitive A.d U := by
    rw [hup]
    simpa only [hpred] using
      inwardResonantSuccessor_sub_axial_at_pred A.P_pos A.d_pos ℓ
        (show 2 ≤ r + 3 by omega) Fa V Gb U
  apply SlowProfile.ext
  intro z q
  rw [inward_profile_principal_apply, SlowProfile.zero_apply]
  by_cases hq : latticeInwardSymbol A.P A.d Λ q = 0
  · rw [hq, Complex.ofReal_zero, zero_mul]
  · have hU : U z q = 0 :=
      IncidentLabels.incident_transport_velocity_apply_of_symbol_ne_zero
        hN₀ hΛ _ _ _ ha₀ _ z hq
    have hsame : T.fast u k (r + 2) z q = Fa (r + 2) z q := by
      apply sub_eq_zero.mp
      rw [← profile_sub_apply, hprim, radialPrimitive_apply, latticeRadialPrimitive, hU, zero_div]
    have haxial : Fa (r + 2) z q = Fz (r + 2) z q := by
      have h := axial_update_pred_apply_of_symbol_ne_zero (i := r + 3) Fz V Gb z hq
      change Fa (r + 3 - 1) z q = Fz (r + 3 - 1) z q at h
      rwa [hpred] at h
    have hFz : Fz (r + 2) = S.fast u k (r + 2) :=
      Function.update_of_ne (by omega) _ _
    rw [profile_sub_apply, hsame, haxial, hFz, sub_self, mul_zero]

/-- The order-`r + 2` residual at stage `r` agrees with the same chart
residual at every later stage. -/
theorem History.residual_eq_top
    {p : ∀ u k, InitialProfile a (incidentLabels hN₀ hΛ) ((P u).envelope k)} {M : ℕ}
    {S : ℕ → InwardSequenceStage a (fun u ↦ (P u).count)}
    (hist : History P D₁ hN₀ hΛ p c ℓ M S) {r s : ℕ} (hrs : r ≤ s) (hs : s ≤ M)
    (u : ι) (k : Fin (P u).count) :
    let A := incidentLabels hN₀ hΛ
    let O := inwardProfileOperators a A.P A.d Λ
    let Gb := radialPotentialCoeff a c ℓ
    let V := fun n j ↦ ((S n).slow u j).chart ((P u).centers k)
      (P u).chart_pos (P u).chart_lt (P u).chart_inside
    profileResidualCoeff O (kappa a) (ell a ℓ) (r + 2) ((S s).fast u k) (V s) Gb =
      profileResidualCoeff O (kappa a) (ell a ℓ) (r + 2) ((S r).fast u k) (V r) Gb := by
  intro A O Gb V
  by_cases he : s = r
  · subst s
    rfl
  have step := hist.step r (by omega)
  have hprincipal :
      profilePrincipal O ((S (r + 1)).fast u k (r + 2)) -
        profilePrincipal O ((S r).fast u k (r + 2)) = 0 := by
    apply SlowProfile.ext
    intro z q
    have hp := congrArg (fun f : SlowProfile a ↦ f z q) (step.principal_increment_eq_zero P u k)
    change profilePrincipal O (((S (r + 1)).fast u k (r + 2)) -
      ((S r).fast u k (r + 2))) z q = (0 : SlowProfile a) z q at hp
    simp only [O, inward_profile_principal_apply, profile_sub_apply, mul_sub] at hp ⊢
    exact hp
  calc
    _ = profileResidualCoeff O (kappa a) (ell a ℓ) (r + 2)
          ((S (r + 1)).fast u k) (V (r + 1)) Gb :=
      hist.residual_eq P (r := r + 1) (by omega) hs (by omega) u k
    _ = profileResidualCoeff O (kappa a) (ell a ℓ) (r + 2)
          ((S r).fast u k) (V (r + 1)) Gb := by
      rw [profileResidualCoeff_eq_add_of_agree_below O (kappa a) (ell a ℓ) (V (r + 1)) Gb
        (fun j hj ↦ step.fast_eq u k j (by omega)), hprincipal, add_zero]
    _ = _ := profileResidualCoeff_eq_of_slow_agree_below O (kappa a) (ell a ℓ)
      ((S r).fast u k) Gb (i := r + 3) (by omega) (fun j hj ↦ by
        dsimp only [V]
        rw [step.slow_eq u j hj])

/-- If the source stage has only a joint heat defect, its top residual
continues to vanish away from the joint label at later stages. -/
theorem History.residual_top_off_joint_zero
    {p : ∀ u k, InitialProfile a (incidentLabels hN₀ hΛ) ((P u).envelope k)} {M : ℕ}
    {S : ℕ → InwardSequenceStage a (fun u ↦ (P u).count)}
    (hist : History P D₁ hN₀ hΛ p c ℓ M S) {r s : ℕ} (hrs : r ≤ s) (hs : s ≤ M)
    (u : ι) (k : Fin (P u).count) :
    let A := incidentLabels hN₀ hΛ
    let O := inwardProfileOperators a A.P A.d Λ
    let Gb := radialPotentialCoeff a c ℓ
    let V := fun n j ↦ ((S n).slow u j).chart ((P u).centers k)
      (P u).chart_pos (P u).chart_lt (P u).chart_inside
    InwardDefectStage (p u k) ℓ ((S r).fast u k) (V r) Gb (r + 2) →
      ∀ (z : profileDomain a) (q : WaveLattice), q ≠ 0 →
        profileResidualCoeff O (kappa a) (ell a ℓ) (r + 2) ((S s).fast u k) (V s) Gb z q = 0 := by
  intro A O Gb V stage z q hq
  rw [hist.residual_eq_top P hrs hs u k]
  exact stage.residual_off_joint_zero _ le_rfl z q hq

end InwardSequenceStage

end NLW
