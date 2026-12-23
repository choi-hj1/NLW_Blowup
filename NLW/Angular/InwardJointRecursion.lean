module

public import NLW.Angular.InwardHistoryDefect
public import NLW.Angular.AdjustedIteration
public import NLW.Angular.RoundDefect

import NLW.Angular.JointReality
import NLW.Angular.ResonantDefect

/-! # Joint-label residuals of the inward history

The completed slow coefficients solve the spherical heat equations with the
packet sources. On each packet core the joint residual is the round heat
correction relative to the Euclidean chart operator.
-/

public section

open Set

namespace NLW.InwardSequenceStage

open SlowProfile

variable {ι : Type*} {a aStar : ℝ} {J D d D₁ : ι → ℝ} {N Λ : ℕ}
variable (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
variable {hN₀ : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ}
variable {p : ∀ u k, InitialProfile a (incidentLabels hN₀ hΛ) ((P u).envelope k)}
variable {M : ℕ} {S : ℕ → InwardSequenceStage a (fun u ↦ (P u).count)}

local notation "A" => incidentLabels hN₀ hΛ
local notation "O" => inwardProfileOperators a (IncidentLabels.P A) (IncidentLabels.d A) Λ
local notation "Gb" => radialPotentialCoeff a c ℓ

/-- The trace-adjusted first solution solves the order-two heat equation
with the packet forcing evaluated on any stage of the history. -/
theorem History.first_heat_equation (hist : History P D₁ hN₀ hΛ p c ℓ M S)
    (hD : ∀ u, 1 ≤ D u)
    (hfirst : ∀ u, SolvesInwardSphericalHeat (J u)
      (globalFirstHeatSource N Λ (P u).centers (P u).envelope (P u).radius_ge_one (hD u))
      ((S 0).slow u 0))
    (hdiag : ∀ u k (s : ℝ), a < s → ∀ w,
      incidentHeatSource N Λ ((P u).envelope k) s w 0 =
        slowIncidentSource Finset.univ (fun _ ↦ incidentAmplitude N Λ ((P u).envelope k))
          (incidentVelocity N Λ) (angularDamping N Λ) s w)
    {s : ℕ} (hs : s ≤ M) (u : ι) :
    SolvesInwardSphericalHeat (J u)
      (inwardStepHeatSource (P u) A c ℓ 2 ((S s).fast u) ((S s).slow u)) ((S s).slow u 0) := by
  intro t y
  have hforce := packet_source_two_eq_globalFirstHeatSource (P u) (hD u) (p u) c
    ((S s).fast u) ((S s).slow u) ((hist.bounds s hs).leading u) (hdiag u) t y (ℓ := ℓ)
  rw [inwardStepHeatSource_apply_sphere, hforce, Complex.ofReal_re,
    (hist.agree_completed P (Nat.zero_le s) hs).2 u 0 le_rfl]
  exact hfirst u t y

/-- Each completed higher slow coefficient solves its spherical heat equation
with the packet forcing evaluated on the current stage. -/
theorem History.higher_heat_equation (hist : History P D₁ hN₀ hΛ p c ℓ M S)
    {n s : ℕ} (hn : 0 < n) (hns : n ≤ s) (hs : s ≤ M) (u : ι) :
    SolvesInwardSphericalHeat (J u)
      (inwardStepHeatSource (P u) A c ℓ (n + 2) ((S s).fast u) ((S s).slow u)) ((S s).slow u n) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have shortHistory : History P D₁ hN₀ hΛ p c ℓ s S :=
    ⟨fun j hj ↦ hist.bounds j (hj.trans hs), fun j hj ↦ hist.step j (hj.trans_le hs)⟩
  exact fun t y ↦ shortHistory.final_heat_equation P (show r < s by omega) u t y

/-- At every completed order on a projected packet core, the joint residual
is twice the Euclidean diffusion term minus twice the spherical diffusion
term. The order-two forcing comes from the adjusted first heat equation. -/
theorem History.residual_joint_eq_round_correction
    (hist : History P D₁ hN₀ hΛ p c ℓ M S)
    (ha : 0 ≤ a) (hc : c 0 = 1)
    (hrec : ∀ j : ℕ, 0 < j →
      (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0))
    (hforcing : ∀ u k,
      resonantModes (IncidentLabels.P A) (IncidentLabels.d A) Λ
        (firstInwardForcing (IncidentLabels.P A) (IncidentLabels.d A) Λ (p u k).F0 (p u k).qIn) = 0)
    (hquarter : ∀ u k (j : AngularIndex N), ∀ t ∈ Ici a, ∀ y,
      |angularTemporal N j * incidentAmplitude N Λ ((P u).envelope k) y *
        burgIntegral (angularDamping N Λ j) t| ≤ 1 / 4)
    (hD : ∀ u, 1 ≤ D u) (hJ : ∀ u, 12 * D u ≤ J u)
    (H₀ : ι → InwardSmoothBackground a)
    (hinit :
      let V := fun u k (_ : ℕ) ↦ (H₀ u).chart ((P u).centers k)
        (P u).chart_pos (P u).chart_lt (P u).chart_inside
      let F := fun u k ↦ (p u k).firstInwardInput
      let R := fun u k ↦ inwardResonantKnownResidual A ℓ 2 (F u k) (V u k) Gb
      ∃ hR : ∀ u k, RapidProfile a univ (R u k).representative,
        let G := fun u k ↦ inwardResonantSuccessor (IncidentLabels.P A) (IncidentLabels.d A) Λ
          (IncidentLabels.P_pos A) (IncidentLabels.d_pos A) ℓ 2
          (inwardAxialPotentialUpdate (IncidentLabels.P A) (IncidentLabels.d A) Λ 2
            (F u k) (V u k) Gb) (V u k) Gb
          (IncidentLabels.incidentTransportVelocity hN₀ hΛ ((P u).envelope_smooth k)
            ((P u).envelope_compact k) (hquarter u k) ha (hR u k))
        S 0 = initial P p (fun u k ↦ G u k 1) (fun u k ↦ G u k 2) H₀)
    (hfirst : ∀ u, SolvesInwardSphericalHeat (J u)
      (globalFirstHeatSource N Λ (P u).centers (P u).envelope (P u).radius_ge_one (hD u)) (H₀ u))
    (hdiag : ∀ u k (s : ℝ), a < s → ∀ w,
      incidentHeatSource N Λ ((P u).envelope k) s w 0 =
        slowIncidentSource Finset.univ (fun _ ↦ incidentAmplitude N Λ ((P u).envelope k))
          (incidentVelocity N Λ) (angularDamping N Λ) s w)
    {n s : ℕ} (hns : n ≤ s) (hs : s ≤ M)
    (u : ι) (k : Fin (P u).count) (t : Ici a) (y : UnitSphere)
    (hy : dist y ((P u).centers k) ≤ 3 * D u / J u) :
    let V := fun j ↦ ((S s).slow u j).chart ((P u).centers k)
      (P u).chart_pos (P u).chart_lt (P u).chart_inside
    let w := frameProjection ((P u).centers k) (J u • (y : Space))
    let z : profileDomain a := ⟨(t, w), t.property, mem_univ _⟩
    let v := fun q ↦ (((S s).slow u n).value
      (t, (J u)⁻¹ • frameChart ((P u).centers k) (J u) q) : ℂ)
    profileResidualCoeff O (kappa a) (ell a ℓ) (n + 2) ((S s).fast u k) V Gb z 0 =
      (2 : ℝ) • roundHeatDefect (J u) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) v w := by
  intro V w z v
  have defect := hist.defect_stages P ha hc hrec hforcing hquarter hD hJ H₀ hinit s hs
  let f := inwardStepHeatSource (P u) A c ℓ (n + 2) ((S s).fast u) ((S s).slow u)
  have hheat : SolvesInwardSphericalHeat (J u) f ((S s).slow u n) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · apply hist.first_heat_equation P hD _ hdiag hs
      intro u
      obtain ⟨_, hstart⟩ := hinit
      rw [hstart, initial_slow_zero]
      exact hfirst u
    · exact hist.higher_heat_equation P hn hns hs u
  have hshort : J u * dist y ((P u).centers k) < 5 * D u :=
    (mul_le_mul_of_nonneg_left hy (zero_le_one.trans (P u).radius_ge_one)).trans_lt (P u).taper_inside
  have hchart := ((S s).slow u n).chart_heat_operator_eq_of_spherical_heat
    ((P u).centers k) y (P u).chart_pos (P u).chart_lt (P u).chart_inside hshort t (f t y) (hheat t y)
  have hcore := InwardSmoothBackground.packetSource_eq_on_projected_core
    (IncidentLabels.P A) (IncidentLabels.d A) Λ c ℓ ((S s).slow u) ((S s).fast u)
    (P u).centers (P u).taper_pos (P u).taper_lt
    (P u).chart_pos (P u).chart_lt (P u).chart_inside (P u).taper_inside.le
    (P u).taper_separated (n + 2) t k y hy
  have him := im_inward_packet_heat_source_ambient_eq_zero (IncidentLabels.P A) (IncidentLabels.d A) Λ c ℓ
    (fun j w ↦ (((S s).slow u j).value w : ℂ))
    (fun j ↦ Complex.ofRealCLM.contDiff.comp_contDiffOn ((S s).slow u j).smooth)
    ((S s).fast u) (P u).centers (P u).taper_pos (P u).taper_lt
    (P u).chart_pos (P u).chart_lt (P u).chart_inside (n + 2)
    (fun _ _ _ _ _ ↦ Complex.conj_ofReal _)
    (fun l j _ z ↦ ((defect u l).regular j).2 z) t.property y
  have hsource : (f t y : ℂ) =
      inwardJointHeatSource (n + 2) (profileVelocity O ((S s).fast u k) V Gb)
        (profileVelocity O 0 0 Gb) z := by
    rw [← hcore]
    apply Complex.ext
    · rw [Complex.ofReal_re]
      exact inwardStepHeatSource_apply_sphere (P u) A c ℓ (n + 2)
        ((S s).fast u) ((S s).slow u) t y
    · have htrace := inwardPacketHeatSourceAmbient_restrict (IncidentLabels.P A)
        (IncidentLabels.d A) Λ c ℓ (fun j ↦ Complex.ofRealCLM ∘ ((S s).slow u j).value)
        (fun j ↦ Complex.ofRealCLM.contDiff.comp_contDiffOn ((S s).slow u j).smooth)
        ((S s).fast u) (P u).centers (P u).taper_pos (P u).taper_lt (P u).chart_pos
        (P u).chart_lt (P u).chart_inside (n + 2) t y
      exact (Complex.ofReal_im _).trans (him.symm.trans (congrArg Complex.im htrace))
  have hres := inward_residual_joint_eq_heat_defect (IncidentLabels.P A) (IncidentLabels.d A) Λ
    ℓ hc hrec ((S s).fast u k) V (i := n + 2) (by omega) (fun j _ ↦ (defect u k).joint_zero j) z
  change _ = 2 * (inwardJointHeatSource (n + 2)
    (profileVelocity O ((S s).fast u k) V Gb) (profileVelocity O 0 0 Gb) z -
      inwardChartHeatOperator (fun x ↦ (V n).representative x 0) z) at hres
  change inwardChartHeatOperator (fun x ↦ (V n).representative x 0) z =
    (f t y : ℂ) - (1 / 4 : ℝ) • ((J u ^ 2)⁻¹ •
      (iteratedFDeriv ℝ 2 v w ![w, w] + (2 : ℝ) • fderiv ℝ v w w)) at hchart
  rw [hres, ← hsource, hchart, sub_sub_cancel, roundHeatDefect, ContinuousLinearMap.id_apply,
    smul_smul, show (1 / 4 : ℝ) * (J u ^ 2)⁻¹ = 1 / (4 * J u ^ 2) by
      rw [div_mul_eq_div_div, div_eq_mul_inv (1 / 4 : ℝ)]]
  simp only [Complex.real_smul, Complex.ofReal_ofNat]

end NLW.InwardSequenceStage
