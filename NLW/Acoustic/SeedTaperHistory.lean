module

public import NLW.Acoustic.SeedTaperIndex
public import NLW.Angular.InwardPhysicalExtension
public import NLW.Angular.InwardSlowEvaluatedRemainder
import NLW.Angular.InwardHistoryStart
import NLW.Angular.InwardJointRecursion
import NLW.Angular.InwardPhysicalScale
import NLW.Angular.InwardSlab
import NLW.Angular.InwardVaryFirst
import NLW.Angular.InwardVaryIncident
import NLW.Angular.InwardVaryInduction
import NLW.Angular.InwardVarySeed
import NLW.Angular.InwardVarySharp
import NLW.Angular.InwardRadialExact
import NLW.Radial.Center
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The inward histories for every odd exponent, with the sign margin

Section 3.5. One family of packets and of canonical histories, indexed by all pairs of a small `ε`
and an odd exponent in the rounding window, with the leading sign margin of the envelopes, the
bounds (3.30) of all orders, the bounded first coefficients near `κ = 1` and the heat trace. The
theorem `exists_inward_sign_history` has only one exponent for each `ε`.
-/

public section

noncomputable section

open Set Filter Metric
open scoped Topology ContDiff

namespace NLW

open SlowProfile InwardSequenceStage

/-- The value of `ℓ` attached to the angular construction. -/
@[expose] def seedTaperEll (N Λ : ℕ) (aStar : ℝ) : ℝ := (aStar / 16) / ((Λ : ℝ) ^ 2 * N)

/-- The inward histories through the stage `r` for all pairs of a small `ε` and an odd exponent in
the rounding window (Section 3.4, (3.30), Proposition 3.9, and the margin (3.25)). All constants are
independent of the pair. -/
structure SeedTaperHistory {N Λ : ℕ} (hN : 0 < N) (hΛ : 4 ≤ Λ) (aStar d : ℝ) (r : ℕ) where
  /-- The upper end of the range of `ε`. -/
  bound : ℝ
  bound_pos : 0 < bound
  scales : ∀ u : SeedTaperIndex (seedTaperEll N Λ aStar) bound, u.Scales d
  start_mem : ∀ u : SeedTaperIndex (seedTaperEll N Λ aStar) bound, u.start ∈ Ico (1 / 2 : ℝ) 1
  /-- The coefficients of the radial expansion. -/
  coeff : ℕ → ℝ
  coeff_zero : coeff 0 = 1
  coeff_one : coeff 1 = 2
  coeff_rec : ∀ j : ℕ, 0 < j →
    (j : ℝ) * radialStationaryLogCoeff coeff j = coeff j - (if j = 1 then 2 else 0)
  packet : ∀ u : SeedTaperIndex (seedTaperEll N Λ aStar) bound,
    InwardPacketData N Λ aStar u.radius u.packetScale d
  profile : ∀ u k, InitialProfile u.start (incidentLabels hN hΛ) ((packet u).envelope k)
  /-- The first slow coefficient `H₀`. -/
  heat : ∀ u : SeedTaperIndex (seedTaperEll N Λ aStar) bound, InwardSmoothBackground u.start
  stage : ∀ u : SeedTaperIndex (seedTaperEll N Λ aStar) bound,
    ℕ → InwardSequenceStage u.start (fun _ : Unit ↦ (packet u).count)
  /-- The slope of the radial solution for each value of `α`. -/
  radialSlope : ℝ → ℝ → ℝ
  history : ∀ u, History (fun _ : Unit ↦ packet u) (fun _ ↦ u.lossScale) hN hΛ
    (fun _ ↦ profile u) coeff (seedTaperEll N Λ aStar) r (stage u)
  slow_zero : ∀ u s, s ≤ r → (stage u s).slow () 0 = heat u
  step_heat : ∀ u s, s ≤ r → SolvesInwardSphericalHeat u.radius
    (inwardStepHeatSource (packet u) (incidentLabels hN hΛ) coeff (seedTaperEll N Λ aStar) 2
      ((stage u s).fast ()) ((stage u s).slow ())) ((stage u s).slow () 0)
  /-- (3.30) with decay away from the envelopes. -/
  weighted : ∀ n j b s : ℕ, ∃ C ≥ (0 : ℝ),
    (∀ q ≤ r, ∀ u k i, i ≤ q + 2 → ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain u.start,
      profileSlowWeight (tsupport ((packet u).envelope k)) b s z *
        ((stage u q).fast () k i).jetSeminorm l w z ≤ C * u.lossScale ^ (8 * i)) ∧
    ∀ q ≤ r, ∀ u i, i ≤ q → ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n →
      ∀ t ≥ u.start, ∀ y : UnitSphere,
        |scaledSphereWord u.radius w (fun x ↦ iteratedDerivWithin l
          (fun t' ↦ ((stage u q).slow () i).value (t', x)) (Ici u.start) t) y| ≤
            C * u.lossScale ^ (8 * i + 2) / (1 + t / u.lossScale ^ 2) ^ b
  /-- The first fast coefficient is bounded near one. -/
  sharp_fast : ∀ n j : ℕ, ∃ C ≥ (0 : ℝ), ∀ u q, q ≤ r → ∀ k (z : profileDomain u.start),
    z.val.1 ≤ 2 → ((stage u q).fast () k 1).jetSeminorm n j z ≤ C
  /-- The radial derivatives of `H₀` are bounded on the whole sphere. -/
  sharp_slow : ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ u l, l + 1 ≤ n → ∀ w : List (Fin 3 × Fin 3),
    l + 1 + w.length ≤ n → ∀ t ≥ u.start, ∀ y : UnitSphere,
      |scaledSphereWord u.radius w (fun x ↦ iteratedDerivWithin (l + 1)
        (fun t' ↦ (heat u).value (t', x)) (Ici u.start) t) y| ≤ C
  /-- The heat trace (3.26). -/
  heat_trace : ∀ j, ∃ C ≥ (0 : ℝ), ∀ u, ∀ w : List (Fin 3 × Fin 3), w.length ≤ j →
    ∀ y : UnitSphere, |scaledSphereWord u.radius w (fun z : UnitSphere ↦
      (packet u).correction z - (u.radius ^ 2)⁻¹ * sphereLaplacian
        (fun x : UnitSphere ↦ (heat u).value (1, x)) z) y| ≤ C * u.eps ^ (1 / 256 : ℝ)
  /-- The leading sign margin on the packets. -/
  margin : ∀ u k (y : UnitSphere), dist y ((packet u).centers k) ≤
      3 * u.packetScale / u.radius →
    let x := frameProjection ((packet u).centers k) (u.radius • (y : Space))
    let lam := (packet u).envelope k
    2 * seedTaperEll N Λ aStar + angularEnvelopeFunctional N Λ (lam x) +
        (packet u).correction y / 2 -
      (fderiv ℝ (angularFluxX N Λ lam) x (1, 0) +
        fderiv ℝ (angularFluxY N Λ lam) x (0, 1)) / 4 ≤ -(aStar / ((Λ : ℝ) ^ 2 * N)) / 2
  envelope_bound : ∃ B : ℕ → ℝ, (∀ j, 0 ≤ B j) ∧
    ∀ u k j x, ‖iteratedFDeriv ℝ j ((packet u).envelope k) x‖ ≤ B j
  slope_smooth : ∀ u : SeedTaperIndex (seedTaperEll N Λ aStar) bound,
    ContDiff ℝ ∞ (radialSlope u.alpha) ∧ Function.Odd (radialSlope u.alpha) ∧
      radialSlope u.alpha 0 = 0 ∧ deriv (radialSlope u.alpha) 0 = 2 * (1 - u.alpha) / 3 ∧
        ∀ t, t ≠ 0 → HasDerivAt (radialSlope u.alpha)
          (radialField u.alpha t (radialSlope u.alpha t)) t
  slope_ode : ∀ (u : SeedTaperIndex (seedTaperEll N Λ aStar) bound) t, 0 < t →
    DifferentiableAt ℝ (radialSlope u.alpha) t ∧ 0 < radialSlope u.alpha t ∧
      radialSlope u.alpha t < 1 - u.alpha ∧ 0 < deriv (radialSlope u.alpha) t ∧
        ((1 - (1 + 2 * u.alpha) * (radialSlope u.alpha t) ^ 2) /
          (1 - (radialSlope u.alpha t) ^ 2)) * deriv (radialSlope u.alpha) t =
            2 * (1 - u.alpha) - 2 * radialSlope u.alpha t * (Real.cosh t / Real.sinh t)
  slope_compare : ∀ (u : SeedTaperIndex (seedTaperEll N Λ aStar) bound) t, 0 < t →
    (1 - u.alpha) * radialReference t ≤ radialSlope u.alpha t ∧
      radialSlope u.alpha t ≤ radialReference t
  /-- The smallness of the incident velocities. -/
  quarter : ∀ u k (j : AngularIndex N), ∀ t ∈ Ici u.start, ∀ y,
    |angularTemporal N j * incidentAmplitude N Λ ((packet u).envelope k) y *
      burgIntegral (angularDamping N Λ j) t| ≤ 1 / 4
  /-- The first resonant forcing vanishes. -/
  forcing : ∀ u k, resonantModes (incidentLabels hN hΛ).P (incidentLabels hN hΛ).d Λ
    (firstInwardForcing (incidentLabels hN hΛ).P (incidentLabels hN hΛ).d Λ
      (profile u k).F0 (profile u k).qIn) = 0
  /-- The initial stage is the resonant correction of the incident profiles. -/
  initial_stage : ∀ u,
    let A := incidentLabels hN hΛ
    let V := fun k (_ : ℕ) ↦ (heat u).chart ((packet u).centers k)
      (packet u).chart_pos (packet u).chart_lt (packet u).chart_inside
    let F := fun k ↦ (profile u k).firstInwardInput
    let Gb := radialPotentialCoeff u.start coeff (seedTaperEll N Λ aStar)
    let R := fun k ↦ inwardResonantKnownResidual A (seedTaperEll N Λ aStar) 2 (F k) (V k) Gb
    ∃ hR : ∀ k, RapidProfile u.start univ (R k).representative,
      let G := fun k ↦ inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos (seedTaperEll N Λ aStar) 2
        (inwardAxialPotentialUpdate A.P A.d Λ 2 (F k) (V k) Gb) (V k) Gb
        (IncidentLabels.incidentTransportVelocity hN hΛ ((packet u).envelope_smooth k)
          ((packet u).envelope_compact k) (quarter u k)
          ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (start_mem u).1) (hR k))
      stage u 0 = initial (fun _ : Unit ↦ packet u) (fun _ ↦ profile u)
        (fun _ k ↦ G k 1) (fun _ k ↦ G k 2) (fun _ ↦ heat u)
  /-- The first heat equation of the spherical mean. -/
  first_heat : ∀ u (hD : 1 ≤ u.packetScale), SolvesInwardSphericalHeat u.radius
    (globalFirstHeatSource N Λ (packet u).centers (packet u).envelope
      (packet u).radius_ge_one hD) (heat u)
  /-- The incident heat source is the resonant part of the leading interaction. -/
  diag : ∀ u k (t : ℝ), u.start < t → ∀ w,
    incidentHeatSource N Λ ((packet u).envelope k) t w 0 =
      slowIncidentSource Finset.univ (fun _ ↦ incidentAmplitude N Λ ((packet u).envelope k))
        (incidentVelocity N Λ) (angularDamping N Λ) t w

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}

/-- The index set of a history. -/
abbrev Index (H : SeedTaperHistory hN hΛ aStar d r) : Type :=
  SeedTaperIndex (seedTaperEll N Λ aStar) H.bound

/-- The radial slope at a pair of parameters. -/
@[expose] def slope (H : SeedTaperHistory hN hΛ aStar d r) (u : H.Index) : ℝ → ℝ :=
  H.radialSlope u.alpha

end SeedTaperHistory

/-- Section 3.5: the inward histories exist, uniformly in all pairs of a small `ε` and an odd
exponent in the rounding window. The order of the choices is `aStar`, `Λ₀`, then `N` and `Λ ≥ Λ₀`,
then the packet constant `d` and the stage `r`, then the range of `ε`. -/
theorem exists_seedTaperHistory :
    ∃ (aStar : ℝ) (Λ₀ : ℕ), 0 < aStar ∧ aStar ≤ 1 ∧ 4 ≤ Λ₀ ∧
      ∀ {N Λ : ℕ} (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ), Λ₀ ≤ Λ → ∀ d : ℝ, 1 ≤ d → ∀ r : ℕ,
        Nonempty (SeedTaperHistory (N := N) (Λ := Λ)
          ((by decide : 0 < (56033280 : ℕ)).trans_le hN) hΛ aStar d r) := by
  classical
  obtain ⟨aStar, B, C, Λ₀, hStar, hStar₁, hΛ₀, hBC, hpackets⟩ :=
    exists_inward_packets_with_uniform_leading_margin
  refine ⟨aStar, Λ₀, hStar, hStar₁, hΛ₀, ?_⟩
  intro N Λ hN hΛ hΛlarge d hd r
  have hN₀ : 0 < N := (by decide : 0 < (56033280 : ℕ)).trans_le hN
  let A := incidentLabels hN₀ hΛ
  let ℓ := seedTaperEll N Λ aStar
  have hN₁ : 1 ≤ N := Nat.one_le_of_lt hN₀
  have hC (j : ℕ) := (hBC j).2
  have hℓ : 0 < ℓ := by
    have hΛpos : 0 < Λ := zero_lt_four.trans_le hΛ
    dsimp only [ℓ, seedTaperEll]
    positivity
  obtain ⟨c, hc₀, hc₁, _, hrec⟩ := exists_common_radial_series_with_log_identity
  obtain ⟨δ, hδ, hscale⟩ := exists_seedTaperIndex_scales (ℓ := ℓ) hℓ hd
  -- The packets are chosen on the largest range.
  let I₁ := SeedTaperIndex ℓ δ
  have hs (u : I₁) : u.Scales d := hscale δ le_rfl u
  have hg (u : I₁) := inward_packet_history_scale_bounds hd (hs u).d_le (hs u).packet_le
    (hs u).loss_le
  choose Q henv hcorr hlead using fun u : I₁ ↦
    hpackets hN₁ hΛlarge hd (hs u).d_le ((hs u).packet_le.trans (hs u).loss_le)
  obtain ⟨a₀, ha₀, hhist⟩ := exists_weighted_inward_packet_history_adjusted
    hN hΛ Q B C hC c r hd (fun u ↦ (hg u).1) (fun u ↦ (hg u).2.1)
    (fun u ↦ (hg u).2.2) henv hcorr
  obtain ⟨b, hb, _, hinc⟩ :=
    exists_uniform_weighted_packet_incident_jets_varying_start hN hΛ Q C hC henv
  obtain ⟨aDiag, haDiag, hdiagOnSlab⟩ := exists_inward_adjusted_step_start hN hΛ
  obtain ⟨aInit, haInit, hinitial⟩ := exists_initial_profile_for_joint_iteration_on_slab hN hΛ
  let aMin := max a₀ (max b (max aDiag aInit))
  have haMin : aMin < 1 := max_lt ha₀.2 (max_lt hb.2 (max_lt haDiag.2 haInit.2))
  obtain ⟨δ', hδ', hstart⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (eventually_inward_physical_start_and_radial_scale haMin)
  let ε₀ := min δ δ'
  have hε₀ : 0 < ε₀ := lt_min hδ hδ'
  let I := SeedTaperIndex ℓ ε₀
  let i (u : I) : I₁ :=
    ⟨u.val, ⟨u.property.1.1, u.property.1.2.trans_le (min_le_left _ _)⟩, u.property.2⟩
  have hs' (u : I) : u.Scales d := hscale ε₀ (min_le_left _ _) u
  have hlate (u : I) : u.start ∈ Ico aMin 1 :=
    (hstart ⟨u.property.1.1, u.property.1.2.trans_le (min_le_right _ _)⟩).1
  have haStart (u : I) : u.start ∈ Icc a₀ 1 :=
    ⟨(le_max_left _ _).trans (hlate u).1, (hlate u).2.le⟩
  have ha (u : I) : u.start ∈ Icc (1 / 2 : ℝ) 1 :=
    ⟨ha₀.1.trans (haStart u).1, (haStart u).2⟩
  choose pp H T hist₀ hzero₀ hheat₀ _ hnonneg hq hR hseed₀ _ _
    using fun u : I ↦ hhist u.start (haStart u)
  let P (u : I) := Q (i u)
  let p (u : I) := pp u (i u)
  let H₀ (u : I) := H u (i u)
  let S (u : I) (s : ℕ) := (T u s).reindex (fun _ : Unit ↦ i u)
  have hist (u : I) := (hist₀ u).reindex (fun _ : Unit ↦ i u)
  have hzero (u : I) (s : ℕ) (hs : s ≤ r) : (S u s).slow () 0 = H₀ u :=
    hzero₀ u s hs (i u)
  have hheat (u : I) := hheat₀ u (i u)
  have hD (u : I) := (hg (i u)).1
  have hJ (u : I) := (hg (i u)).2.1
  have hD₁ (u : I) := (hg (i u)).2.2
  have hquarter (u : I) := hq u (i u)
  have hseed (u : I) (k : Fin (P u).count) := hR u (i u) k
  have hstage₀ (u : I) :=
    (congrArg (fun U ↦ U.reindex (fun _ : Unit ↦ i u)) (hseed₀ u)).trans
      (reindex_initial Q _ _ _ _ _)
  have hdiag (u : I) (j : I₁) (k : Fin (Q j).count) :=
    (hdiagOnSlab (a := u.start)
      ((le_max_left aDiag aInit).trans ((le_max_right b _).trans
        ((le_max_right a₀ _).trans (hlate u).1)))
      ((Q j).envelope k) ((Q j).envelope_smooth k) ((Q j).envelope_range k)).1
  have hstepHeat (u : I) (s : ℕ) (hs : s ≤ r) :=
    (hist₀ u).first_heat_equation Q (fun j ↦ (hg j).1)
      (fun j ↦ by rw [hzero₀ u 0 (Nat.zero_le r) j]; exact (hheat₀ u j).2)
      (hdiag u) hs (i u)
  have hforcing (u : I) (k : Fin (P u).count) :
      resonantModes A.P A.d Λ (firstInwardForcing A.P A.d Λ (p u k).F0 (p u k).qIn) = 0 := by
    have hstart' : u.start ∈ Ico aInit 1 :=
      ⟨(le_max_right aDiag aInit).trans ((le_max_right b _).trans
        ((le_max_right a₀ _).trans (hlate u).1)), (hlate u).2⟩
    obtain ⟨q, hq⟩ := (hinitial u.start hstart' ((P u).envelope k)
      ((P u).envelope_smooth k) ((P u).envelope_range k)
      (fun j ↦ ⟨C j, hC j, henv (i u) k j⟩)).2
    have he : (p u k).qIn = q.qIn := by
      apply SlowProfile.ext
      intro z w
      rw [(p u k).qIn_apply, q.qIn_apply]
    rwa [(p u k).F0_eq, he, ← q.F0_eq]
  obtain ⟨T₁, T₂, _, hT₁, hT₂, _, hfirst⟩ :=
    exists_uniform_inward_first_heat_jets_of_packet_data hN₀ hΛ B C hC
  have hbheat := hfirst P (fun u ↦ ⟨hnonneg u, (ha u).2⟩) hd hD hJ hD₁
    (fun u ↦ henv (i u)) (fun u ↦ hcorr (i u)) H₀ (fun u ↦ (hheat u).1)
  have hfast₀ := exists_uniform_weighted_fast_jets_of_varying_seed
    P p H₀ (S₀ := fun u ↦ S u 0) ha hnonneg hD₁ C (fun u ↦ henv (i u)) hquarter
    (fun u ↦ ⟨hseed u, hstage₀ u⟩)
    (fun n j b' s ↦ by
      obtain ⟨E, hE, hh⟩ := hinc n j b' s
      exact ⟨E, hE, fun u k z ↦ (hh (fun _ ↦ u.start)
        (fun _ ↦ (le_max_left b _).trans ((le_max_right a₀ _).trans (hlate u).1))
        (pp u) (i u) k z).2⟩)
    (fun n j b ↦ ⟨T₂ n b, hT₂ n b, fun u k z ↦ hbheat.2.1 n j b u k z⟩)
  have hslow₀ (n b : ℕ) : ∃ E ≥ (0 : ℝ), ∀ (u : I) l (w : List (Fin 3 × Fin 3)),
      l + w.length ≤ n → ∀ t ≥ u.start, ∀ y : UnitSphere,
        |scaledSphereWord u.radius w (fun x ↦ iteratedDerivWithin l
          (fun t' ↦ ((S u 0).slow () 0).value (t', x)) (Ici u.start) t) y| ≤
          E * u.lossScale ^ 2 / (1 + t / u.lossScale ^ 2) ^ b := by
    refine ⟨T₁ n b, hT₁ n b, fun u l w hw t ht y ↦ ?_⟩
    rw [hzero u 0 (Nat.zero_le r)]
    have ht₀ := (hnonneg u).trans ht
    have hL : 1 ≤ u.lossScale := hD₁ u
    refine (hbheat.1 n b u l w hw t ht y).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ (hT₁ n b)) (by positivity))
    split
    · exact le_rfl
    · exact one_le_pow₀ hL
  have hbounds := History.exists_uniform_weighted_jets_of_varying_starts
    P hist ha hD hJ hD₁ C (fun u ↦ henv (i u)) (fun u k ↦ tsupport ((P u).envelope k))
    hfast₀ hslow₀
  have hsharp := exists_uniform_first_jets_of_varying_starts hN₀ hΛ c ℓ
    P ha hnonneg hD hJ p H₀ S hist C hC (fun u ↦ henv (i u)) hquarter
    (fun u ↦ ⟨hseed u, hstage₀ u⟩)
    (fun n m ↦ T₁ ((m + 1) + n) 0) (fun n m ↦ hT₁ ((m + 1) + n) 0)
    (fun u n m w hw t ht y ↦ by
      simpa only [Nat.add_one_ne_zero, ite_false, mul_one, pow_zero, div_one] using
        hbheat.1 ((m + 1) + n) 0 u (m + 1) w (Nat.add_le_add_left hw (m + 1)) t ht y)
  choose v hv ho hz hd₀ hf hvb using fun α : {α : ℝ // 0 < α ∧ α < 1} ↦
    exists_regular_radial_slope α.property.1 α.property.2
  let sl (α : ℝ) : ℝ → ℝ := if h : 0 < α ∧ α < 1 then v ⟨α, h⟩ else 0
  let αι (u : I) : {α : ℝ // 0 < α ∧ α < 1} :=
    ⟨u.alpha, (hs' u).alpha_pos, (hs' u).alpha_lt.trans (by norm_num)⟩
  have hsl (u : I) : sl u.alpha = v (αι u) := dite_eq_left (αι u).property
  obtain ⟨W, hW, hword⟩ := exists_inward_selected_heatTrace_word_bound hN₁ hΛ B C hC
  exact ⟨{
    bound := ε₀
    bound_pos := hε₀
    scales := hs'
    start_mem := fun u ↦ ⟨(ha u).1, (hlate u).2⟩
    coeff := c
    coeff_zero := hc₀
    coeff_one := hc₁
    coeff_rec := hrec
    packet := P
    profile := p
    heat := H₀
    stage := S
    radialSlope := sl
    history := hist
    slow_zero := hzero
    step_heat := hstepHeat
    weighted := hbounds
    sharp_fast := fun n j ↦ by
      obtain ⟨Cf, _, hCf, _, h⟩ := hsharp n j
      exact ⟨Cf, hCf, fun u q hq k z hz ↦ (h u q hq k z).2 hz⟩
    sharp_slow := fun n ↦ ⟨T₁ n 0, hT₁ n 0, fun u l _ w hw t ht y ↦ by
      have h1 := hbheat.1 n 0 u (l + 1) w hw t ht y
      simp only [Nat.add_one_ne_zero, ite_false, mul_one, pow_zero, div_one] at h1
      exact h1⟩
    heat_trace := fun j ↦ ⟨W j, hW j, fun u w hw y ↦
      hword u.eps_pos (hs' u).eps_le_one hd (hs' u).packet_le (hs' u).loss_le (P u) (hD u)
        (henv (i u)) (hcorr (i u)) (H₀ u) (hheat u).1 j w hw y⟩
    margin := fun u ↦ hlead (i u)
    envelope_bound := ⟨C, hC, fun u ↦ henv (i u)⟩
    slope_smooth := fun u ↦ by
      rw [hsl]
      exact ⟨hv (αι u), ho (αι u), hz (αι u), hd₀ (αι u), hf (αι u)⟩
    slope_ode := fun u t ht ↦ by
      rw [hsl]
      obtain ⟨hpos, hlt, heq, hder, _, _⟩ := hvb (αι u) t ht
      exact ⟨(hv (αι u)).differentiable (by simp) t, hpos, hlt, hder, heq⟩
    slope_compare := fun u t ht ↦ by
      rw [hsl]
      exact (hvb (αι u) t ht).2.2.2.2.2
    quarter := hquarter
    forcing := hforcing
    initial_stage := fun u ↦ ⟨hseed u, hstage₀ u⟩
    first_heat := fun u _ ↦ (hheat u).2
    diag := fun u k t ht w ↦ hdiag u (i u) k t ht w }⟩

end NLW
