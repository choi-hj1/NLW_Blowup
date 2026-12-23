module

public import NLW.Acoustic.SeedStageSequence
public import NLW.Acoustic.SeedTaperHistory
public import NLW.Acoustic.SeedTaperFamily
public import NLW.Acoustic.SeedTaperOutgoingGood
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

/-! # The inward histories of all lengths with common first coefficients

Section 3.4, (3.30). The histories of all lengths are built from one choice of the packets, of the
first slow coefficient, of the radial solutions and of one infinite sequence of stages, on one range
of `ε`. All these data are chosen before the length. Only the constants of the bounds of all
coefficients of a history depend on its length.
-/

public section

noncomputable section

open Set Filter Metric
open scoped Topology ContDiff

namespace NLW

open SlowProfile InwardSequenceStage

/-- Histories of all lengths with the same packets, the same incident profiles, the same first slow
coefficient, the same radial solutions and the same sequence of stages, on the same range of `ε`.
The outgoing primitive of the packets belongs to the algebra of the slices on this range. -/
structure SeedStageHistories {N Λ : ℕ} (hN : 0 < N) (hΛ : 4 ≤ Λ) (aStar d : ℝ) extends
    SeedTaperHistory hN hΛ aStar d 0 where
  history_all : ∀ r u, History (fun _ : Unit ↦ packet u) (fun _ ↦ u.lossScale) hN hΛ
    (fun _ ↦ profile u) coeff (seedTaperEll N Λ aStar) r (stage u)
  slow_zero_all : ∀ u s, (stage u s).slow () 0 = heat u
  step_heat_all : ∀ u s, SolvesInwardSphericalHeat u.radius
    (inwardStepHeatSource (packet u) (incidentLabels hN hΛ) coeff (seedTaperEll N Λ aStar) 2
      ((stage u s).fast ()) ((stage u s).slow ())) ((stage u s).slow () 0)
  weighted_all : ∀ r n j b s : ℕ, ∃ C ≥ (0 : ℝ),
    (∀ q ≤ r, ∀ u k i, i ≤ q + 2 → ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain u.start,
      profileSlowWeight (tsupport ((packet u).envelope k)) b s z *
        ((stage u q).fast () k i).jetSeminorm l w z ≤ C * u.lossScale ^ (8 * i)) ∧
    ∀ q ≤ r, ∀ u i, i ≤ q → ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n →
      ∀ t ≥ u.start, ∀ y : UnitSphere,
        |scaledSphereWord u.radius w (fun x ↦ iteratedDerivWithin l
          (fun t' ↦ ((stage u q).slow () i).value (t', x)) (Ici u.start) t) y| ≤
            C * u.lossScale ^ (8 * i + 2) / (1 + t / u.lossScale ^ 2) ^ b
  sharp_fast_all : ∀ r n j : ℕ, ∃ C ≥ (0 : ℝ), ∀ u q, q ≤ r → ∀ k (z : profileDomain u.start),
    z.val.1 ≤ 2 → ((stage u q).fast () k 1).jetSeminorm n j z ≤ C
  outgoing_good : toSeedTaperHistory.family.atlas.Good toSeedTaperHistory.family.outgoing

namespace SeedStageHistories

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ}

/-- The history of length `r`. -/
@[expose] def level (E : SeedStageHistories hN hΛ aStar d) (r : ℕ) : SeedTaperHistory hN hΛ aStar d r :=
  { E.toSeedTaperHistory with
    history := E.history_all r
    slow_zero := fun u s _ ↦ E.slow_zero_all u s
    step_heat := fun u s _ ↦ E.step_heat_all u s
    weighted := E.weighted_all r
    sharp_fast := E.sharp_fast_all r }

end SeedStageHistories

/-- Section 3.5: the inward histories of all lengths exist with common first data. The order of the
choices is `aStar`, `Λ₀`, then `N` and `Λ ≥ Λ₀`, then the packet constant `d`, then the range of
`ε`, the packets and the sequence of stages. The length is not among the choices. -/
theorem exists_seedStageHistories :
    ∃ (aStar : ℝ) (Λ₀ : ℕ), 0 < aStar ∧ aStar ≤ 1 ∧ 4 ≤ Λ₀ ∧
      ∀ {N Λ : ℕ} (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ), Λ₀ ≤ Λ → ∀ d : ℝ, 1 ≤ d →
        Nonempty (SeedStageHistories (N := N) (Λ := Λ)
          ((by decide : 0 < (56033280 : ℕ)).trans_le hN) hΛ aStar d) := by
  classical
  obtain ⟨aStar, B, C, Λ₀, hStar, hStar₁, hΛ₀, hBC, hpackets⟩ :=
    exists_inward_packets_with_uniform_leading_margin
  refine ⟨aStar, Λ₀, hStar, hStar₁, hΛ₀, ?_⟩
  intro N Λ hN hΛ hΛlarge d hd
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
  obtain ⟨a₀, ha₀, hhist⟩ := exists_seedStage_history_adjusted
    hN hΛ Q B C hC c hd (fun u ↦ (hg u).1) (fun u ↦ (hg u).2.1)
    (fun u ↦ (hg u).2.2) henv hcorr
  obtain ⟨b, hb, _, hinc⟩ :=
    exists_uniform_weighted_packet_incident_jets_varying_start hN hΛ Q C hC henv
  obtain ⟨aDiag, haDiag, hdiagOnSlab⟩ := exists_inward_adjusted_step_start hN hΛ
  obtain ⟨aInit, haInit, hinitial⟩ := exists_initial_profile_for_joint_iteration_on_slab hN hΛ
  let aMin := max a₀ (max b (max aDiag aInit))
  have haMin : aMin < 1 := max_lt ha₀.2 (max_lt hb.2 (max_lt haDiag.2 haInit.2))
  obtain ⟨δ', hδ', hstart⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (eventually_inward_physical_start_and_radial_scale haMin)
  obtain ⟨η, hη, hgood⟩ := SeedTaperPacketFamily.exists_outgoing_good (aStar := aStar)
    (by omega : 2457600 ≤ N) (by omega : 0 < Λ) C hC
  let ε₀ := min δ (min δ' η)
  have hε₀ : 0 < ε₀ := lt_min hδ (lt_min hδ' hη)
  let I := SeedTaperIndex ℓ ε₀
  let i (u : I) : I₁ :=
    ⟨u.val, ⟨u.property.1.1, u.property.1.2.trans_le (min_le_left _ _)⟩, u.property.2⟩
  have hs' (u : I) : u.Scales d := hscale ε₀ (min_le_left _ _) u
  have hlate (u : I) : u.start ∈ Ico aMin 1 :=
    (hstart ⟨u.property.1.1, u.property.1.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩).1
  have haStart (u : I) : u.start ∈ Icc a₀ 1 :=
    ⟨(le_max_left _ _).trans (hlate u).1, (hlate u).2.le⟩
  have ha (u : I) : u.start ∈ Icc (1 / 2 : ℝ) 1 :=
    ⟨ha₀.1.trans (haStart u).1, (haStart u).2⟩
  choose pp H T hist₀ hzero₀ hheat₀ hnonneg hq hR hseed₀
    using fun u : I ↦ hhist u.start (haStart u)
  let P (u : I) := Q (i u)
  let p (u : I) := pp u (i u)
  let H₀ (u : I) := H u (i u)
  let S (u : I) (s : ℕ) := (T u s).reindex (fun _ : Unit ↦ i u)
  have hist (r : ℕ) (u : I) := (hist₀ u r).reindex (fun _ : Unit ↦ i u)
  have hzero (u : I) (s : ℕ) : (S u s).slow () 0 = H₀ u := hzero₀ u s (i u)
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
  have hstepHeat (u : I) (s : ℕ) :=
    (hist₀ u s).first_heat_equation Q (fun j ↦ (hg j).1)
      (fun j ↦ by rw [hzero₀ u 0 j]; exact (hheat₀ u j).2)
      (hdiag u) le_rfl (i u)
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
    rw [hzero u 0]
    have ht₀ := (hnonneg u).trans ht
    have hL : 1 ≤ u.lossScale := hD₁ u
    refine (hbheat.1 n b u l w hw t ht y).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ (hT₁ n b)) (by positivity))
    split
    · exact le_rfl
    · exact one_le_pow₀ hL
  have hbounds (r : ℕ) := History.exists_uniform_weighted_jets_of_varying_starts
    P (hist r) ha hD hJ hD₁ C (fun u ↦ henv (i u)) (fun u k ↦ tsupport ((P u).envelope k))
    hfast₀ hslow₀
  have hsharp (r : ℕ) := exists_uniform_first_jets_of_varying_starts hN₀ hΛ c ℓ
    P ha hnonneg hD hJ p H₀ S (hist r) C hC (fun u ↦ henv (i u)) hquarter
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
  let H₁ : SeedTaperHistory hN₀ hΛ aStar d 0 := {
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
    history := hist 0
    slow_zero := fun u s _ ↦ hzero u s
    step_heat := fun u s _ ↦ hstepHeat u s
    weighted := hbounds 0
    sharp_fast := fun n j ↦ by
      obtain ⟨Cf, _, hCf, _, h⟩ := hsharp 0 n j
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
    diag := fun u k t ht w ↦ hdiag u (i u) k t ht w }
  exact ⟨{
    toSeedTaperHistory := H₁
    history_all := hist
    slow_zero_all := hzero
    step_heat_all := hstepHeat
    weighted_all := hbounds
    sharp_fast_all := fun r n j ↦ by
      obtain ⟨Cf, _, hCf, _, h⟩ := hsharp r n j
      exact ⟨Cf, hCf, fun u q hq k z hz ↦ (h u q hq k z).2 hz⟩
    outgoing_good := hgood H₁.family
      (fun u ↦ (u.property.1.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le)
      fun u ↦ henv (i u) }⟩

end NLW
