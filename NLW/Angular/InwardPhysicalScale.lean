module

public import NLW.Angular.InwardVaryPhysical
public import NLW.Angular.InwardVaryExterior
public import NLW.Angular.InwardVaryMetric

import NLW.Angular.InwardEnvelopes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Canonical inward histories at the physical scales -/

public section

open Set Filter Metric
open scoped Topology

namespace NLW

open SlowProfile InwardSequenceStage

/-- The physical initial time lies in any prescribed late-start interval,
and the radial taper scale is at least four, for all sufficiently small
positive parameters. -/
theorem eventually_inward_physical_start_and_radial_scale {a₀ : ℝ} (ha₀ : a₀ < 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      (1 - ε ^ (1 / 8 : ℝ)) ∈ Ico a₀ 1 ∧ 4 ≤ ε ^ (-(1 / 32 : ℝ)) := by
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < (1 - a₀) ^ (8 : ℕ) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (pow_pos (sub_pos.mpr ha₀) _))
  have hK := (tendsto_atTop.mp
    (tendsto_rpow_neg_nhdsGT_zero (y := -(1 / 32 : ℝ)) (by norm_num))) 4
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0), hsmall, hK]
    with ε hε hεsmall hK
  have hroot : ((1 - a₀) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) = 1 - a₀ := by
    simpa only [Nat.cast_ofNat, one_div] using
      Real.pow_rpow_inv_natCast (sub_nonneg.mpr ha₀.le) (show (8 : ℕ) ≠ 0 by decide)
  have h := Real.rpow_lt_rpow (le_of_lt (show 0 < ε from hε)) hεsmall
    (by norm_num : (0 : ℝ) < 1 / 8)
  rw [hroot] at h
  exact ⟨⟨by linarith only [h], sub_lt_self _ (Real.rpow_pos_of_pos hε _)⟩, hK⟩

/-- At the paper scales, one family of canonical singleton histories works for every positive
epsilon below a single cutoff. Each parameter has a nearest odd exponent greater than five and a
nonempty packet. The fast and slow jet budgets and the sharp first-coefficient bounds are uniform
across the family. The same histories give exterior taper errors on the shrinking slab and round
metric errors on the closed packet cores, including the scaled finite sum of joint residual
coefficients. -/
theorem exists_uniform_inward_singleton_histories_physical_scale
    {N Λ : ℕ} (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) (M : ℕ) : (by
  exact
    let hN₀ : 0 < N := (by decide : 0 < (56033280 : ℕ)).trans_le hN
    let A := incidentLabels hN₀ hΛ
    ∀ (d : ℝ), 1 ≤ d →
    ∃ (aStar : ℝ) (c : ℕ → ℝ) (ε₀ : ℝ), 0 < ε₀ ∧
      let ℓ := (aStar / 16) / ((Λ : ℝ) ^ 2 * N)
      0 < aStar ∧ aStar ≤ 1 ∧ 0 < ℓ ∧ c 0 = 1 ∧ c 1 = 2 ∧
      (∀ j : ℕ, 0 < j →
        (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0)) ∧
      let I := Ioo (0 : ℝ) ε₀
      let ε : I → ℝ := Subtype.val
      let L := fun u => ε u ^ 2 * ℓ
      let D := fun u => ε u ^ (-1 / 256 : ℝ)
      let D₁ := fun u => ε u ^ (-1 / 128 : ℝ)
      let K := fun u => ε u ^ (-(1 / 32 : ℝ))
      let a := fun u => 1 - ε u ^ (1 / 8 : ℝ)
      ∃ exponent : I → ℕ,
        let α := fun u => 2 / ((exponent u : ℝ) - 1)
        let J := fun u => nullSphereRadius (α u * L u)
        (∀ η > (0 : ℝ), ∃ u : I, ε u < η) ∧
        (∀ u, Odd (exponent u) ∧ 5 < exponent u ∧
          |(exponent u : ℝ) - (1 + 2 * L u * Real.exp (1 / ε u))| ≤ 1 ∧
          0 < α u ∧ |1 / α u - L u * Real.exp (1 / ε u)| ≤ 1 / 2 ∧
          ε u ≤ 1 ∧ d ≤ D u ∧ 120 * D u ≤ D₁ u ∧ D₁ u ≤ J u ∧
          a u ∈ Ico (1 / 2 : ℝ) 1 ∧ 4 ≤ K u ∧
          K u / D₁ u ^ 2 = ε u ^ (-(1 / 64 : ℝ))) ∧
        ∃ (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) d)
          (p : ∀ u k, InitialProfile (a u) A ((P u).envelope k))
          (H₀ : ∀ u, InwardSmoothBackground (a u))
          (S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit => (P u).count))
          (hD : ∀ u, 1 ≤ D u) (ha : ∀ u, 0 ≤ a u)
          (hquarter : ∀ u k (j : AngularIndex N), ∀ t ∈ Ici (a u), ∀ y,
            |angularTemporal N j * incidentAmplitude N Λ ((P u).envelope k) y *
              burgIntegral (angularDamping N Λ j) t| ≤ 1 / 4),
          (∀ u k, ((P u).packets k).Nonempty) ∧
          (∀ u, InwardSequenceStage.History (fun _ : Unit => P u) (fun _ => D₁ u)
            hN₀ hΛ (fun _ => p u) c ℓ M (S u)) ∧
          (∀ u,
            let packet := fun _ : Unit => P u
            let V := fun r k m => ((S u r).slow () m).chart ((P u).centers k)
              (P u).chart_pos (P u).chart_lt (P u).chart_inside
            let Gb := radialPotentialCoeff (a u) c ℓ
            (let V₀ := fun k (_ : ℕ) => (H₀ u).chart ((P u).centers k)
               (P u).chart_pos (P u).chart_lt (P u).chart_inside
             let F := fun k => (p u k).firstInwardInput
             let R := fun k => inwardResonantKnownResidual A ℓ 2 (F k) (V₀ k) Gb
             ∃ hR : ∀ k, RapidProfile (a u) univ (R k).representative,
               let G := fun k => inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2
                 (inwardAxialPotentialUpdate A.P A.d Λ 2 (F k) (V₀ k) Gb) (V₀ k) Gb
                 (IncidentLabels.incidentTransportVelocity hN₀ hΛ ((P u).envelope_smooth k)
                   ((P u).envelope_compact k) (hquarter u k) (ha u) (hR k))
               S u 0 = InwardSequenceStage.initial packet (fun _ => p u)
                 (fun _ k => G k 1) (fun _ k => G k 2) (fun _ => H₀ u)) ∧
            (∀ k, resonantModes A.P A.d Λ
              (firstInwardForcing A.P A.d Λ (p u k).F0 (p u k).qIn) = 0) ∧
            (∀ k (t : ℝ), a u < t → ∀ w,
              incidentHeatSource N Λ ((P u).envelope k) t w 0 =
                slowIncidentSource Finset.univ (fun _ => incidentAmplitude N Λ ((P u).envelope k))
                  (incidentVelocity N Λ) (angularDamping N Λ) t w) ∧
            let source := globalFirstHeatSource N Λ (P u).centers (P u).envelope
              (P u).radius_ge_one (hD u)
            (inward_adjusted_heat_rule (J u) (D₁ u) (P u).correction 0 source (H₀ u) ∧
              SolvesInwardSphericalHeat (J u) source (H₀ u)) ∧
            (∀ r ≤ M, (S u r).slow () 0 = H₀ u) ∧
            (∀ r ≤ M, SolvesInwardSphericalHeat (J u)
              (inwardStepHeatSource (P u) A c ℓ 2 ((S u r).fast ()) ((S u r).slow ()))
              ((S u r).slow () 0)) ∧
            (∀ r ≤ M, ∀ k, InwardDefectStage (p u k) ℓ ((S u r).fast () k) (V r k) Gb (r + 2)) ∧
            (∀ r ≤ M, ∀ k j, j ≤ r + 2 → ∀ (z : profileDomain (a u)) (q : WaveLattice), q ≠ 0 →
              profileResidualCoeff (inwardProfileOperators (a u) A.P A.d Λ)
                (kappa (a u)) (ell (a u) ℓ) j ((S u r).fast () k) (V r k) Gb z q = 0)) ∧
          (∀ n j b s : ℕ, ∃ C ≥ (0 : ℝ),
            (∀ r ≤ M, ∀ u k m, m ≤ r + 2 → ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain (a u),
              profileSlowWeight (tsupport ((P u).envelope k)) b s z *
                ((S u r).fast () k m).jetSeminorm l w z ≤ C * D₁ u ^ (8 * m)) ∧
            (∀ r ≤ M, ∀ u m, m ≤ r → ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n →
              ∀ t ≥ a u, ∀ y : UnitSphere,
                |scaledSphereWord (J u) w (fun v => iteratedDerivWithin l
                  (fun t' => ((S u r).slow () m).value (t', v)) (Ici (a u)) t) y| ≤
                  C * D₁ u ^ (8 * m + 2) / (1 + t / D₁ u ^ 2) ^ b)) ∧
          (∀ n j : ℕ, ∃ Cfast Cheat : ℝ, 0 ≤ Cfast ∧ 0 ≤ Cheat ∧
            ∀ u r, r ≤ M → ∀ k (z : profileDomain (a u)),
              (kappaDerivation (a u) (((S u r).slow () 0).chart ((P u).centers k)
                (P u).chart_pos (P u).chart_lt (P u).chart_inside)).jetSeminorm n j z ≤ Cheat ∧
              (z.val.1 ≤ 2 → ((S u r).fast () k 1).jetSeminorm n j z ≤ Cfast)) ∧
          (∃ η > (0 : ℝ), ∀ (w : List (ℝ × ℝ)) (n j b s : ℕ) (q loss : ℝ),
            ∃ C ≥ (0 : ℝ), ∀ u, ε u ≤ η → ∀ r ≤ M, ∀ k m,
              ∀ z : profileDomain (a u), |z.val.1 - 1| ≤ ε u ^ (1 / 8 : ℝ) →
              let F := (S u r).fast () k m
              let W := profileSlowWeight (tsupport ((P u).envelope k)) b s z
              ε u ^ (-loss) * (W * (inwardTaperFast (D u) F - F).jetSeminorm n j z) ≤ C * ε u ^ q ∧
              ε u ^ (-loss) * (W * (inwardTaperCommutator (D u) w F).jetSeminorm n j z) ≤
                C * ε u ^ q) ∧
          (∀ j m : ℕ, ∃ C ≥ (0 : ℝ), ∃ η > (0 : ℝ), ∀ u, ε u < η →
            ∀ r ≤ M, ∀ k (t : Ici (a u)) (y : UnitSphere),
            dist y ((P u).centers k) ≤ 3 * D u / J u →
            let z : ProfilePoint := (t, frameProjection ((P u).centers k) (J u • (y : Space)))
            let R := jointResidualRepresentative (P u) hN₀ hΛ c ℓ (S u r) k
            (∀ n ≤ r, ‖iteratedFDerivWithin ℝ j (R n) (profileDomain (a u)) z‖ ≤ C * ε u ^ m) ∧
            ‖iteratedFDerivWithin ℝ j
              (fun x => ∑ n ∈ Finset.range (r + 1), (ε u ^ (n + 2) : ℝ) • R n x)
              (profileDomain (a u)) z‖ ≤ (M + 1 : ℝ) * C * ε u ^ (m + 2))) := by
  classical
  intro hN₀ A d hd
  obtain ⟨aStar, c, hStar, hStar₁, hℓ, hc₀, hc₁, hrec, hfamily⟩ :=
    exists_uniform_weighted_inward_singleton_histories_varying_start hN hΛ M
  let ℓ : ℝ := (aStar / 16) / ((Λ : ℝ) ^ 2 * N)
  obtain ⟨δ, hδ, hscales⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (eventually_exists_odd_inward_envelope_scales hℓ hd)
  let I₁ := Ioo (0 : ℝ) δ
  have hdata (u : I₁) := hscales u.property
  choose exponent hodd hfive hnear hrounded using fun u : I₁ => (hdata u).2.2.2.2.2.2
  let α₁ (u : I₁) : ℝ := 2 / ((exponent u : ℝ) - 1)
  let J₁ (u : I₁) := nullSphereRadius (α₁ u * (u.val ^ 2 * ℓ))
  let chartScale (u : I₁) := u.val ^ (-1 / 256 : ℝ)
  let heatScale (u : I₁) := u.val ^ (-1 / 128 : ℝ)
  obtain ⟨P₁, a₀, ha₀, hgeom, p₁, H₁, S₁, hnonneg₁, hquarter₁, hproperties, hbounds, hsharp⟩ :=
    hfamily I₁ J₁ chartScale heatScale d hd (fun u => (hdata u).2.2.2.1)
      (fun u => (hdata u).2.2.2.2.2.1) (fun u => (hrounded u).2.2)
  obtain ⟨δ', hδ', hstart⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (eventually_inward_physical_start_and_radial_scale ha₀.2)
  let ε₀ := min δ δ'
  have hε₀ : 0 < ε₀ := lt_min hδ hδ'
  refine ⟨aStar, c, ε₀, hε₀, hStar, hStar₁, hℓ, hc₀, hc₁, hrec, ?_⟩
  intro I ε L D D₁ K a
  let f (u : I) : I₁ := ⟨u.val, u.property.1, u.property.2.trans_le (min_le_left _ _)⟩
  have hlate (u : I) : a u ∈ Ico a₀ 1 ∧ 4 ≤ K u :=
    hstart ⟨u.property.1, u.property.2.trans_le (min_le_right _ _)⟩
  let g (u : I) : I₁ × {t : ℝ // t ∈ Ico a₀ 1} := (f u, ⟨a u, (hlate u).1⟩)
  refine ⟨fun u => exponent (f u), ?_⟩
  intro α J
  have hε (u : I) : 0 < ε u := u.property.1
  have hε₁ (u : I) : ε u ≤ 1 := (hdata (f u)).2.1
  have hdD (u : I) : d ≤ D u := (hdata (f u)).2.2.2.1
  have hD (u : I) : 1 ≤ D u := (hgeom (f u)).1
  have hJ (u : I) : 12 * D u ≤ J u := (hgeom (f u)).2
  have hlong (u : I) : 1 ≤ D₁ u := (hdata (f u)).2.2.2.2.1
  have ha (u : I) : a u ∈ Ico (1 / 2 : ℝ) 1 :=
    ⟨ha₀.1.trans (hlate u).1.1, (hlate u).1.2⟩
  have hα (u : I) : 0 < α u := (hrounded (f u)).1
  have hround (u : I) : |1 / α u - L u * Real.exp (1 / ε u)| ≤ 1 / 2 :=
    (hrounded (f u)).2.1
  have hchartScale (u : I) : D u = ε u ^ (-(1 / 256 : ℝ)) := by
    simp only [D, neg_div]
  have hheatScale (u : I) : D₁ u = ε u ^ (-(1 / 128 : ℝ)) := by
    simp only [D₁, neg_div]
  let P : ∀ u : I, InwardPacketData N Λ aStar (J u) (D u) d := fun u => P₁ (f u)
  let p := fun u : I => p₁ (g u)
  let H₀ := fun u : I => H₁ (g u)
  let S := fun u : I => S₁ (g u)
  have hist (u : I) := (hproperties (g u)).1
  have hinit (u : I) := (hproperties (g u)).2.1
  have hforcing (u : I) := (hproperties (g u)).2.2.1
  have hdiag (u : I) := (hproperties (g u)).2.2.2.1
  have hzero (u : I) := (hproperties (g u)).2.2.2.2.1
  have hheat (u : I) := (hproperties (g u)).2.2.2.2.2.1
  have hstepHeat (u : I) := (hproperties (g u)).2.2.2.2.2.2.1
  have hdefect (u : I) := (hproperties (g u)).2.2.2.2.2.2.2.1
  have hcancel (u : I) := (hproperties (g u)).2.2.2.2.2.2.2.2
  have hquarter (u : I) := hquarter₁ (g u)
  refine ⟨?_, ?_, P, p, H₀, S, hD, fun u => hnonneg₁ (g u), hquarter,
    fun u k => (P u).packets_nonempty (zero_lt_one.trans_le hd) (hdD u) k,
    hist, fun u => ⟨hinit u, hforcing u, hdiag u, hheat u, hzero u, hstepHeat u, hdefect u,
      hcancel u⟩, ?_, ?_, ?_, ?_⟩
  · intro η hη
    let e := min ε₀ η / 2
    have hmin := lt_min hε₀ hη
    have he : e < min ε₀ η := half_lt_self hmin
    exact ⟨⟨e, half_pos hmin, he.trans_le (min_le_left _ _)⟩, he.trans_le (min_le_right _ _)⟩
  · intro u
    refine ⟨hodd (f u), hfive (f u), hnear (f u), hα u, hround u, hε₁ u,
      hdD u, (hdata (f u)).2.2.2.2.2.1, (hrounded (f u)).2.2, ha u, (hlate u).2, ?_⟩
    dsimp only [K, D₁]
    rw [← Real.rpow_two, ← Real.rpow_mul (hε u).le, ← Real.rpow_sub (hε u)]
    norm_num
  · intro n j b s
    obtain ⟨C, hC, hfast, hslow⟩ := hbounds n j b s
    exact ⟨C, hC,
      fun r hr u k m hm l hl w hw z => hfast r hr (g u) k m hm l hl w hw z,
      fun r hr u m hm l w hw t ht y => hslow r hr (g u) m hm l w hw t ht y⟩
  · intro n j
    obtain ⟨Cfast, Cheat, hfast, hheat, h⟩ := hsharp n j
    exact ⟨Cfast, Cheat, hfast, hheat, fun u => h (g u)⟩
  · exact InwardSequenceStage.History.exists_uniform_exterior_taper_error_of_varying_starts
      (ε := ε) (D₁ := D₁) P hist hε hε₁ hchartScale (fun _ => zero_lt_one.trans_le hd)
      hdD hJ hc₀ hrec hforcing hquarter H₀ (fun u _ => hinit u) hlong
      (fun u => (hheatScale u).le) (fun n j s => by
        obtain ⟨C, hC, hfast, _⟩ := hbounds n j 0 s
        exact ⟨C, hC, fun r hr u => hfast r hr (g u)⟩)
  · intro j m
    obtain ⟨C, hC, η, hη, hmetric⟩ :=
      InwardSequenceStage.History.exists_norm_joint_residual_jet_le_pow_of_varying_starts
        (ε := ε) (α := α) (D₁ := D₁) P hist (fun u => ⟨(ha u).1, (ha u).2.le⟩)
        hc₀ hrec hforcing hquarter hD hJ hlong H₀ hinit (fun u => (hheat u).2) hdiag
        hℓ hchartScale hheatScale (fun _ => rfl) j m (by
          obtain ⟨C, hC, _, hslow⟩ := hbounds (j + 2) 0 0 0
          exact ⟨C, hC, fun r hr u => hslow r hr (g u)⟩)
    exact ⟨C, hC, η, hη, fun u hu => hmetric u ⟨hε u, hu⟩ (hα u) (hround u)⟩

end NLW
