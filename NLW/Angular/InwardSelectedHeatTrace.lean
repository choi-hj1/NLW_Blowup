module

public import NLW.Angular.InwardSignMean
public import NLW.Angular.InwardVaryChoice
public import NLW.Angular.GlobalFirstSource

import NLW.Angular.EnvelopeWords
import NLW.Angular.FluxDivergence
import NLW.Angular.FirstHeatSolution
import NLW.Angular.HeatTraceTheorem
import NLW.Angular.InwardHistoryStart
import NLW.Angular.InwardPhysicalScale
import NLW.Angular.RotationJets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The first heat trace of the inward packet history -/

public section

open Set Metric Filter
open scoped ContDiff Topology

namespace NLW

/-- The original adjusted heat rule identifies the first coefficient with the
cell-balanced solution used in the endpoint trace estimate. The constants
are uniform over all packet data with the specified physical jet budgets. -/
theorem exists_inward_selected_heatTrace_word_bound
    {N Λ : ℕ} (hN : 1 ≤ N) (hΛ : 4 ≤ Λ)
    (B C : ℕ → ℝ) (hC : ∀ m, 0 ≤ C m) :
    ∃ K : ℕ → ℝ, (∀ n, 0 ≤ K n) ∧
      ∀ {ε J d : ℝ}, 0 < ε → ε ≤ 1 → 1 ≤ d →
        let D := ε ^ (-1 / 256 : ℝ)
        let D₁ := ε ^ (-1 / 128 : ℝ)
        let a := 1 - ε ^ (1 / 8 : ℝ)
        120 * D ≤ D₁ → D₁ ≤ J →
        ∀ {aStar : ℝ} (P : InwardPacketData N Λ aStar J D d) (hD : 1 ≤ D),
          (∀ k m x, ‖iteratedFDeriv ℝ m (P.envelope k) x‖ ≤ C m) →
          (∀ m x, ‖iteratedFDeriv ℝ m (fun z : Space =>
            ((Λ : ℝ) ^ 2 * N) * P.correction z) x‖ ≤ B m * ((d / J)⁻¹) ^ m) →
          ∀ H₀ : InwardSmoothBackground a,
            inward_adjusted_heat_rule J D₁ P.correction 0
              (globalFirstHeatSource N Λ P.centers P.envelope P.radius_ge_one hD) H₀ →
            ∀ n (w : List (Fin 3 × Fin 3)), w.length ≤ n → ∀ y : UnitSphere,
              |scaledSphereWord J w (fun z : UnitSphere =>
                P.correction z - (J ^ 2)⁻¹ * sphereLaplacian (fun v : UnitSphere =>
                  H₀.value (1, v)) z) y| ≤ K n * ε ^ (1 / 256 : ℝ) := by
  obtain ⟨A, hA, hsource⟩ :=
    exists_globalFirstHeatSource_derivative_bounds hN (zero_lt_four.trans_le hΛ) C hC
  choose W hW hword using fun n => exists_bound_scaledSphereWord_of_iteratedFDeriv_const_mul B n
  obtain ⟨T, hT, htrace⟩ := exists_angularHeatAdjusted_trace_bound
  let K (n : ℕ) := T * (W (n + 2) + A (n + 4) 0 2)
  refine ⟨K, fun n => mul_nonneg hT.le (add_nonneg (hW _) (hA _ _ _)), ?_⟩
  intro ε J d hε hε₁ hd D D₁ a hDD₁ hD₁J aStar P hD henv hcorr H₀ hactual
  have hΛr : (4 : ℝ) ≤ Λ := by exact_mod_cast hΛ
  have hScale : 1 ≤ (Λ : ℝ) ^ 2 * N :=
    one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ 4).trans hΛr)) (Nat.one_le_cast.mpr hN)
  obtain ⟨_, _, ha, ha₁, _⟩ := trace_scales_bounds hε hε₁
  let f := globalFirstHeatSource N Λ P.centers P.envelope P.radius_ge_one hD
  have hf : ContDiff ℝ ∞ (Function.uncurry f) :=
    contDiff_globalFirstHeatSource P.envelope_smooth P.radius_ge_one hD
  have hs := hsource P.geometry P.radius_ge_one hD P.envelope_smooth henv a ha
  have hdec : HasScaledSphereSourceDecay J a 1 f := by
    intro w j
    refine ⟨A w.length 0 j, hA _ _ _, fun t ht y => ?_⟩
    simpa only [iteratedDerivWithin_zero, div_one] using
      hs t ht w.length 0 j 0 le_rfl w le_rfl y
  obtain ⟨U, hU, hUi, _, _, hb⟩ := htrace (ε := ε) hε hε₁ hDD₁ hD₁J
    P.count_pos P.geometry hf P.correction_smooth hdec P.cell_mean_zero
  obtain ⟨V, hV, hVi, hvalue⟩ := hactual
  have he : (fun y : UnitSphere => H₀.value (1, y)) =
      angularHeatAdjusted J D₁ a f P.correction U 1 := by
    rw [← angularHeatAdjusted_congr_initial_extension (F := P.correction)
      hV hU (fun z => (hVi z).trans (hUi z).symm)]
    exact funext (hvalue 1 ha₁)
  intro n w hw y
  rw [he]
  exact (hb w (add_nonneg (hW (n + 2)) (hA (n + 4) 0 2))
    (fun v hv z => (hword (n + 2) P.radius_ge_one hd hScale P.correction_smooth
      (fun m _ x => hcorr m x) v (hv.trans (Nat.add_le_add_right hw 2)) z).trans
        (le_add_of_nonneg_right (hA _ _ _)))
    (fun v hv t ht z => by
      have h := hs t ht (n + 4) 0 2 0 le_rfl v (hv.trans (Nat.add_le_add_right hw 4)) z
      rw [iteratedDerivWithin_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hW _))
        (inv_nonneg.mpr (sq_nonneg _)))) y).2

/-- Spherical word estimates for the discrepancy control ordinary jets of the
round trace on the full closed chordal packet chart. -/
theorem exists_inward_heatTrace_chart_jet_bound (n : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ {J D B : ℝ}, 1 ≤ J → 1 ≤ D → 12 * D ≤ J → 0 ≤ B →
      ∀ (p : UnitSphere) {F U : Space → ℝ}, ContDiff ℝ ∞ F → ContDiff ℝ ∞ U →
      (∀ w : List (Fin 3 × Fin 3), w.length ≤ n → ∀ z : UnitSphere,
        |scaledSphereWord J w (fun v : UnitSphere =>
          F v - (J ^ 2)⁻¹ * sphereLaplacian (fun s : UnitSphere => U s) v) z| ≤ B) →
      ∀ y : UnitSphere, dist y p ≤ 3 * D / J →
        let x := frameProjection p (J • (y : Space))
        let u := fun z => U (J⁻¹ • frameChart p J z)
        let f := fun z => F (J⁻¹ • frameChart p J z)
        ‖iteratedFDeriv ℝ n (fun z => f z -
          inwardRoundLaplacian J 1 u z (1, 0) (0, 1) z) x‖ ≤ K * B := by
  obtain ⟨K, hK, hjet⟩ := exists_norm_iteratedFDeriv_sphere_frameChart_le n
  refine ⟨K, hK, ?_⟩
  intro J D B hJ hD hDJ hB p F U hF hU hword y hy x u f
  have hJ₀ := zero_lt_one.trans_le hJ
  have hchord : J * dist y p ≤ 3 * D := by
    rw [mul_comm]
    exact (le_div_iff₀ hJ₀).mp hy
  have hshort : J * dist y p < J := hchord.trans_lt (by linarith only [hD, hDJ])
  have hhem : J • (y : Space) ∈ frameChartHemisphere p J := by
    apply mem_frameChartHemisphere_of_dist_lt hJ₀ p (sphereDilation hJ₀ y)
    rwa [dist_sphereDilation hJ₀]
  have hlift : frameChart p J x = J • (y : Space) := frameChart_frameProjection hhem
  have hdist : dist (frameChart p J x) (J • (p : Space)) = J * dist y p := by
    rw [hlift]
    exact dist_sphereDilation hJ₀ y p
  have hplanar : frameChartPlanarNorm x ≤ J / 2 := by
    have hp := frameChart_planarNorm_le_chord p J x
    rw [← dist_eq_norm, hdist] at hp
    exact hp.trans (hchord.trans (by linarith only [hD, hDJ]))
  have hx : x ∈ frameChartDisk J := hplanar.trans_lt (half_lt_self hJ₀)
  let E := fun v : UnitSphere =>
    F v - (J ^ 2)⁻¹ * sphereLaplacian (fun s : UnitSphere => U s) v
  let G := fun z : Space => F z - (J ^ 2)⁻¹ * sphericalLaplaceAt U z
  have hG : ContDiff ℝ ∞ G := hF.sub (contDiff_const.mul (contDiff_sphericalLaplaceAt hU))
  have hGE (z : UnitSphere) : G z = E z := by
    dsimp only [G, E]
    rw [sphereLaplacian_restrict hU]
  have hc : ContinuousAt (frameChart p J) x :=
    (contDiffAt_frameChart (n := ∞) p hx).continuousAt
  have hh : ∀ᶠ z in 𝓝 x, dist (frameChart p J z) (J • (p : Space)) < J :=
    (hc.dist continuousAt_const).eventually_lt continuousAt_const (by rwa [hdist])
  have ho : ∀ᶠ z in 𝓝 x, z ∈ frameChartDisk J := by
    have heq : frameChartDisk J = {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < J ^ 2} := by
      ext z
      change frameChartPlanarNorm z < J ↔ z.1 ^ 2 + z.2 ^ 2 < J ^ 2
      rw [← sq_lt_sq₀ (norm_nonneg _) hJ₀.le, frameChart_pair_norm_sq]
    rw [heq] at hx ⊢
    exact (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2))
      continuous_const).mem_nhds hx
  have he : (fun z => f z - inwardRoundLaplacian J 1 u z (1, 0) (0, 1) z) =ᶠ[𝓝 x]
      fun z => E (sphereNormalize (frameChart p J z)) := by
    filter_upwards [hh, ho] with z hz hzDisk
    let v := sphereNormalize (frameChart p J z)
    have hv : (v : Space) = J⁻¹ • frameChart p J z :=
      coe_sphereNormalize_frameChart p hJ₀ hzDisk.le
    have hback : J • (v : Space) = frameChart p J z := by
      rw [hv, smul_smul, mul_inv_cancel₀ hJ₀.ne', one_smul]
    have hz' : J * dist v p < J := by
      rw [← dist_sphereDilation hJ₀ v p]
      change dist (J • (v : Space)) (J • (p : Space)) < J
      rwa [hback]
    have hproj : frameProjection p (J • (v : Space)) = z := by
      rw [hback, frameProjection_frameChart]
    have hround := inwardRoundLaplacian_eq_sphereLaplacian hU p v hJ₀ hz'
    dsimp only at hround
    rw [hproj] at hround
    change f z - inwardRoundLaplacian J 1 u z (1, 0) (0, 1) z = E v
    rw [hround]
    simp only [f, E, hv]
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
  simpa only [div_self hJ₀.ne', one_pow, mul_one] using
    hjet p hJ₀ hJ hG hGE x hplanar hB (fun w hw => hword w hw _)

/-- The divergence of the mean flux costs at most one quarter of
`aStar / (Λ² N)` on the entire packet chart when the first envelope jet
budget is fixed before the frequency threshold. -/
theorem InwardPacketData.leading_margin_of_envelope_jet
    {N Λ : ℕ} {aStar J D d B : ℝ} (P : InwardPacketData N Λ aStar J D d)
    (hN : 1 ≤ N) (hΛ : 4 ≤ Λ) (haStar : 0 < aStar)
    (hlarge : 40 * (245760 : ℝ) ^ 2 * B / aStar ≤ Λ)
    (henv : ∀ k x, ‖iteratedFDeriv ℝ 1 (P.envelope k) x‖ ≤ B)
    (k : Fin P.count) (y : UnitSphere) (hy : dist y (P.centers k) ≤ 3 * D / J) :
    let x := frameProjection (P.centers k) (J • (y : Space))
    let lam := P.envelope k
    2 * ((aStar / 16) / ((Λ : ℝ) ^ 2 * N)) +
      angularEnvelopeFunctional N Λ (lam x) + P.correction y / 2 -
      (fderiv ℝ (angularFluxX N Λ lam) x (1, 0) +
        fderiv ℝ (angularFluxY N Λ lam) x (0, 1)) / 4 ≤
      -(aStar / ((Λ : ℝ) ^ 2 * N)) / 2 := by
  intro x lam
  have hΛr : (4 : ℝ) ≤ Λ := by exact_mod_cast hΛ
  have hΛ₀ : 0 < (Λ : ℝ) := (by norm_num : (0 : ℝ) < 4).trans_le hΛr
  have hN₀ : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcoord (v : ℝ × ℝ) (hv : ‖v‖ = 1) : |fderiv ℝ lam x v| ≤ B := by
    rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ lam x).le_opNorm v).trans ?_
    rw [hv, mul_one, ← norm_iteratedFDeriv_one]
    exact henv k x
  have hflux := abs_angular_flux_divergence_le hN hΛr (P.envelope_smooth k)
    (by rw [abs_of_nonneg (P.envelope_range k x).1]; exact (P.envelope_range k x).2)
    (hcoord (1, 0) (by simp [Prod.norm_def])) (hcoord (0, 1) (by simp [Prod.norm_def]))
  have hbudget : 40 * (245760 : ℝ) ^ 2 * B / ((Λ : ℝ) ^ 3 * N) ≤
      aStar / ((Λ : ℝ) ^ 2 * N) := by
    calc
      _ ≤ (Λ : ℝ) * aStar / ((Λ : ℝ) ^ 3 * N) :=
        div_le_div_of_nonneg_right ((div_le_iff₀ haStar).mp hlarge) (by positivity)
      _ = _ := by field_simp [hΛ₀.ne', hN₀.ne']
  have hsign := P.envelope_sign k y hy
  rw [show -(3 * aStar / 4) / ((Λ : ℝ) ^ 2 * N) =
    -(3 / 4 : ℝ) * (aStar / ((Λ : ℝ) ^ 2 * N)) by ring] at hsign
  change 2 * ((aStar / 16) / ((Λ : ℝ) ^ 2 * N)) +
    angularEnvelopeFunctional N Λ (lam x) + P.correction y / 2 ≤ _ at hsign
  have hneg := (abs_le.mp (hflux.trans hbudget)).1
  linarith only [hsign, hneg]

/-- The balanced envelopes and rescaled corrections have jet budgets chosen
before either frequency. An angular frequency threshold independent of `N`
gives a strict leading margin for the same packets. -/
theorem exists_inward_packets_with_uniform_leading_margin :
    ∃ (aStar : ℝ) (B C : ℕ → ℝ) (Λ₀ : ℕ), 0 < aStar ∧ aStar ≤ 1 ∧
      4 ≤ Λ₀ ∧ (∀ m, 0 ≤ B m ∧ 0 ≤ C m) ∧
      ∀ {N Λ : ℕ}, 1 ≤ N → Λ₀ ≤ Λ →
        ∀ {J D d : ℝ}, 1 ≤ d → d ≤ D → 120 * D ≤ J →
          ∃ P : InwardPacketData N Λ aStar J D d,
            (∀ k m x, ‖iteratedFDeriv ℝ m (P.envelope k) x‖ ≤ C m) ∧
            (∀ m x, ‖iteratedFDeriv ℝ m (fun z : Space =>
              ((Λ : ℝ) ^ 2 * N) * P.correction z) x‖ ≤ B m * ((d / J)⁻¹) ^ m) ∧
            ∀ k (y : UnitSphere), dist y (P.centers k) ≤ 3 * D / J →
              let x := frameProjection (P.centers k) (J • (y : Space))
              let lam := P.envelope k
              2 * ((aStar / 16) / ((Λ : ℝ) ^ 2 * N)) +
                angularEnvelopeFunctional N Λ (lam x) + P.correction y / 2 -
                (fderiv ℝ (angularFluxX N Λ lam) x (1, 0) +
                  fderiv ℝ (angularFluxY N Λ lam) x (0, 1)) / 4 ≤
                -(aStar / ((Λ : ℝ) ^ 2 * N)) / 2 := by
  obtain ⟨aStar, B, C, haStar, haStar₁, hBC, hcell⟩ := exists_inward_envelopes
  obtain ⟨L, hL⟩ := exists_nat_ge (40 * (245760 : ℝ) ^ 2 * C 1 / aStar)
  let Λ₀ := max 4 L
  refine ⟨aStar, B, C, Λ₀, haStar, haStar₁, le_max_left _ _, hBC, ?_⟩
  intro N Λ hN hΛ₀ J D d hd hdD hDJ
  have hΛ : 4 ≤ Λ := (le_max_left _ _).trans hΛ₀
  have hΛr : (4 : ℝ) ≤ Λ := by exact_mod_cast hΛ
  have hlarge : 40 * (245760 : ℝ) ^ 2 * C 1 / aStar ≤ Λ :=
    hL.trans (Nat.cast_le.mpr ((le_max_right _ _).trans hΛ₀))
  obtain ⟨_, _, hJ, hr, hrR, hB, hBC', hCJ, hrB, k, hk, centers, packets,
    lam, correction, hgeom, hsep, hlam, hdisj, hsmooth, hmean, hcount, hmass,
    hcore, hneighborhood, hfar, hsign, hjet, hFjet⟩ := hcell hN hΛr hd hdD hDJ
  let P : InwardPacketData N Λ aStar J D d :=
    ⟨k, hk, centers, packets, lam, correction, hgeom, hJ, hr, hrR, hB, hBC', hCJ, hrB, hsep,
      fun i => (hlam i).1, fun i => (hlam i).2.1, fun i => (hlam i).2.2.1,
      fun i => (hlam i).2.2.2.1, fun i => (hlam i).2.2.2.2, hdisj, hsmooth, hmean,
      hcount, hmass, hcore, hneighborhood, hfar, hsign⟩
  have henv (i : Fin P.count) (m : ℕ) (x : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ m (P.envelope i) x‖ ≤ C m :=
    (hjet i m x).trans (mul_le_of_le_one_right (hBC m).2
      (pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans hd)) (inv_le_one_of_one_le₀ hd)))
  exact ⟨P, henv, hFjet, P.leading_margin_of_envelope_jet hN hΛ haStar hlarge (fun k x => henv k 1 x)⟩

/-- One choice of balanced packets at the rounded physical scales gives
actual adjusted histories whose retained zeroth coefficient satisfies the
spherical and chart trace estimates through every fixed spatial order.
The same packet envelopes give the leading sign on the entire closed chart. -/
theorem exists_inward_selected_histories_heatTrace : (by
  exact
    ∃ (aStar : ℝ) (B C : ℕ → ℝ) (Λ₀ : ℕ), 0 < aStar ∧ aStar ≤ 1 ∧
      4 ≤ Λ₀ ∧ (∀ m, 0 ≤ B m ∧ 0 ≤ C m) ∧
      ∀ {N Λ : ℕ} (hN : 56033280 ≤ N) (_ : Λ₀ ≤ Λ),
        ∃ (hΛ : 4 ≤ Λ), ∀ (M : ℕ) (d : ℝ), 1 ≤ d →
          let hN₀ : 0 < N := (by decide : 0 < (56033280 : ℕ)).trans_le hN
          let A := incidentLabels hN₀ hΛ
          let ℓ := (aStar / 16) / ((Λ : ℝ) ^ 2 * N)
          ∃ (c : ℕ → ℝ) (ε₀ : ℝ), 0 < ε₀ ∧ c 0 = 1 ∧ c 1 = 2 ∧
            (∀ j : ℕ, 0 < j →
              (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0)) ∧
            let I := Ioo (0 : ℝ) ε₀
            let ε : I → ℝ := Subtype.val
            let D := fun u => ε u ^ (-1 / 256 : ℝ)
            let D₁ := fun u => ε u ^ (-1 / 128 : ℝ)
            let a := fun u => 1 - ε u ^ (1 / 8 : ℝ)
            ∃ exponent : I → ℕ,
              let L := fun u => ε u ^ 2 * ℓ
              let α := fun u => 2 / ((exponent u : ℝ) - 1)
              let J := fun u => nullSphereRadius (α u * L u)
              (∀ u, Odd (exponent u) ∧ 5 < exponent u ∧
                |(exponent u : ℝ) - (1 + 2 * L u * Real.exp (1 / ε u))| ≤ 1 ∧
                0 < α u ∧ |1 / α u - L u * Real.exp (1 / ε u)| ≤ 1 / 2 ∧
                ε u ≤ 1 ∧ d ≤ D u ∧ 120 * D u ≤ D₁ u ∧ D₁ u ≤ J u) ∧
              ∃ (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) d)
                (p : ∀ u k, InitialProfile (a u) A ((P u).envelope k))
                (H₀ : ∀ u, InwardSmoothBackground (a u))
                (S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit => (P u).count))
                (hD : ∀ u, 1 ≤ D u),
                (∀ u k m x, ‖iteratedFDeriv ℝ m ((P u).envelope k) x‖ ≤ C m) ∧
                (∀ u m x, ‖iteratedFDeriv ℝ m (fun z : Space =>
                  ((Λ : ℝ) ^ 2 * N) * (P u).correction z) x‖ ≤ B m * ((d / J u)⁻¹) ^ m) ∧
                (∀ u, InwardSequenceStage.History (fun _ : Unit => P u) (fun _ => D₁ u)
                  hN₀ hΛ (fun _ => p u) c ℓ M (S u)) ∧
                (∀ u r, r ≤ M → (S u r).slow () 0 = H₀ u) ∧
                (∀ u,
                  let source := globalFirstHeatSource N Λ (P u).centers (P u).envelope
                    (P u).radius_ge_one (hD u)
                  inward_adjusted_heat_rule (J u) (D₁ u) (P u).correction 0 source (H₀ u) ∧
                    SolvesInwardSphericalHeat (J u) source (H₀ u)) ∧
                (∀ n, ∃ K ≥ (0 : ℝ), ∀ u r, r ≤ M →
                  ∀ (w : List (Fin 3 × Fin 3)), w.length ≤ n → ∀ y : UnitSphere,
                    |scaledSphereWord (J u) w (fun z : UnitSphere =>
                      (P u).correction z - (J u ^ 2)⁻¹ * sphereLaplacian (fun v : UnitSphere =>
                        ((S u r).slow () 0).value (1, v)) z) y| ≤ K * ε u ^ (1 / 256 : ℝ)) ∧
                (∀ n, ∃ K ≥ (0 : ℝ), ∀ u r, r ≤ M → ∀ k (y : UnitSphere),
                  dist y ((P u).centers k) ≤ 3 * D u / J u →
                    let pₖ := (P u).centers k
                    let x := frameProjection pₖ (J u • (y : Space))
                    let l := fun z => (J u)⁻¹ • frameChart pₖ (J u) z
                    let H := fun z => ((S u r).slow () 0).value (1, l z)
                    ‖iteratedFDeriv ℝ n (fun z => (P u).correction (l z) -
                      inwardRoundLaplacian (J u) 1 H z (1, 0) (0, 1) z) x‖ ≤
                        K * ε u ^ (1 / 256 : ℝ)) ∧
                (∀ u k (y : UnitSphere), dist y ((P u).centers k) ≤ 3 * D u / J u →
                  let x := frameProjection ((P u).centers k) (J u • (y : Space))
                  let lam := (P u).envelope k
                  2 * ℓ + angularEnvelopeFunctional N Λ (lam x) + (P u).correction y / 2 -
                    (fderiv ℝ (angularFluxX N Λ lam) x (1, 0) +
                      fderiv ℝ (angularFluxY N Λ lam) x (0, 1)) / 4 ≤
                      -(aStar / ((Λ : ℝ) ^ 2 * N)) / 2)) := by
  classical
  obtain ⟨aStar, B, C, Λ₀, haStar, haStar₁, hΛ₀, hBC, hpackets⟩ :=
    exists_inward_packets_with_uniform_leading_margin
  refine ⟨aStar, B, C, Λ₀, haStar, haStar₁, hΛ₀, hBC, ?_⟩
  intro N Λ hN hΛ
  have hΛ' := hΛ₀.trans hΛ
  have hN₁ : 1 ≤ N := (by decide : 1 ≤ 56033280).trans hN
  refine ⟨hΛ', ?_⟩
  intro M d hd hN₀ A ℓ
  have hℓ : 0 < ℓ := by
    have hΛpos : 0 < Λ := zero_lt_four.trans_le hΛ'
    dsimp only [ℓ]
    positivity
  obtain ⟨c, hc₀, hc₁, _, hrec⟩ := exists_common_radial_series_with_log_identity
  obtain ⟨δ, hδ, hscale⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (eventually_exists_odd_inward_envelope_scales hℓ hd)
  let I₁ := Ioo (0 : ℝ) δ
  have hs (u : I₁) := hscale u.property
  choose e heod hefive henear herest using fun u : I₁ => (hs u).2.2.2.2.2.2
  let D : I₁ → ℝ := fun u => u.val ^ (-1 / 256 : ℝ)
  let D₁ : I₁ → ℝ := fun u => u.val ^ (-1 / 128 : ℝ)
  let J : I₁ → ℝ := fun u => nullSphereRadius ((2 / ((e u : ℝ) - 1)) * (u.val ^ 2 * ℓ))
  have hdD (u : I₁) : d ≤ D u := (hs u).2.2.2.1
  have hDD₁ (u : I₁) : 120 * D u ≤ D₁ u := (hs u).2.2.2.2.2.1
  have hD₁J (u : I₁) : D₁ u ≤ J u := (herest u).2.2
  have hg (u : I₁) := inward_packet_history_scale_bounds hd (hdD u) (hDD₁ u) (hD₁J u)
  choose P henv hcorr hlead using fun u : I₁ =>
    hpackets hN₁ hΛ hd (hdD u) ((hDD₁ u).trans (hD₁J u))
  obtain ⟨a₀, ha₀, hhist⟩ := exists_weighted_inward_packet_history_adjusted
    hN hΛ' P B C (fun m => (hBC m).2) c M hd (fun u => (hg u).1)
    (fun u => (hg u).2.1) (fun u => (hg u).2.2) henv hcorr
  obtain ⟨δ', hδ', hstart⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (eventually_inward_physical_start_and_radial_scale ha₀.2)
  let ε₀ := min δ δ'
  refine ⟨c, ε₀, lt_min hδ hδ', hc₀, hc₁, hrec, ?_⟩
  intro I ε D' D₁' a
  let i (u : I) : I₁ := ⟨ε u, u.property.1, u.property.2.trans_le (min_le_left _ _)⟩
  have ha (u : I) : a u ∈ Icc a₀ 1 := by
    have h := (hstart (show ε u ∈ Ioo (0 : ℝ) δ' from
      ⟨u.property.1, u.property.2.trans_le (min_le_right _ _)⟩)).1
    exact ⟨h.1, h.2.le⟩
  choose p H T hist hzero hheat _ _ using fun u : I => hhist (a u) (ha u)
  refine ⟨fun u => e (i u), ?_⟩
  intro L α J'
  refine ⟨fun u => ⟨heod (i u), hefive (i u), henear (i u), (herest (i u)).1,
    (herest (i u)).2.1, (hs (i u)).2.1, hdD (i u), hDD₁ (i u), hD₁J (i u)⟩, ?_⟩
  let S (u : I) (r : ℕ) := (T u r).reindex (fun _ : Unit => i u)
  have hz (u : I) (r : ℕ) (hr : r ≤ M) : (S u r).slow () 0 = H u (i u) :=
    hzero u r hr (i u)
  obtain ⟨K, hK, hword⟩ := exists_inward_selected_heatTrace_word_bound hN₁ hΛ' B C (fun m => (hBC m).2)
  have hw (n : ℕ) (u : I) (w : List (Fin 3 × Fin 3)) (hw : w.length ≤ n) (y : UnitSphere) :=
    hword (ε := ε u) u.property.1 (hs (i u)).2.1 hd (hDD₁ (i u)) (hD₁J (i u))
      (P (i u)) (hg (i u)).1 (henv (i u)) (hcorr (i u)) (H u (i u)) (hheat u (i u)).1 n w hw y
  refine ⟨fun u => P (i u), fun u => p u (i u), fun u => H u (i u), S, fun u => (hg (i u)).1,
    fun u => henv (i u), fun u => hcorr (i u), fun u => (hist u).reindex (fun _ : Unit => i u),
    hz, fun u => hheat u (i u), ?_, ?_, fun u => hlead (i u)⟩
  · exact fun n => ⟨K n, hK n, fun u r hr w hw' y => by rw [hz u r hr]; exact hw n u w hw' y⟩
  · intro n
    obtain ⟨G, hG, hchart⟩ := exists_inward_heatTrace_chart_jet_bound n
    refine ⟨G * K n, mul_nonneg hG (hK n), fun u r hr k y hy => ?_⟩
    have hU : ContDiff ℝ ∞ (fun x : Space => (H u (i u)).value (1, x)) :=
      (H u (i u)).smooth.comp_contDiff (contDiff_const.prodMk contDiff_id)
        (fun x => ⟨(ha u).2, mem_univ x⟩)
    have hbound : 0 ≤ K n * ε u ^ (1 / 256 : ℝ) :=
      mul_nonneg (hK n) (Real.rpow_nonneg u.property.1.le _)
    dsimp only
    rw [hz u r hr, mul_assoc G]
    exact hchart (P (i u)).radius_ge_one (hg (i u)).1 (hg (i u)).2.1 hbound
      ((P (i u)).centers k) (P (i u)).correction_smooth hU (hw n u) y hy

end NLW
