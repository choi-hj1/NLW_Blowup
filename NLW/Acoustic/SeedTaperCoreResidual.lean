module

public import NLW.Acoustic.SeedTaperInward
public import NLW.Angular.InwardScaledCoreResidual
public import NLW.Angular.InwardScaledTransfer
public import NLW.Angular.InwardGraphJetBudget
import NLW.Angular.InwardHistoryStart
import all NLW.Angular.FrameBounds
import all NLW.Angular.ChartDilation
import all NLW.Acoustic.OddExponentParameter
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The scaled residual of the inward potential on the packet cores

Proposition 3.9. The residual of the exact scaled equation for the inward potential with its radial
taper is at most a constant times a prescribed power of `ε` at distance less than `3 d₁` from the
packet centers, uniformly in all odd exponents of the rounding window. This holds for `L₀ > 0`,
small `ε`, a large enough stage of the history, and `κ` from the start of the slab to twice the
radial cut.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff Topology

namespace NLW

open InwardSequenceStage

local notation "Angles" => ℝ × ℝ
local notation "Cover" => Angles × ℝ × Space

/-- The angular rates of the clock, for the time scale one. -/
@[expose] def seedTaperRates (N : ℕ) : Angles :=
  (1 / ((10 * N : ℕ) : ℝ), Real.sqrt 2 / ((10 * N : ℕ) : ℝ))

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- The inward potential with its radial taper on the cover of the outer chart. -/
@[expose] def tapered (u : H.Index) (q : Cover) : ℝ :=
  (H.stage u r).physicalPotential (H.packet u) (incidentLabels hN hΛ) r u.eps (radialCut u.eps)
    (H.radialPotential u) (q.2.1, u.radius • q.2.2, q.1)

theorem weighted_fast : ∀ n j b s : ℕ, ∃ C ≥ (0 : ℝ), ∀ (u : H.Index) k m, m ≤ 2 →
    ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain u.start,
      profileSlowWeight (tsupport ((H.packet u).envelope k)) b s z *
        ((H.stage u 0).fast () k m).jetSeminorm l w z ≤ C * u.lossScale ^ (8 * m) := by
  intro n j b s
  obtain ⟨C, hC, h, -⟩ := H.weighted n j b s
  exact ⟨C, hC, fun u k m hm l hl w hw z ↦ h 0 (Nat.zero_le r) u k m (by omega) l hl w hw z⟩

theorem weighted_slow : ∀ n b : ℕ, ∃ C ≥ (0 : ℝ), ∀ (u : H.Index) l (w : List (Fin 3 × Fin 3)),
    l + w.length ≤ n → ∀ t ≥ u.start, ∀ y : UnitSphere,
      |scaledSphereWord u.radius w (fun x ↦ iteratedDerivWithin l
        (fun s ↦ ((H.stage u 0).slow () 0).value (s, x)) (Ici u.start) t) y| ≤
          C * u.lossScale ^ 2 / (1 + t / u.lossScale ^ 2) ^ b := by
  intro n b
  obtain ⟨C, hC, -, h⟩ := H.weighted n 0 b 0
  exact ⟨C, hC, fun u l w hw t ht y ↦ h 0 (Nat.zero_le r) u 0 le_rfl l w hw t ht y⟩

/-- The scaled residual on the packet cores at order zero. The function `V` is any
smooth function which agrees with the tapered potential for `κ ≥ 1 - ε^(1/8)`. -/
theorem exists_core_residual_le (hℓ : 0 < seedTaperEll N Λ aStar) (accuracy : ℝ)
    (hr : inwardCoreResidualStage 0 accuracy ≤ r) :
    ∃ C ≥ (0 : ℝ), ∃ η > (0 : ℝ), ∀ u : H.Index, u.eps < η →
      ∀ (k : Fin (H.packet u).count) (V : Cover → ℝ), ContDiff ℝ ∞ V →
      EqOn V (H.tapered u) (univ ×ˢ (Ici u.start ×ˢ univ)) →
      ∀ (t : ℝ), ∀ κ ∈ Icc u.start (2 * radialCut u.eps), ∀ y : UnitSphere,
        dist (u.radius • (y : Space)) (u.radius • ((H.packet u).centers k : Space)) <
          3 * u.packetScale →
        |scaledAcousticGraphRhs u.alpha (u.eps ^ 2 * seedTaperEll N Λ aStar) 0
          (inwardPhaseGraph (seedTaperRates N) u.eps V) t κ y| ≤ C * u.eps ^ accuracy := by
  obtain ⟨Be, hBe, henv⟩ := H.envelope_bound
  have hgb (u : H.Index) := inward_packet_history_scale_bounds (by norm_num : (1 : ℝ) ≤ 20)
    (H.scales u).twenty_le (H.scales u).packet_le (H.scales u).loss_le
  obtain ⟨C, hC, η, hη, h⟩ := History.exists_norm_iteratedFDerivWithin_inward_scaled_core_residual_le
    (fun u : H.Index ↦ H.packet u) H.history (fun u ↦ ⟨(H.start_mem u).1, (H.start_mem u).2.le⟩)
    H.coeff_zero H.coeff_rec H.forcing H.quarter (fun u ↦ (hgb u).1) (fun u ↦ (hgb u).2.1)
    (fun u ↦ (hgb u).2.2) H.heat H.initial_stage (fun u ↦ H.first_heat u (hgb u).1) H.diag Be henv
    H.weighted_fast H.weighted_slow hℓ (ε := SeedTaperIndex.eps) (α := SeedTaperIndex.alpha)
    (fun u ↦ congrArg (u.eps ^ ·) (by norm_num : (-1 / 256 : ℝ) = -(1 / 256)))
    (fun u ↦ congrArg (u.eps ^ ·) (by norm_num : (-1 / 128 : ℝ) = -(1 / 128)))
    (fun u ↦ rfl) (fun u ↦ u.eps_pos) (fun u ↦ (H.scales u).eps_le_one)
    (fun u ↦ (H.scales u).alpha_pos) (fun u ↦ (H.scales u).alpha_lt) (fun u ↦ (H.scales u).round)
    H.slope (fun u ↦ (H.slope_smooth u).1) H.slope_ode H.slope_compare 0 accuracy r hr le_rfl
  refine ⟨C, hC, η, hη, fun u hu k V hV hEq t κ hκ y hy ↦ ?_⟩
  have hJ : 0 < u.radius := (H.scales u).radius_pos
  have hK : (1 : ℝ) ≤ radialCut u.eps :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos u.eps_pos (H.scales u).eps_le_one (by norm_num)
  let p := (H.packet u).centers k
  let W := frameChartDisk u.radius ∩ {z | dist (frameChart p u.radius z)
    (u.radius • (p : Space)) < 3 * u.packetScale}
  have hW : IsOpen W := (isOpen_frameChartDisk hJ.le).inter
    (isOpen_lt ((continuous_frameChart p u.radius).dist continuous_const) continuous_const)
  let w : Set InwardPlanarPoint := univ ×ˢ (Icc u.start (2 * radialCut u.eps) ×ˢ W)
  have hw : UniqueDiffOn ℝ w := uniqueDiffOn_univ.prod ((uniqueDiffOn_Icc
    (by linarith only [(H.start_mem u).2, hK])).prod hW.uniqueDiffOn)
  have hhemi : u.radius • (y : Space) ∈ frameChartHemisphere p u.radius := by
    rw [mem_frameChartHemisphere_iff, norm_smul, Real.norm_of_nonneg hJ.le,
      mem_sphere_zero_iff_norm.mp y.property, mul_one, inner_smul_left]
    refine ⟨rfl, mul_pos hJ ?_⟩
    have h1 : dist (y : Space) p < 1 := by
      rw [dist_smul₀, Real.norm_of_nonneg hJ.le] at hy
      have h2 : u.radius * dist (y : Space) p < u.radius * 1 := by
        linarith only [hy, (hgb u).2.1, (hgb u).1]
      exact lt_of_mul_lt_mul_left h2 hJ.le
    have h2 : dist (y : Space) p ^ 2 < 1 := pow_lt_one₀ dist_nonneg h1 two_ne_zero
    rw [dist_eq_norm, norm_sub_sq_real, mem_sphere_zero_iff_norm.mp y.property,
      mem_sphere_zero_iff_norm.mp p.property] at h2
    linarith only [h2]
  let z₀ := frameProjection p (u.radius • (y : Space))
  have hchart : frameChart p u.radius z₀ = u.radius • (y : Space) := frameChart_frameProjection hhemi
  have hz₀ : z₀ ∈ frameChartDisk u.radius := frameProjection_mem_disk hhemi
  have hdir : frameChartDirection p u.radius z₀ = y := by
    refine Subtype.ext (smul_right_injective Space hJ.ne' ?_)
    exact (smul_frameChartDirection hJ p hz₀).trans hchart
  let F : ℝ × ℝ × Space → ℝ := fun q ↦
    V ((q.1 / u.eps) • seedTaperRates N, q.2.1, u.radius⁻¹ • q.2.2)
  have hF : ContDiff ℝ ∞ F := hV.comp (((contDiff_fst.div_const _).smul contDiff_const).prodMk
    (contDiff_snd.fst.prodMk (contDiff_snd.snd.const_smul _)))
  have hG : F ∘ inwardAngularDirection u.radius⁻¹ =
      inwardPhaseGraph (seedTaperRates N) u.eps V := by
    funext q
    change V ((q.1 / u.eps) • seedTaperRates N, q.2.1, u.radius⁻¹ • (u.radius⁻¹⁻¹ • q.2.2)) = _
    rw [inv_inv, inv_smul_smul₀ hJ.ne']
    rfl
  have hFe : EqOn F (((H.stage u r).physicalPotential (H.packet u) (incidentLabels hN hΛ) r u.eps
      (radialCut u.eps) (H.radialPotential u)) ∘ inwardPhysicalPhaseMap (seedTaperRates N) u.eps)
        (univ ×ˢ (Icc u.start (2 * radialCut u.eps) ×ˢ univ)) := by
    intro q hq
    refine (hEq (x := ((q.1 / u.eps) • seedTaperRates N, q.2.1, u.radius⁻¹ • q.2.2))
      ⟨mem_univ _, hq.2.1.1, mem_univ _⟩).trans ?_
    rw [Function.comp_apply, inwardPhysicalPhaseMap_apply]
    unfold tapered
    rw [smul_inv_smul₀ hJ.ne']
  have h1 := h u hu k w (t, κ, z₀) F hw ⟨mem_univ _, hκ, hz₀, by
    change dist (frameChart p u.radius z₀) _ < _
    rw [hchart]
    exact hy⟩ (fun z hz ↦ ⟨hz.2.1, hz.2.2.1, hz.2.2.2.le⟩) hF hFe 0 le_rfl
  rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] at h1
  dsimp only at h1
  rw [hG] at h1
  have h2 : frameChartDirection ((H.packet u).centers k) u.radius z₀ = y := hdir
  rw [h2] at h1
  exact h1

end SeedTaperHistory

end NLW
