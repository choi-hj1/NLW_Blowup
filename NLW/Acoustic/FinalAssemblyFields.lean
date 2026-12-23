module

public import NLW.Acoustic.FinalAssemblyCore
public import NLW.Acoustic.SeedResidualFinalMain
import NLW.Acoustic.SeedFixedPointReadout
import NLW.Acoustic.SeedResidualFinalExists
import NLW.Acoustic.SeedResidualFinalReadout
import NLW.Acoustic.SeedResidualFinalSmall
import all NLW.Acoustic.SeedSourceActualFinal
import NLW.Radial.WaveActualCoefficientShell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The residual slots and the linearizations for the actual histories

Section 6.1 and Section 6.5. For the data `FinalAssemblyCore` of an actual history, the solver of
the seed and a readout of its intermediate slots, this file gives the residual slots of Section 6.1,
the shifted linearizations at the trial fields, and the data of the directional joined problem at
the undamped fixed point.
-/

public section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Cover" => Angles × ℝ × Space
local notation "ST" => ℝ × Space
local notation "Outer" => ℝ × Slow
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Slow
local notation "Torus" => (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))
local notation "stdBasis" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "Order" => {n : ℕ // 3 ≤ n ∧ n ≤ 200}

section Base

variable {o : FinalAssemblyOrders} {N : ℕ} {w : JoinedWaveClass N} {a Br A : ℕ} {g : ℝ → ℝ}
  {q : JoinedParams} {U : Cover → ℝ} {low : ℝ} {y₀ : UnitSphere}

/-- The outer representation of the correction is the approximation `seedSourceCover U` above the
height `low`. -/
theorem FinalAssemblyCore.residualBase (K : FinalAssemblyCore o w a Br A g q U low y₀)
    (h₁ : 9 / 10 ≤ low) (h₂ : 1 - q.ε ^ (1 / 8 : ℝ) / 2 ≤ low) (h₃ : low < q.K) :
    SeedResidualFinalBase q (seedSourceCover U) K.outer low := by
  have hε : 0 < q.ε ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos q.eps_pos _
  refine ⟨by linarith only [h₁], h₃, fun z hz hz' hy ↦ ?_, fun θ κ hκ y ↦ ?_⟩
  · rw [K.represents z hy (by linarith only [h₂, hz, hε]) hz', waveActual_one_sub_acousticRamp q.K_pos,
      seedSourceCover, coe_sphereNormalize_of_ne_zero (norm_ne_zero_iff.1 (hy.trans_ne one_ne_zero)), hy,
      inv_one, one_smul]
  · have hy : (y : Space) ≠ 0 :=
      norm_ne_zero_iff.1 ((mem_sphere_zero_iff_norm.1 y.property).trans_ne one_ne_zero)
    have hk : 2 ≤ o.k := le_trans (by omega) o.seed_le
    exact (K.approx_smooth (θ, κ, (y : Space)) hκ hy).of_le (by exact_mod_cast hk)

/-- The large coefficient vanishes above the height `K / 2`. -/
theorem FinalAssemblyCore.support (K : FinalAssemblyCore o w a Br A g q U low y₀) (z : Outer)
    (hz : 1 / 2 * q.K < 1 + q.ε * z.1) : (K.P₁ : Outer → ℝ) z = 0 := by
  refine K.wave.large.support z fun h₁ ↦ ?_
  have h₂ := (le_div_iff₀ q.eps_pos).1 h₁.2
  rw [show radialCut q.ε = q.K from rfl] at h₂
  linarith only [h₂, hz]

end Base

/-- The contraction in the proof of Proposition 6.1, and Section 6.5, (2.12) and Theorem 3(ii): for
the data `FinalAssemblyCore` of an actual history, for the solver of the seed and every bounded
readout of its intermediate slots with the values of the smooth fields above `low`, there are the
residual slots, the shifted linearizations at all trial fields for all small damping, and the data
of the directional joined problem at the fields of the undamped fixed points, above every height
where their seed solves the undamped equation. The number `c` depends only on the orders `m`, `M`
and on `a`, and it is assumed that `c ≤ o.loss`. -/
theorem exists_eventually_finalAssembly_fields {m M a : ℕ} (hm : 57 ≤ m) (hM : 10 ≤ M) (ha : 2 ≤ a) :
    ∃ c : ℕ, ∀ o : FinalAssemblyOrders, o.m = m → o.M = M → c ≤ o.loss → ∀ Bs Bl Br A : ℕ, o.loss + Bs + (Bl + o.extra) + 1 ≤ Br → ∀ {N : ℕ}, 0 < N →
    ∀ (w : JoinedWaveClass N) (ℓ : ℝ), 0 < ℓ → ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p →
      |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 → ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ →
      q.α = 2 / ((p : ℝ) - 1) → q.Ω = (2 * Real.pi)⁻¹ • angularTime N →
      ∀ g : ℝ → ℝ, SeedTrialOpProfile q g → ∀ {U : Cover → ℝ} {low : ℝ} {y₀ : UnitSphere}
        (K : FinalAssemblyCore o w a Br A g q U low y₀),
        9 / 10 ≤ low → 1 - ε ^ (1 / 8 : ℝ) / 2 ≤ low → low < q.K → ∀ {c'' : ℕ} {cap t t' : ℝ}
        (h : JoinedParams.SeedTheory q K.P₁ o.m o.mid c'' y₀ K.trialOp K.dampingOp
          (q.seedSourceOf o.m y₀ K.source) (q.seedSourceOf o.m y₀ K.chirp) (q.ε ^ Br) cap t t' K.lip K.bound)
        (rd : q.FieldSlots o.mid (some y₀) →ₗ[ℝ] (Torus × Space → ℝ)),
        (∀ v : q.fieldSpace, ∀ z : Slow, ‖z.2‖ ≤ Real.sinh (radialXi q.α q.L low) →
          graphTrialSeedLift (rd (h.solver.mid (q.fieldJet o.m (some y₀) v))) z =
            (q.readBall v.1 : Slow → ℝ) z) →
        (∀ u, ContDiff ℝ o.k (graphTrialSeedLift (rd u))) →
        (∃ C : ℝ, ∀ u, ∀ i ≤ 2, ∀ z : Slow, ‖iteratedFDeriv ℝ i (graphTrialSeedLift (rd u)) z‖ ≤ C * ‖u‖) →
        Nonempty (SeedCoreResidualSlots h.solver (q.fieldJet o.m (some y₀)) rd q.α q.L q.K q.ε low q.Ω g
          (seedSourceCover U) (fun θ : Angles ↦ seedResidualBox θ (Real.sinh (radialXi q.α q.L low)))
            (fun θ ↦ seedResidualMeasure θ (Real.sinh (radialXi q.α q.L low)))) ∧
        (∃ cap' > (0 : ℝ), ∀ δ ∈ Ioc 0 cap', ∀ f ∈ dampingTrialFields h.solver rd, ∀ (n : Order) (r : ℕ),
          q.ShiftedOperatorIdentity K.P₁ o.M r (q.ε ^ Bs) (hyperboloidRadiusOf (levelRadius (q.α * q.L) low))
            q.α δ (((n.val - 1 : ℕ) : ℝ) * δ) stdBasis
              (hyperboloidBaseGraph (seedTrialBase q.α q.L q.K q.ε g (seedSourceCover U) f))) ∧
        (∀ (e : ℝ × ℝ), ∀ f ∈ finalAssemblyFixedFields h.solver rd, ∀ k', low ≤ k' → k' < q.K →
          SeedLinearizedSolution q k' g (seedSourceCover U) f → ∀ S, 0 < S → S < levelRadius (q.α * q.L) k' →
          LineExtensionData q K.P₁ e q.α S (conditionalBlowupRadius (fullConeSimilarityRadius q.α q.L))
            (fun s : ST ↦ seedTrialBase q.α q.L q.K q.ε g (seedSourceCover U) f (s.1 • q.ε⁻¹ • q.Ω, s.2))
              (q.ε ^ Bl / 2)) ∧
        ∃ e : ℝ × ℝ, planarDet q.lineDirection e ≠ 0 := by
  obtain ⟨c₁, h₁⟩ := exists_seedFixedPoint_identity_line M a hM ha
  obtain ⟨c₂, h₂⟩ := exists_eventually_seedResidual_data (m := m) (a := a) (by omega) ha
  obtain ⟨c₃, h₃⟩ := exists_eventually_seedResidual_segments
  refine ⟨c₁ + c₂ + c₃, fun o hom hoM hc Bs Bl Br A hBr {N} hN w ℓ hℓ ↦ ?_⟩
  subst hom hoM
  have hk₂ : 2 ≤ o.k := le_trans (by omega) o.seed_le
  have hkcore : dampingCoreOrder ≤ o.k := o.core_le.trans (by have h := o.seed_le; omega)
  filter_upwards [h₁ Bs Bl Br (by omega) (by omega) hN joinedConePrincipalConstant w ℓ hℓ, h₂ ℓ 1 hℓ,
    h₃ hkcore 0 (c₃ := 1 / 2) (T := 517) (by norm_num) (by norm_num) hℓ,
    tendsto_radialCut_atTop.eventually_ge_atTop 2,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)]
    with ε h₁ h₂ h₃ hK₂ hε₂ p hp hpε q hqε hqℓ hα hΩ g hg U low y₀ K hlow hcut hlowK c'' cap t t' h rd hval hsm hb
  have hε : 0 < ε := hε₂.1
  have hΩ₁ : ‖q.Ω‖ ≤ 1 := by
    rw [hΩ]
    exact norm_rates_le hN
  have hsm₂ (u) : ContDiff ℝ 2 (graphTrialSeedLift (rd u)) := (hsm u).of_le (by exact_mod_cast hk₂)
  have hrd : SeedResidualFinalReadout h low rd := ⟨hval, hsm₂, hb⟩
  have hbase := K.residualBase hlow (by rw [hqε]; exact hcut) hlowK
  have hr₀ : 0 ≤ 2 * q.ε ^ Br := mul_nonneg two_pos.le (pow_nonneg q.eps_pos.le _)
  have hr : 2 * q.ε ^ Br ≤ ε ^ c₂ := by
    rw [hqε]
    have h₄ : ε ^ Br ≤ ε ^ (c₂ + 1) := pow_le_pow_of_le_one hε.le (hε₂.2.le.trans (by norm_num)) (by omega)
    have h₅ : ε ^ c₂ * ε ≤ ε ^ c₂ * (1 / 2) := mul_le_mul_of_nonneg_left hε₂.2.le (pow_nonneg hε.le _)
    rw [pow_succ] at h₄
    linarith only [h₄, h₅]
  have hsupp := K.represents.seedResidual_support (by rw [JoinedParams.K, hqε]; exact hK₂)
  have hseg := h₃ p hp hpε q hqε hqℓ hα hΩ₁ g hg (Br := Br) (by omega) (by omega) o.readout_le h hlow hlowK
    K.approx_smooth K.approx_periodic
    (fun θ κ hκ y e he ↦ by
      have h₄ := K.approx_jet θ κ hκ y e he
      simpa only [pow_zero, div_one] using h₄) rd hrd
  obtain ⟨hid, hline, he⟩ := h₁ p hp hpε q hqε hqℓ hα hΩ g hg o.M_add_le hm U (seedSourceCover U) K.outer
    K.P₁ K.correction K.represents K.wave K.value (seedFixedPoint_sourceCover_apply U) low hcut hlowK h rd
      hval hsm₂ hb
  refine ⟨⟨seedResidualSlots h hrd K.trial_limit K.damping_limit
    (fun z hz ↦ h₂ p hp hpε q hqε hqℓ hα hΩ₁ g hg K.outer K.P₁ K.correction K.wave_base hsupp
      (seedSourceCover U) low hbase (by rw [hqε]; exact hcut) y₀ hr₀ hr z hz)
    K.wave_base.periodic K.support hseg rfl rfl K.source_value K.chirp_value⟩, hid, hline, he⟩

end NLW
