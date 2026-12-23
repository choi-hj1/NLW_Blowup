module

public import NLW.Acoustic.SeedTrialOpBaseInward
public import NLW.Acoustic.SeedTrialOpBaseShift
public import NLW.Acoustic.SeedTrialOpWaveActual
import NLW.Acoustic.SeedTrialOpSphereExt
import NLW.Radial.JoinedHighOrderActualFinal
import NLW.Radial.JoinedLinearOrderDirections
import NLW.Radial.WaveActualCoefficientWave
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The base correction of the outer prescription for the actual inward histories

Sections 3.4 and 3.5, (3.30) and the proof of Lemma 6.2. For a stage of an inward history with the
bounds `WaveActualBudget` and a layer potential with the bounds `WaveActualLayer` there is, for all
small `ε`, a smooth function `A` of the outer variables which represents the correction `χ_K (U +
Q)` of the radial background at the angles of the outer representation, and which satisfies the
conditions of the outer prescription of the trial operators.
-/

public section

open Filter Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Cover" => (ℝ × ℝ) × ℝ × Space
local notation "Outer" => ℝ × (ℝ × ℝ) × Space
local notation "Smooth" => joinedSmoothAlgebra Outer

/-- The inward correction has the period `2 π` in the angles on the sphere. -/
private theorem inward_periodic {a aStar J D d : ℝ} {N Λ : ℕ}
    (P : InwardPacketData N Λ aStar J D d) (S : InwardSequenceStage a (fun _ : Unit ↦ P.count))
    (A : IncidentLabels N Λ) (r : ℕ) (ε : ℝ) (θ : ℝ × ℝ) (κ : ℝ) (y : UnitSphere) :
    seedInwardCorrection P S A r ε (θ + (2 * Real.pi, 0), κ, y) = seedInwardCorrection P S A r ε (θ, κ, y) ∧
      seedInwardCorrection P S A r ε (θ + (0, 2 * Real.pi), κ, y) = seedInwardCorrection P S A r ε (θ, κ, y) := by
  have h (θ : ℝ × ℝ) : seedInwardCorrection P S A r ε (θ, κ, (y : Space)) =
      S.sphereCorrection P A r ε (κ, (y : Space), θ) := S.physicalCorrection_smul P A r ε κ y θ
  rw [h, h, h]
  constructor
  · rw [show θ + (2 * Real.pi, 0) = (θ.1 + 2 * Real.pi, θ.2) from Prod.ext rfl (add_zero _)]
    exact S.sphereCorrection_periodic_fst P A r ε κ y θ.2 θ.1
  · rw [show θ + (0, 2 * Real.pi) = (θ.1, θ.2 + 2 * Real.pi) from Prod.ext (add_zero _) rfl]
    exact S.sphereCorrection_periodic_snd P A r ε κ y θ.1 θ.2

/-- (3.30) and the proof of Lemma 6.2: the correction of the radial background for the actual inward
histories, in the outer variables. The exponent `e` depends only on the order `m`. Let `B` bound the
coefficients of the stage and the layer. For all small `ε`, every stage `r ≤ M` with the bounds
`WaveActualBudget` and every layer with the bounds `WaveActualLayer` there is a function `A` with
the conditions `SeedTrialOpCorrection` of order `m + 1` which represents `U + Q` in the sense of
`SeedTrialOpRepresents`. -/
theorem exists_seedTrialOpBase_of_budget (m : ℕ) : ∃ e ≥ 2, ∀ {N Λ : ℕ} (labels : IncidentLabels N Λ) (M : ℕ)
    {B : ℝ}, 0 ≤ B → ∀ ℓ Ω₀ : ℝ, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → ‖q.Ω‖ ≤ Ω₀ →
        ∀ {a aStar J D d : ℝ}, a = 1 - ε ^ (1 / 8 : ℝ) → J = nullSphereRadius (q.α * (ε ^ 2 * ℓ)) →
          D = ε ^ (-1 / 256 : ℝ) → ∀ (P : InwardPacketData N Λ aStar J D d)
          (S : InwardSequenceStage a (fun _ : Unit ↦ P.count)) {r : ℕ}, r ≤ M →
          WaveActualBudget (m + 2) r B ε P S → ∀ Q : Cover → ℝ, WaveActualLayer (m + 1) B ε q.S q.K Q →
            ∃ A : Smooth, SeedTrialOpCorrection (m + 1) e q A ∧
              SeedTrialOpRepresents q (seedInwardCorrection P S labels r ε + Q) A := by
  obtain ⟨e, he, hbase⟩ := exists_eventually_seedTrialOpCorrection m
  obtain ⟨C₁, hC₁, hord⟩ := exists_orderJet_le_ordered (m + 1)
  obtain ⟨C₂, hC₂, hword⟩ := exists_abs_word_le_of_waveActualJet (m + 1)
  refine ⟨e, he, fun {N Λ} labels M {B} hB ℓ Ω₀ hℓ => ?_⟩
  obtain ⟨C₃, hC₃, hjet⟩ := exists_seedTrialOpInward_jet labels m M hB
  have hedge : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ^ (1 / 8 : ℝ) < 3 / 20 := by
    have h : Tendsto (fun ε : ℝ => ε ^ (1 / 8 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have h₁ := (Real.continuousAt_rpow_const 0 (1 / 8 : ℝ) (.inr (by norm_num))).tendsto
      rw [Real.zero_rpow (by norm_num)] at h₁
      exact h₁.mono_left nhdsWithin_le_nhds
    exact h.eventually_lt_const (by norm_num)
  filter_upwards [hbase ℓ Ω₀ (C₁ * (C₂ * C₃)) hℓ, hedge] with ε hbase hed p hp hpε q hε hq hα hΩ a aStar J D d ha hJ hD P
    S r hr hbud Q hlay
  have hb := hbase p hp hpε q hε hq hα hΩ
  subst hε
  subst hq
  have hε := q.eps_pos
  have hε₁ := q.eps_lt_one.le
  have hD₁ : 1 ≤ D := hD ▸ Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε₁ (by norm_num)
  have hRJ : q.S * q.ε = J := (waveActual_radius_mul q).trans hJ.symm
  have hS : 1 ≤ q.S := by
    have h₁ : q.S * q.ε ≤ q.S * 1 := mul_le_mul_of_nonneg_left hε₁ q.S_pos.le
    linarith only [h₁, hRJ, P.radius_ge_one]
  have hsmall : q.ε * (q.ε ^ (-1 / 128 : ℝ)) ^ 8 ≤ 1 := by
    have h₁ : q.ε * (q.ε ^ (-1 / 128 : ℝ)) ^ 8 = q.ε ^ (15 / 16 : ℝ) := by
      rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul hε.le]
      nth_rewrite 1 [← Real.rpow_one q.ε]
      rw [← Real.rpow_add hε]
      norm_num
    rw [h₁]
    exact Real.rpow_le_one hε.le hε₁ (by norm_num)
  let U : Cover → ℝ := seedInwardCorrection P S labels r q.ε + Q
  have hg {w : InwardSpherePoint} (hw : ‖w.2.1‖ = q.S) : WaveActualJet (m + 1) (seedTrialOpInward q.ε q.S q.K U) w
      (C₃ * q.ε ^ (3 / 2 : ℝ)) := hjet P S hr hε hε₁ hD₁ q.one_le_K hRJ ha hsmall hbud hlay hw
  have hper := seedTrialOpInward_periodic (ε := q.ε) (K := q.K) (U := U) q.S_pos
    (fun θ κ y => congrArg₂ (· + ·) (inward_periodic P S labels r q.ε θ κ y).1 (hlay.periodic₁ θ κ y))
    (fun θ κ y => congrArg₂ (· + ·) (inward_periodic P S labels r q.ε θ κ y).2 (hlay.periodic₂ θ κ y))
  obtain ⟨A₀, hA₀, hval⟩ := exists_seedTrialOp_sphere_extension q.S_pos (fun w hw => (hg hw).contDiffAt)
    (fun x Y θ hY => (hper x Y θ hY).1) fun x Y θ hY => (hper x Y θ hY).2
  have h32 : 0 ≤ q.ε ^ (3 / 2 : ℝ) := Real.rpow_nonneg hε.le _
  have hscale {z : Outer} (hz : ‖z.2.2‖ = 1) : ‖(waveActualScale q.S z).2.1‖ = q.S := by
    change ‖q.S • z.2.2‖ = q.S
    rw [norm_smul, hz, mul_one, Real.norm_of_nonneg q.S_pos.le]
  obtain ⟨A, hA, hAval⟩ := hb A₀ hA₀ fun w hw => by
    refine (hord q.S _ A₀ (R := C₂ * (C₃ * q.ε ^ (3 / 2 : ℝ))) (by positivity) fun k b hk => ?_).trans_eq (by ring)
    exact hword hS b k (by omega) A₀ hw (hg (hscale hw)) (Eventually.of_forall fun u hu => hval u hu)
  refine ⟨A, hA, fun w hw h₁ h₂ => ?_⟩
  rw [hAval w (by linarith only [h₁, hed]) h₂.le,
    hval (w.1, w.2.1 + q.phaseAt (radialXi q.α q.L (1 + q.ε * w.1)) • q.Ω, w.2.2) hw]
  have hcover : waveActualCover q.ε q.S (waveActualScale q.S (w.1, w.2.1 +
      q.phaseAt (radialXi q.α q.L (1 + q.ε * w.1)) • q.Ω, w.2.2)) = ((2 * Real.pi) •
        (w.2.1 + q.phaseAt (radialXi q.α q.L (1 + q.ε * w.1)) • q.Ω), 1 + q.ε * w.1, w.2.2) := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    exact inv_smul_smul₀ q.S_pos.ne' _
  change seedTrialOpInwardCut q.ε w.1 * (inwardRadialCutoff ((1 + q.ε * w.1) / q.K) * U _) = _
  rw [seedTrialOpInwardCut_eq_one hε h₁.le, one_mul, hcover]

end NLW
