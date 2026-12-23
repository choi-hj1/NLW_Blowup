module

public import NLW.Radial.WaveActualCoefficientPoint
public import NLW.Radial.WaveActualCoefficientWords
import NLW.Radial.JoinedHighOrderActualJets
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The inward correction of the base in the scaled variables

(3.30) and the proof of Lemma 6.2. The correction `χ_K (U + Q)` of the radial background, where `U`
is a stage of an inward history and `Q` a layer potential, multiplied by a cutoff at `κ = 1 - ε ^ (1
/ 8)`, is smooth near the sphere in the variables `(x, R y, θ)`, and its derivatives are at most a
constant times `ε ^ (3 / 2)`, under the hypotheses of `exists_seedTrialOpInward_jet`.
-/

public section

open Filter Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Cover" => (ℝ × ℝ) × ℝ × Space

/-- The cutoff which is zero for `κ ≤ 1 - (7 / 8) ε ^ (1 / 8)` and one for `κ ≥ 1 - (3 / 4) ε ^ (1 / 8)`. -/
@[expose] noncomputable def seedTrialOpInwardCut (ε x : ℝ) : ℝ :=
  Real.smoothTransition (8 * ε ^ (7 / 8 : ℝ) * x + 7)

/-- The correction with the cutoffs in the variables `(x, R y, θ)`. -/
@[expose] noncomputable def seedTrialOpInward (ε R K : ℝ) (U : Cover → ℝ) (w : InwardSpherePoint) : ℝ :=
  seedTrialOpInwardCut ε w.1 * (inwardRadialCutoff (waveActualKappa ε w / K) * U (waveActualCover ε R w))

private theorem scale_eq {ε : ℝ} (hε : 0 < ε) (x : ℝ) : ε * x = ε ^ (1 / 8 : ℝ) * (ε ^ (7 / 8 : ℝ) * x) := by
  rw [← mul_assoc, ← Real.rpow_add hε]
  norm_num

theorem seedTrialOpInwardCut_eq_one {ε x : ℝ} (hε : 0 < ε) (hx : 1 - 3 / 4 * ε ^ (1 / 8 : ℝ) ≤ 1 + ε * x) :
    seedTrialOpInwardCut ε x = 1 := by
  have h₀ := Real.rpow_pos_of_pos hε (1 / 8 : ℝ)
  rw [scale_eq hε] at hx
  have h₁ : -(3 / 4) ≤ ε ^ (7 / 8 : ℝ) * x := by
    by_contra! h
    linarith only [hx, mul_lt_mul_of_pos_left h h₀]
  exact Real.smoothTransition.one_of_one_le (by linarith only [h₁])

private theorem cut_eventually_zero {ε : ℝ} (hε : 0 < ε) {w : InwardSpherePoint}
    (hw : waveActualKappa ε w ≤ 1 - ε ^ (1 / 8 : ℝ)) : ∀ᶠ u : InwardSpherePoint in 𝓝 w, seedTrialOpInwardCut ε u.1 = 0 := by
  have h₀ := Real.rpow_pos_of_pos hε (1 / 8 : ℝ)
  have h₁ : ε ^ (7 / 8 : ℝ) * w.1 ≤ -1 := by
    rw [waveActualKappa, scale_eq hε] at hw
    by_contra! h
    linarith only [hw, mul_lt_mul_of_pos_left h h₀]
  have hc : Continuous fun u : InwardSpherePoint => 8 * ε ^ (7 / 8 : ℝ) * u.1 + 7 := by fun_prop
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (show 8 * ε ^ (7 / 8 : ℝ) * w.1 + 7 < 0 by
    linarith only [h₁]))] with u hu
  exact Real.smoothTransition.zero_of_nonpos hu.le

/-- The derivatives of the first cutoff. -/
private theorem exists_cut_jet (n : ℕ) : ∃ C ≥ (0 : ℝ), ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ w : InwardSpherePoint,
    WaveActualJet n (fun u : InwardSpherePoint => seedTrialOpInwardCut ε u.1) w C := by
  obtain ⟨D, hD₁, hD⟩ := exists_smoothTransition_affine_jetLe n
  refine ⟨8 ^ n * D, by positivity, fun {ε} hε hε₁ w => ?_⟩
  have h₀ : ε ^ (7 / 8 : ℝ) ≤ 1 := Real.rpow_le_one hε.le hε₁ (by norm_num)
  have h₁ := Real.rpow_nonneg hε.le (7 / 8 : ℝ)
  have h₂ := hD (8 * ε ^ (7 / 8 : ℝ)) 7 w.1 8 (by rw [abs_of_nonneg (by positivity)]; linarith only [h₀])
    (by norm_num)
  refine .of_iteratedDeriv (Eventually.of_forall fun s => ?_) h₂.le
  exact Real.smoothTransition.contDiff.contDiffAt.comp s (by fun_prop)

/-- The derivatives of the correction near a point where it has the form of (5.7). -/
private theorem correction_jet {m r : ℕ} {A ε D₁ β : ℝ} {T h c Q : InwardSpherePoint → ℝ}
    {f : ℕ → InwardSpherePoint → ℝ} {z : InwardSpherePoint} (H : WaveActualLocal m r A ε D₁ β T h c Q f z)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hD : 1 ≤ D₁) (hβ : β ≤ 1) (hsmall : ε * D₁ ^ 8 ≤ 1) :
    WaveActualJet (m + 1) (waveActualCorrection r ε T h c Q f) z
      (2 ^ (m + 1) * (A * (A + 2 ^ (m + 1) * (A * ((r + 3) * A)) + A)) * (ε ^ 2 * D₁ ^ 2)) := by
  have hA : 0 ≤ A := H.taper.nonneg
  have hD₂ : 1 ≤ D₁ ^ 2 := one_le_pow₀ hD
  have hsum : WaveActualJet (m + 1) (fun w => ∑ j ∈ range (r + 3), ε ^ (j + 2) * f j w) z ((r + 3) * (A * ε ^ 2)) := by
    refine (WaveActualJet.sum (range (r + 3)) fun j hj => ((H.fast j (mem_range.1 hj)).of_le
      (Nat.le_succ (m + 1))).const_mul (ε ^ (j + 2))).mono ?_
    refine (sum_le_card_nsmul _ _ (A * ε ^ 2) fun j _ => ?_).trans_eq ?_
    · rw [abs_of_pos (pow_pos hε _)]
      calc ε ^ (j + 2) * (A * β * D₁ ^ (8 * j)) = A * ε ^ 2 * (β * (ε * D₁ ^ 8) ^ j) := by
            rw [mul_pow, ← pow_mul, pow_add]
            ring
        _ ≤ A * ε ^ 2 * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have h₁ : (ε * D₁ ^ 8) ^ j ≤ 1 := pow_le_one₀ (by positivity) hsmall
            have h₂ : 0 ≤ (ε * D₁ ^ 8) ^ j := by positivity
            exact (mul_le_mul_of_nonneg_right hβ h₂).trans (by rw [one_mul]; exact h₁)
        _ = _ := mul_one _
    · rw [card_range, nsmul_eq_mul]
      push_cast
      ring
  have hall := H.taper.mul ((H.slow.add (H.cutoff.mul hsum)).add H.layer)
  refine hall.mono ?_
  rw [mul_assoc (2 ^ (m + 1) : ℝ), mul_assoc A]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hA) (by positivity)
  have h₁ : ε ^ 2 ≤ ε ^ 2 * D₁ ^ 2 := le_mul_of_one_le_right (by positivity) hD₂
  have h₂ : ε ^ 4 ≤ ε ^ 2 * D₁ ^ 2 := (pow_le_pow_of_le_one hε.le hε₁ (by norm_num)).trans h₁
  have h₃ : (2 : ℝ) ^ (m + 1) * (A * ((r + 3) * (A * ε ^ 2))) ≤
      2 ^ (m + 1) * (A * ((r + 3) * A)) * (ε ^ 2 * D₁ ^ 2) := by
    calc _ = 2 ^ (m + 1) * (A * ((r + 3) * A)) * ε ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by positivity)
  have h₄ := mul_le_mul_of_nonneg_left h₂ hA
  linarith only [h₃, h₄, show (A + 2 ^ (m + 1) * (A * ((r + 3) * A)) + A) * (ε ^ 2 * D₁ ^ 2) =
    A * (ε ^ 2 * D₁ ^ 2) + 2 ^ (m + 1) * (A * ((r + 3) * A)) * (ε ^ 2 * D₁ ^ 2) + A * (ε ^ 2 * D₁ ^ 2) by ring]

/-- (3.30) and the proof of Lemma 6.2: the derivatives of order at most `n + 1` of the correction
with the cutoffs, in the variables `(x, R y, θ)`, are at most `C ε ^ (3 / 2)` at all points of the
sphere. The constant depends on the order, the largest stage, the labels and the bound `B`. The
hypotheses are the bounds `WaveActualBudget` of the coefficients of the stage and `WaveActualLayer`
of the layer. -/
theorem exists_seedTrialOpInward_jet {N Λ : ℕ} (labels : IncidentLabels N Λ) (n M : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C ≥ (0 : ℝ), ∀ {a aStar J D d : ℝ} (P : InwardPacketData N Λ aStar J D d)
      (S : InwardSequenceStage a (fun _ : Unit ↦ P.count)) {r : ℕ}, r ≤ M →
      ∀ {ε R K : ℝ} {Q : Cover → ℝ}, 0 < ε → ε ≤ 1 → 1 ≤ D → 1 ≤ K → R * ε = J → a = 1 - ε ^ (1 / 8 : ℝ) →
        ε * (ε ^ (-1 / 128 : ℝ)) ^ 8 ≤ 1 → WaveActualBudget (n + 2) r B ε P S → WaveActualLayer (n + 1) B ε R K Q →
          ∀ {w : InwardSpherePoint}, ‖w.2.1‖ = R →
            WaveActualJet (n + 1) (seedTrialOpInward ε R K (seedInwardCorrection P S labels r ε + Q)) w
              (C * ε ^ (3 / 2 : ℝ)) := by
  obtain ⟨A, hA₁, hloc⟩ := exists_waveActualLocal labels n M hB
  obtain ⟨C₁, hC₁, hcut⟩ := exists_cut_jet (n + 1)
  have hA : 0 ≤ A := zero_le_one.trans hA₁
  let C₂ : ℝ := 2 ^ (n + 1) * (A * (A + 2 ^ (n + 1) * (A * ((M + 3) * A)) + A))
  have hC₂ : 0 ≤ C₂ := by positivity
  refine ⟨2 ^ (n + 1) * (C₁ * C₂), by positivity, ?_⟩
  intro a aStar J D d P S r hr ε R K Q hε hε₁ hD hK hR ha hsmall hbud hlay w hw
  have h32 : 0 ≤ ε ^ (3 / 2 : ℝ) := Real.rpow_nonneg hε.le _
  have hnn : 0 ≤ 2 ^ (n + 1) * (C₁ * C₂) * ε ^ (3 / 2 : ℝ) := by positivity
  have hzero : WaveActualJet (n + 1) (fun _ : InwardSpherePoint => (0 : ℝ)) w
      (2 ^ (n + 1) * (C₁ * C₂) * ε ^ (3 / 2 : ℝ)) :=
    (WaveActualJet.const (n + 1) 0 w).mono (by rwa [abs_zero])
  rcases le_or_gt (waveActualKappa ε w) (1 - ε ^ (1 / 8 : ℝ)) with h₁ | h₁
  · refine hzero.congr ?_
    filter_upwards [cut_eventually_zero hε h₁] with u hu
    rw [seedTrialOpInward, hu, zero_mul]
  rcases le_or_gt (waveActualKappa ε w) K with h₂ | h₂
  · obtain ⟨c, f, -, hl, he⟩ := hloc P S hr hε hε₁ hD hK hR ha hsmall hbud hlay hw (ha.trans_lt h₁) h₂
    have hη : 0 < ε ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hε _
    have hη₁ : ε ^ (1 / 8 : ℝ) ≤ 1 := Real.rpow_le_one hε.le hε₁ (by norm_num)
    have hκ : 0 ≤ waveActualKappa ε w := by linarith only [h₁, hη₁]
    have hβ : ((1 + waveActualKappa ε w) ^ 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right hκ))
    have hD₁ : 1 ≤ ε ^ (-1 / 128 : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε₁ (by norm_num)
    have h₃ := (correction_jet hl hε hε₁ hD₁ hβ hsmall).congr he
    have hpow : ε ^ 2 * (ε ^ (-1 / 128 : ℝ)) ^ 2 ≤ ε ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast ε 2, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hε.le, ← Real.rpow_add hε]
      exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
    have hrM : (r : ℝ) ≤ M := by exact_mod_cast hr
    have h₄ : 2 ^ (n + 1) * (A * (A + 2 ^ (n + 1) * (A * ((r + 3) * A)) + A)) *
        (ε ^ 2 * (ε ^ (-1 / 128 : ℝ)) ^ 2) ≤ C₂ * ε ^ (3 / 2 : ℝ) := by
      refine mul_le_mul ?_ hpow (by positivity) hC₂
      change _ ≤ 2 ^ (n + 1) * (A * (A + 2 ^ (n + 1) * (A * ((M + 3) * A)) + A))
      gcongr
    refine ((hcut hε hε₁ w).mul (h₃.mono h₄)).mono (le_of_eq ?_)
    ring
  · refine hzero.congr ?_
    have hc : Continuous (waveActualKappa ε) := continuous_const.add (continuous_const.mul continuous_fst)
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h₂)] with u hu
    have hK₀ : 0 < K := one_pos.trans_le hK
    rw [seedTrialOpInward, inwardRadialCutoff_eq_zero ((le_div_iff₀ hK₀).2 (by linarith only [hu, hK₀])), zero_mul,
      mul_zero]

/-- The correction has the period `2 π` in the angles at the points of the sphere. -/
theorem seedTrialOpInward_periodic {ε R K : ℝ} {U : Cover → ℝ} (hR : 0 < R)
    (hU₁ : ∀ θ κ (y : UnitSphere), U (θ + (2 * Real.pi, 0), κ, y) = U (θ, κ, y))
    (hU₂ : ∀ θ κ (y : UnitSphere), U (θ + (0, 2 * Real.pi), κ, y) = U (θ, κ, y)) (x : ℝ) (Y : Space) (θ : ℝ × ℝ)
    (hY : ‖Y‖ = R) :
    seedTrialOpInward ε R K U (x, Y, θ + (2 * Real.pi, 0)) = seedTrialOpInward ε R K U (x, Y, θ) ∧
      seedTrialOpInward ε R K U (x, Y, θ + (0, 2 * Real.pi)) = seedTrialOpInward ε R K U (x, Y, θ) := by
  let y : UnitSphere := ⟨R⁻¹ • Y, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, hY, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_cancel₀ hR.ne'])⟩
  constructor
  · change _ * (_ * U (θ + (2 * Real.pi, 0), 1 + ε * x, (y : Space))) = _ * (_ * U (θ, 1 + ε * x, (y : Space)))
    rw [hU₁]
    rfl
  · change _ * (_ * U (θ + (0, 2 * Real.pi), 1 + ε * x, (y : Space))) = _ * (_ * U (θ, 1 + ε * x, (y : Space)))
    rw [hU₂]
    rfl

end NLW
