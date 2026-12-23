module

public import NLW.Radial.WaveActualCoefficientWave

import all NLW.Angular.InwardSpherePatch
import NLW.Radial.JoinedHighOrderActualFinal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The large coefficient for the actual inward histories

Sections 3.4 and 3.5, Corollary 4.4 and Lemma 6.2. The main theorem is conditional: it assumes an
inward history with the coefficient bounds `WaveActualHistoryBounds`, and a layer potential with the
bounds `WaveActualLayer`. It derives the hypotheses on the stage and on the envelopes which are used
for the large coefficient. Histories with such bounds, uniform in `ε` and in the odd exponent, are
the subject of `exists_inward_histories_of_odd`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Cover" => (ℝ × ℝ) × ℝ × Space
local notation "Outer" => ℝ × (ℝ × ℝ) × Space
local notation "Smooth" => joinedSmoothAlgebra Outer

theorem WaveActualLayer.mono {m : ℕ} {B B' ε R K : ℝ} {Q : Cover → ℝ}
    (h : WaveActualLayer m B ε R K Q) (hB : B ≤ B') : WaveActualLayer m B' ε R K Q :=
  ⟨h.periodic₁, h.periodic₂, fun w hw h₁ h₂ => (h.jets w hw h₁ h₂).mono
    (mul_le_mul_of_nonneg_right hB (by positivity))⟩

/-- The bounds of all orders of the coefficients of a history of stages, as in
`exists_inward_histories_of_odd`, see (3.30). -/
@[expose] def WaveActualHistoryBounds {a aStar J D d : ℝ} {N Λ : ℕ} (Bd : ℕ → ℕ → ℕ → ℕ → ℝ)
    (M : ℕ) (D₁ : ℝ) (P : InwardPacketData N Λ aStar J D d)
    (S : ℕ → InwardSequenceStage a (fun _ : Unit ↦ P.count)) : Prop :=
  ∀ n j b s : ℕ,
    (∀ r ≤ M, ∀ k m, m ≤ r + 2 → ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain a,
      profileSlowWeight (tsupport (P.envelope k)) b s z * ((S r).fast () k m).jetSeminorm l w z ≤
        Bd n j b s * D₁ ^ (8 * m)) ∧
    (∀ r ≤ M, ∀ m ≤ r, ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n → ∀ t ≥ a,
      ∀ y : UnitSphere, |scaledSphereWord J w (fun v ↦ iteratedDerivWithin l
        (fun t' ↦ ((S r).slow () m).value (t', v)) (Ici a) t) y| ≤
          Bd n j b s * D₁ ^ (8 * m + 2) / (1 + t / D₁ ^ 2) ^ b)

/-- The bounds of all orders give the bounds used for the large coefficient. -/
theorem WaveActualHistoryBounds.budget {a aStar J D d ε : ℝ} {N Λ : ℕ} {Bd : ℕ → ℕ → ℕ → ℕ → ℝ}
    {M m r : ℕ} {P : InwardPacketData N Λ aStar J D d}
    {S : ℕ → InwardSequenceStage a (fun _ : Unit ↦ P.count)}
    (h : WaveActualHistoryBounds Bd M (ε ^ (-1 / 128 : ℝ)) P S) (hBd : ∀ n j b s, 0 ≤ Bd n j b s)
    (hε : 0 < ε) (ha : 0 ≤ a) (hr : r ≤ M)
    (hF : ∀ k j, j ≤ r + 2 → RapidProfile a univ ((S r).fast () k j).representative) :
    WaveActualBudget m r (Bd m m 2 256) ε P (S r) := by
  have hD : 0 < ε ^ (-1 / 128 : ℝ) := Real.rpow_pos_of_pos hε _
  refine ⟨hF, fun k j hj l hl i hi z => (h m m 2 256).1 r hr k j hj l hl i hi z,
    fun j hj l v hlv t ht y => ((h m m 2 256).2 r hr j hj l v hlv t ht y).trans ?_⟩
  exact div_le_self (mul_nonneg (hBd _ _ _ _) (by positivity)) (one_le_pow₀
    (le_add_of_nonneg_right (div_nonneg (ha.trans ht) (sq_nonneg _))))

private theorem contDiff_physical (ε : ℝ) : ContDiff ℝ ∞ (waveActualPhysical ε) := by
  unfold waveActualPhysical waveActualKappa
  fun_prop

private theorem seedInwardCorrection_periodic {a aStar J D d : ℝ} {N Λ : ℕ}
    (P : InwardPacketData N Λ aStar J D d) (S : InwardSequenceStage a (fun _ : Unit ↦ P.count))
    (A : IncidentLabels N Λ) (r : ℕ) (ε : ℝ) (θ : ℝ × ℝ) (κ : ℝ) (y : UnitSphere) :
    seedInwardCorrection P S A r ε (θ + (2 * Real.pi, 0), κ, y) =
      seedInwardCorrection P S A r ε (θ, κ, y) ∧
    seedInwardCorrection P S A r ε (θ + (0, 2 * Real.pi), κ, y) =
      seedInwardCorrection P S A r ε (θ, κ, y) := by
  have h (θ : ℝ × ℝ) : seedInwardCorrection P S A r ε (θ, κ, (y : Space)) =
      S.sphereCorrection P A r ε (κ, (y : Space), θ) := S.physicalCorrection_smul P A r ε κ y θ
  rw [h, h, h]
  constructor
  · rw [show θ + (2 * Real.pi, 0) = (θ.1 + 2 * Real.pi, θ.2) from Prod.ext rfl (add_zero _)]
    exact S.sphereCorrection_periodic_fst P A r ε κ y θ.2 θ.1
  · rw [show θ + (0, 2 * Real.pi) = (θ.1, θ.2 + 2 * Real.pi) from Prod.ext (add_zero _) rfl]
    exact S.sphereCorrection_periodic_snd P A r ε κ y θ.1 θ.2

/-- The smooth extension of the large coefficient for one stage with the bounds `WaveActualBudget`
and a layer with the bounds `WaveActualLayer`. -/
theorem eventually_exists_smooth_waveActualOuter {N Λ : ℕ} (labels : IncidentLabels N Λ) (m M : ℕ)
    {B : ℝ} (hB : 0 ≤ B) {ℓ : ℝ} (hℓ : 0 < ℓ) : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p →
      |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 → ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ →
        q.α = 2 / ((p : ℝ) - 1) →
      ∀ {a aStar J D d : ℝ}, a = 1 - ε ^ (1 / 8 : ℝ) → J = nullSphereRadius (q.α * (ε ^ 2 * ℓ)) →
        D = ε ^ (-1 / 256 : ℝ) → ∀ (P : InwardPacketData N Λ aStar J D d)
        (S : InwardSequenceStage a (fun _ : Unit ↦ P.count)) {r : ℕ}, r ≤ M →
        WaveActualBudget (m + 3) r B ε P S → ∀ Q : Cover → ℝ,
          WaveActualLayer (m + 2) B ε q.S q.K Q → ∃ P₁ : Smooth,
          (∀ z : Outer, ‖z.2.2‖ = 1 → (P₁ : Outer → ℝ) z = waveActualOuter q.ε q.α (q.ε ^ 2 * q.ℓ)
            q.v q.K (seedInwardCorrection P S labels r ε + Q) z) ∧ P₁ ∈ smallPeriodic ∧
          JoinedRadialSupport (Icc (-(1 / 2) / q.ε) ((q.K / 2 - 1) / q.ε)) P₁ := by
  obtain ⟨C, -, hest⟩ := exists_eventually_waveActualScaled labels (m + 1) M (by omega) hB
  have hη : Tendsto (fun ε : ℝ => ε ^ (1 / 8 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow (by norm_num : (1 / 8 : ℝ) ≠ 0)] using
      (Real.continuousAt_rpow_const 0 (1 / 8 : ℝ) (Or.inr (by norm_num))).tendsto.mono_left
        nhdsWithin_le_nhds
  filter_upwards [hest ℓ hℓ, eventually_joinedActual_rounding hℓ,
    hη.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with ε hest hround hε₂
  rintro p hodd hp q rfl rfl hα a aStar J D d ha hJ hD P S r hr H Q hQ
  have hε := q.eps_pos
  have hε₂ : q.ε ^ (1 / 8 : ℝ) < 1 / 2 := hε₂
  obtain ⟨hα₀, hα₁, hr₁, hr₂⟩ := hround p hodd hp
  rw [← hα] at hα₀ hα₁ hr₁ hr₂
  have hD₁ : 1 ≤ D := hD ▸ Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε q.eps_lt_one.le
    (by norm_num)
  have hRJ : q.S * q.ε = J := (waveActual_radius_mul q).trans hJ.symm
  refine exists_smooth_waveActualOuter hε hε₂.le q.K_pos q.S_pos (fun w hw h₁ h₂ => ?_)
    (fun w hw h₁ h₂ => (hest q.α hα₀ hα₁ hr₁ hr₂ q.v q.slope P S hr hD₁ hRJ ha H hQ hw
      (ha.trans_lt h₁) h₂).1.contDiffAt) (fun θ κ y => ?_) fun θ κ y => ?_
  · have h₃ : ContDiffAt ℝ ∞ (S.physicalCorrection P labels r q.ε) (waveActualPhysical q.ε w) :=
      (S.contDiffOn_physicalCorrection P labels r q.ε H.rapid).contDiffAt
        (prod_mem_nhds (Ici_mem_nhds (ha.trans_lt h₁)) univ_mem)
    have h₄ := (h₃.comp w (contDiff_physical q.ε).contDiffAt).differentiableAt (by simp)
    have h₅ := (hQ.jets w hw h₁ h₂).contDiffAt.differentiableAt (by simp)
    refine (h₄.add h₅).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
    change seedInwardCorrection P S labels r q.ε (waveActualCover q.ε q.S u) + _ = _
    rw [seedInwardCorrection_waveActualCover P S labels r hRJ q.S_pos.ne']
    rfl
  · rw [Pi.add_apply, Pi.add_apply, (seedInwardCorrection_periodic P S labels r q.ε θ κ y).1,
      hQ.periodic₁]
  · rw [Pi.add_apply, Pi.add_apply, (seedInwardCorrection_periodic P S labels r q.ε θ κ y).2,
      hQ.periodic₂]

/-- Lemma 6.2, for the actual inward histories. Fix `N`, `Λ`, the order `m`, the length `M` of the
histories, the family `Bd` of the bounds of their coefficients and the bound `BQ` of the layer. The
class `w` of constants is chosen here, before `ℓ`. Then for every `ℓ > 0`, all small `ε`, every odd
exponent in the rounding interval, every history on `κ ≥ 1 - ε^(1/8)` with the bounds `Bd` and every
stage `r ≤ M`, and every layer potential `Q` with `WaveActualLayer`, there is a smooth function `P₁`
which is `χ (1/R_b - 1/R^app)` on the unit sphere and satisfies `IsWave`. Here `R^app` is the
velocity of the radial background with the correction `χ_K (U + Q)` and `U` is the inward correction
of the stage. The phase velocity of the parameters `q` is that of the angular construction, for
angles of period one. The hypotheses which are not proved here are the bounds of the history and
those on `Q`. Histories with such bounds exist by `exists_inward_histories_of_odd`.
-/
theorem exists_isWave_of_history {N Λ : ℕ} (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) (hN₀ : 0 < N)
    (m M : ℕ) {Bd : ℕ → ℕ → ℕ → ℕ → ℝ} (hBd : ∀ n j b s, 0 ≤ Bd n j b s) {BQ : ℝ} (hBQ : 0 ≤ BQ) :
    ∃ w : JoinedWaveClass N, ∀ ℓ : ℝ, 0 < ℓ → ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p →
      |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 → ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ →
        q.α = 2 / ((p : ℝ) - 1) → q.Ω = (2 * Real.pi)⁻¹ • angularTime N →
      ∀ {a aStar J D d : ℝ}, a = 1 - ε ^ (1 / 8 : ℝ) → J = nullSphereRadius (q.α * (ε ^ 2 * ℓ)) →
        D = ε ^ (-1 / 256 : ℝ) → 0 < d → ∀ (P : InwardPacketData N Λ aStar J D d)
        (pr : ∀ k, InitialProfile a (incidentLabels hN₀ hΛ) (P.envelope k))
        (S : ℕ → InwardSequenceStage a (fun _ : Unit ↦ P.count)) (D₁ : ℝ) (c : ℕ → ℝ) (ℓ' : ℝ),
      InwardSequenceStage.History (fun _ : Unit ↦ P) (fun _ ↦ D₁) hN₀ hΛ (fun _ ↦ pr) c ℓ' M S →
      WaveActualHistoryBounds Bd M (ε ^ (-1 / 128 : ℝ)) P S →
      ∀ r ≤ M, ∀ Q : Cover → ℝ, WaveActualLayer (m + 2) BQ ε q.S q.K Q →
        ∃ P₁ : Smooth, (∀ z : Outer, ‖z.2.2‖ = 1 → (P₁ : Outer → ℝ) z =
          waveActualOuter q.ε q.α (q.ε ^ 2 * q.ℓ) q.v q.K
            (seedInwardCorrection P (S r) (incidentLabels hN₀ hΛ) r ε + Q) z) ∧
          q.IsWave m joinedConePrincipalConstant w P₁ := by
  let labels := incidentLabels hN₀ hΛ
  obtain ⟨C, hC, henv⟩ := exists_waveActual_envelope_jets labels hN₀
    ((by decide : 0 < 4).trans_le hΛ)
  let B : ℝ := Bd (m + 3) (m + 3) 2 256 + BQ
  have hB : 0 ≤ B := add_nonneg (hBd _ _ _ _) hBQ
  obtain ⟨w, hw⟩ := exists_isWave_waveActualOuter hN hΛ labels m M hB
    (Benv := fun n => C * Bd n 0 0 0) fun n => mul_nonneg hC (hBd _ _ _ _)
  refine ⟨w, fun ℓ hℓ => ?_⟩
  filter_upwards [self_mem_nhdsWithin, hw ℓ hℓ,
    eventually_exists_smooth_waveActualOuter labels m M hB hℓ] with ε hε hw hex
  intro p hodd hp q hqε hqℓ hα hΩ a aStar J D d ha hJ hD hd P pr S D₁ c ℓ' hist hbd r hr Q hQ
  have hε : 0 < ε := hε
  have hε₁ : ε < 1 := hqε ▸ q.eps_lt_one
  have ha₀ : 0 ≤ a := by
    rw [ha, sub_nonneg]
    exact Real.rpow_le_one hε.le hε₁.le (by norm_num)
  have ha₁ : a < 1 := by
    rw [ha]
    linarith only [Real.rpow_pos_of_pos hε (1 / 8 : ℝ)]
  have hF : ∀ k j, j ≤ r + 2 → RapidProfile a univ ((S r).fast () k j).representative :=
    fun k j hj => (hist.bounds r hr).rapid_sphere_fast P (S r) ha₀ k hj
  have hlead : ∀ k, (S r).fast () k 0 = (pr k).F0 := fun k => (hist.bounds r hr).leading () k
  have H₀ := hbd.budget (m := m + 3) hBd hε ha₀ hr hF
  have hle : Bd (m + 3) (m + 3) 2 256 ≤ B := le_add_of_nonneg_right hBQ
  have hD₁ : 0 < ε ^ (-1 / 128 : ℝ) := Real.rpow_pos_of_pos hε _
  have H : WaveActualBudget (m + 3) r B ε P (S r) :=
    ⟨H₀.rapid, fun k j hj l hl i hi z => (H₀.fast k j hj l hl i hi z).trans
      (mul_le_mul_of_nonneg_right hle (by positivity)), fun j hj l v hlv t ht y =>
        (H₀.slow j hj l v hlv t ht y).trans (mul_le_mul_of_nonneg_right hle (by positivity))⟩
  have hQ' : WaveActualLayer (m + 2) B ε q.S q.K Q := hQ.mono (le_add_of_nonneg_left (hBd _ _ _ _))
  obtain ⟨P₁, h₁, h₂, h₃⟩ := hex p hodd hp q hqε hqℓ hα ha hJ hD P (S r) hr H Q hQ'
  refine ⟨P₁, h₁, hw p hodd hp q hqε hqℓ hα hΩ ha hJ hD hd P (S r) pr hr hlead H (fun n k y => ?_)
    Q hQ' P₁ h₂ h₃ h₁⟩
  refine (henv ha₁ (pr k) (hlead k ▸ hF k 0 (Nat.zero_le _)) n y).trans
    (mul_le_mul_of_nonneg_left ?_ hC)
  have h₄ := (hbd n 0 0 0).1 r hr k 0 (Nat.zero_le _) n le_rfl 0 le_rfl ⟨(1, y), ha₁.le, mem_univ _⟩
  rwa [hlead k, profileSlowWeight, pow_zero, pow_zero, one_mul, one_mul, mul_zero, pow_zero,
    mul_one] at h₄

end NLW
