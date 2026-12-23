module

public import NLW.Acoustic.SeedTrialOpTotal
public import NLW.Acoustic.SeedTrialOpBaseActual
public import NLW.Radial.WaveActualCoefficientHistory
import NLW.Radial.JoinedLinearBaseInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The trial operators of the seed for the actual inward histories

Lemma 6.2. For the approximate base which is built from the regular radial solution, a stage of an
inward history and a layer potential, the large coefficient `P₁` is in the wave class, and the
operators of the trial fields satisfy the hypotheses `SeedTrialBounds` of the solver of the seed.
The hypotheses which remain are the bounds of the history and of the layer.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Cover" => (ℝ × ℝ) × ℝ × Space
local notation "Smooth" => joinedSmoothAlgebra Outer

/-- The potential of the radial slope. -/
@[expose] noncomputable def seedTrialOpBallPotential (q : JoinedParams) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, q.v s

theorem seedTrialOpProfile_ballPotential (q : JoinedParams) : SeedTrialOpProfile q (seedTrialOpBallPotential q) := by
  have hd (t : ℝ) : HasDerivAt (seedTrialOpBallPotential q) (q.v t) t :=
    q.slope.smooth.continuous.integral_hasStrictDerivAt 0 t |>.hasDerivAt
  have hderiv : deriv (seedTrialOpBallPotential q) = q.v := funext fun t => (hd t).deriv
  refine ⟨contDiff_infty_iff_deriv.2 ⟨fun t => (hd t).differentiableAt, ?_⟩, fun t => ?_, hderiv⟩
  · rw [hderiv]
    exact q.slope.smooth
  · change ∫ s in (0 : ℝ)..-t, q.v s = ∫ s in (0 : ℝ)..t, q.v s
    have h₁ : ∫ s in (0 : ℝ)..t, q.v (-s) = ∫ s in -t..0, q.v s := by
      simpa only [neg_zero] using intervalIntegral.integral_comp_neg (a := 0) (b := t) q.v
    have h₂ : ∫ s in (0 : ℝ)..t, q.v (-s) = -∫ s in (0 : ℝ)..t, q.v s := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun s _ => q.slope.odd s
    rw [intervalIntegral.integral_symm (-t) 0, ← h₁, h₂, neg_neg]

/-- The wave class of a lower order. -/
theorem JoinedParams.IsWave.seedTrialOp_of_le {q : JoinedParams} {N m k : ℕ} {cW : ℝ} {w : JoinedWaveClass N}
    {P₁ : Smooth} (h : q.IsWave m cW w P₁) (hk : k ≤ m) : q.IsWave k cW w P₁ :=
  ⟨h.velocity, h.periodic, ⟨h.large.support, fun a i hi => h.large.bound a i (by omega)⟩, h.waves⟩

/-- Lemma 6.2, for the actual inward histories. Let `32 ≤ mid`, `mid + 7 ≤ m`. There are exponents
`e ≥ 2`, `c'`, which depend only on `m` and `mid` and are chosen before `N` and `Λ`, with the
following property. Fix `N ≥ 56033280` and `Λ ≥ 4`, the length `M` of the histories, the family `Bd`
of the bounds of their coefficients and the bound `BQ` of the layer. Then there is a class `w` of
constants such that for every `Br > c'` and all small `ε`, for every odd exponent in the rounding
interval, every history on `κ ≥ 1 - ε ^ (1 / 8)` with the bounds `Bd`, every stage `r ≤ M` and every
layer `Q` with the bounds `WaveActualLayer` there are

* the outer representation `A` of the correction `U + Q` of the radial background, with its bounds,
* the large coefficient `P₁ = χ (1 / R_b - 1 / R^app)`, in the wave class of order `m`, with its
  relation to the coefficient of the trial operator and its bounds through the order `m + 2`
  (`SeedTrialOpWaveBase`),
* and for every potential `g` of the radial slope (`SeedTrialOpProfile`, for example `seedTrialOpBallPotential q`) and
  every direction `y₀` the operators `Ev`, `Ed` of the trial fields, which are the limits of the operators of
  the smooth fields and satisfy `SeedTrialBounds` in the trial ball of radius `ε ^ Br`, with the size
  `ε ^ (-c') ε ^ Br` of the small operator, the size `ε ^ (-c')` of the damping and the Lipschitz
  constants `ε ^ (-c') ε ^ Br`.

The hypotheses which are not proved here are the bounds of the history and those of the layer. The chirp is an
arbitrary source of order `m`. -/
theorem exists_eventually_seedTrialBounds_of_history {m mid : ℕ} (h₃₂ : 32 ≤ mid) (hmid : mid ≤ m)
    (h₇ : mid + 7 ≤ m) : ∃ e c' : ℕ, 2 ≤ e ∧ ∀ {N Λ : ℕ} (_ : 56033280 ≤ N) (hΛ : 4 ≤ Λ) (hN₀ : 0 < N) (M : ℕ)
    {Bd : ℕ → ℕ → ℕ → ℕ → ℝ}, (∀ n j b s, 0 ≤ Bd n j b s) → ∀ {BQ : ℝ}, 0 ≤ BQ → ∃ w : JoinedWaveClass N,
      ∀ Br : ℕ, c' + 1 ≤ Br → ∀ ℓ : ℝ, 0 < ℓ → ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p →
      |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 → ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ →
        q.α = 2 / ((p : ℝ) - 1) → q.Ω = (2 * Real.pi)⁻¹ • angularTime N →
      ∀ {a aStar J D d : ℝ}, a = 1 - ε ^ (1 / 8 : ℝ) → J = nullSphereRadius (q.α * (ε ^ 2 * ℓ)) →
        D = ε ^ (-1 / 256 : ℝ) → 0 < d → ∀ (P : InwardPacketData N Λ aStar J D d)
        (pr : ∀ k, InitialProfile a (incidentLabels hN₀ hΛ) (P.envelope k))
        (S : ℕ → InwardSequenceStage a (fun _ : Unit ↦ P.count)) (D₁ : ℝ) (c : ℕ → ℝ) (ℓ' : ℝ),
      InwardSequenceStage.History (fun _ : Unit ↦ P) (fun _ ↦ D₁) hN₀ hΛ (fun _ ↦ pr) c ℓ' M S →
      WaveActualHistoryBounds Bd M (ε ^ (-1 / 128 : ℝ)) P S →
      ∀ r ≤ M, ∀ Q : Cover → ℝ, WaveActualLayer (m + 3) BQ ε q.S q.K Q →
        let U : Cover → ℝ := seedInwardCorrection P (S r) (incidentLabels hN₀ hΛ) r ε + Q
        ∃ A P₁ : Smooth, SeedTrialOpCorrection (m + 3) e q A ∧ SeedTrialOpRepresents q U A ∧
          (∀ z : Outer, ‖z.2.2‖ = 1 → (P₁ : Outer → ℝ) z =
            waveActualOuter q.ε q.α (q.ε ^ 2 * q.ℓ) q.v q.K U z) ∧
          q.IsWave m joinedConePrincipalConstant w P₁ ∧ SeedTrialOpWaveBase (m + 2) e q A P₁ ∧
          ∀ g : ℝ → ℝ, SeedTrialOpProfile q g → ∀ y₀ : UnitSphere,
            ∃ Ev Ed : q.FieldSlots m (some y₀) → q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀),
              SeedTrialOpIsLimit q m y₀ (q.ε ^ Br) (seedTrialOpTotal q g A P₁) Ev ∧
              SeedTrialOpIsLimit q m y₀ (q.ε ^ Br) (seedTrialOpTotalDamping q g A) Ed ∧
              ∀ chirp : q.SupSource m y₀, ∃ b : ℝ,
                JoinedParams.SeedTrialBounds q h₃₂ hmid y₀ Ev Ed chirp (q.ε ^ Br) (q.ε⁻¹ ^ c' * q.ε ^ Br)
                  (q.ε⁻¹ ^ c') (q.ε⁻¹ ^ c' * q.ε ^ Br) (q.ε⁻¹ ^ c' * q.ε ^ Br) (q.ε⁻¹ ^ c' * q.ε ^ Br) b := by
  obtain ⟨e, he, hbase⟩ := exists_seedTrialOpBase_of_budget (m + 2)
  obtain ⟨c', hfin⟩ := exists_eventually_seedTrialBounds (a := e) h₃₂ hmid h₇ he
  obtain ⟨M₀, hM₀⟩ := exists_seedTrialOpFar_spreadable 0 0 e he
  obtain ⟨c₀, hgood⟩ := exists_seedTrialOpFarGood 0 0 e M₀
  refine ⟨e, c', he, fun {N Λ} hN hΛ hN₀ M {Bd} hBd {BQ} hBQ => ?_⟩
  let B : ℝ := Bd (m + 4) (m + 4) 2 256 + BQ
  have hB : 0 ≤ B := add_nonneg (hBd _ _ _ _) hBQ
  obtain ⟨w, hw⟩ := exists_isWave_of_history hN hΛ hN₀ (m + 1) M hBd hBQ
  refine ⟨w, fun Br hBr ℓ hℓ => ?_⟩
  let Ω₀ : ℝ := ‖(2 * Real.pi)⁻¹ • angularTime N‖
  filter_upwards [self_mem_nhdsWithin, hbase (incidentLabels hN₀ hΛ) M hB ℓ Ω₀ hℓ, hfin Br hBr ℓ Ω₀ hℓ, hw ℓ hℓ,
    eventually_seedTrialOpWaveBase m e joinedConePrincipalConstant w hℓ, hgood ℓ Ω₀ hℓ]
    with ε hε₀ hbase hfin hw hwave hgood p hodd hp q hqε hqℓ hα hΩ a aStar J D d ha hJ hD hd P pr S D₁ c ℓ' hist hbd r hr Q hQ
  have hε : 0 < ε := hε₀
  have hε₁ : ε < 1 := hqε ▸ q.eps_lt_one
  have hΩ₀ : ‖q.Ω‖ ≤ Ω₀ := by rw [hΩ]
  have ha₀ : 0 ≤ a := by
    rw [ha, sub_nonneg]
    exact Real.rpow_le_one hε.le hε₁.le (by norm_num)
  have hF : ∀ k j, j ≤ r + 2 → RapidProfile a univ ((S r).fast () k j).representative :=
    fun k j hj => (hist.bounds r hr).rapid_sphere_fast P (S r) ha₀ k hj
  have H₀ := hbd.budget (m := m + 4) hBd hε ha₀ hr hF
  have hle : Bd (m + 4) (m + 4) 2 256 ≤ B := le_add_of_nonneg_right hBQ
  have hD₁ : 0 < ε ^ (-1 / 128 : ℝ) := Real.rpow_pos_of_pos hε _
  have H : WaveActualBudget (m + 4) r B ε P (S r) :=
    ⟨H₀.rapid, fun k j hj l hl i hi z => (H₀.fast k j hj l hl i hi z).trans
      (mul_le_mul_of_nonneg_right hle (by positivity)), fun j hj l v hlv t ht y =>
        (H₀.slow j hj l v hlv t ht y).trans (mul_le_mul_of_nonneg_right hle (by positivity))⟩
  obtain ⟨A, hA, hAU⟩ := hbase p hodd hp q hqε hqℓ hα hΩ₀ ha hJ hD P (S r) hr H Q
    (hQ.mono (le_add_of_nonneg_left (hBd _ _ _ _)))
  obtain ⟨P₁, hP, hPw⟩ := hw p hodd hp q hqε hqℓ hα hΩ ha hJ hD hd P pr S D₁ c ℓ' hist hbd r hr Q hQ
  have hz : ∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet 5 none 0) ≤ 0 := fun y => by
    rw [map_zero]
    exact (q.slotNorm_zero (some y)).le
  have hG := ((hgood p hodd hp q hqε hqℓ hα hΩ₀ A le_rfl (hA.of_le (by omega))).2.2 (m := 5) le_rfl none 0 hz
    (pow_nonneg hε.le _)).1
  have hbaseP := hwave p hodd hp q hqε hqℓ hα _ A P₁ hPw hP hAU (hM₀ q A _ hG).2.2.1
  exact ⟨A, P₁, hA, hAU, hP, hPw.seedTrialOp_of_le (Nat.le_succ m), hbaseP, fun g hg y₀ =>
    hfin p hodd hp q hqε hqℓ hα hΩ₀ g hg A P₁ hA hbaseP y₀⟩

end NLW
