module

public import NLW.Acoustic.SeedResidualFinalExists
public import NLW.Acoustic.SeedResidualFinalBudget
import NLW.Acoustic.JoinedLinearSeedLocalBounds
import NLW.Acoustic.BaseFamilySeedCoreBudget
import NLW.Radial.JoinedKernelSupports
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The residual slots for every regular readout

The contraction in the proof of Proposition 6.1, with the damping `δ`. The nondegeneracy of the
segments of the trial fields holds for all small `ε`, if the approximation has the regularity, the
period and the bounds of the first jet which are used for the solver of the seed. So the residual
slots exist for every readout of the intermediate slots with the three properties which the
construction of the readout gives: its values on the smooth fields, its regularity, and the bound of
its derivatives of order at most two.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Outer" => ℝ × Slow
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Slow
local notation "Chart" => ℝ × ℝ × Space
local notation "Cover" => Angles × ℝ × Space
local notation "Torus" => (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))

open JoinedParams

/-- The contraction in the proof of Proposition 6.1: for all small `ε` the segments of the readouts
of the trial ball of radius `ε ^ Br` are nondegenerate. The exponent `c₀` is a number, and `c₀ ≤
Br`. The approximation `P` has `k` derivatives off the polar axis for `low < κ < K` and period one,
and for `low < κ < 3 K / 2` its seed has radial derivative at least `c₃ / max 1 κ` and first jet at
most `T / ε ^ N₄`. The bound for `ε` depends on `k`, `N₄`, `c₃`, `T` and `ℓ`, but not on `Br`. -/
theorem exists_eventually_seedResidual_segments : ∃ c₀ : ℕ, ∀ {k : ℕ}, dampingCoreOrder ≤ k →
    ∀ (N₄ : ℕ) {c₃ T : ℝ}, 0 < c₃ → 0 ≤ T → ∀ {ℓ : ℝ}, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → ‖q.Ω‖ ≤ 1 →
        ∀ g : ℝ → ℝ, SeedTrialOpProfile q g → ∀ {P₁ : Smooth} {m mid c Br : ℕ}, c₀ ≤ Br → 4 ≤ m →
          k + 3 ≤ mid → ∀ {y₀ : UnitSphere}
          {Ev Ed : q.FieldSlots m (some y₀) → q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀)}
          {src chirp : q.SupSource m y₀} {cap t t' d b : ℝ}
          (h : SeedTheory q P₁ m mid c y₀ Ev Ed src chirp (q.ε ^ Br) cap t t' d b)
          {low : ℝ} {P : Cover → ℝ}, 9 / 10 ≤ low → low < q.K →
          (∀ x : Cover, x.2.1 ∈ Ioo low q.K → x.2.2 ≠ 0 → ContDiffAt ℝ k P x) →
          (∀ i : Fin 2, ∀ x : Cover, P (x.1 + Fin.cases (1, 0) (fun _ ↦ (0, 1)) i, x.2) = P x) →
          (∀ θ : Angles, ∀ κ ∈ Ioo low (3 / 2 * q.K), ∀ (y : UnitSphere)
            (e : OrthonormalBasis (Fin 3) ℝ Space), e 0 = (y : Space) →
            let a := acousticOuterFirst (scaledAcousticGraphJet (nullSphereRadius (q.α * q.L))
              (seedShellBase q.K q.ε q.Ω (seedRadialPotential q.α q.L g) P θ) 0 κ y e)
            c₃ / max 1 κ ≤ a.1 ∧ ‖a‖ ≤ T / q.ε ^ N₄) →
          ∀ rd : q.FieldSlots mid (some y₀) →ₗ[ℝ] (Torus × Space → ℝ),
            SeedResidualFinalReadout h low rd → SeedResidualFinalSegments q g P low
              {f | ∃ v ∈ h.solver.ball, f = graphTrialSeedLift (rd (h.solver.mid v))} := by
  obtain ⟨c₄, hloc⟩ := exists_eventually_seedLocalBounds
  refine ⟨c₄ + 2, fun {k} hk N₄ {c₃ T} hc₃ hT {ℓ} hℓ => ?_⟩
  filter_upwards [hloc k 2 hℓ, eventually_seedCoreEstimatesOrder one_pos one_pos,
    eventually_seedCore_segment_budget N₄ hℓ hc₃ hT zero_le_one,
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))]
    with ε hloc hcore hbudget hε₃
  rintro p hp hpε q rfl rfl hα hΩ g hg P₁ m mid c Br hBr hm hkm y₀ Ev Ed src chirp cap t t' d
      b h low P
    hlow hlowK hPs hPp hjet rd hrd
  have hε₃ : q.ε < 1 / 3 := hε₃
  have hlow₀ : 0 < low := by linarith only [hlow]
  have hv : |q.Ω.1| ≤ 1 ∧ |q.Ω.2| ≤ 1 := max_le_iff.1 hΩ
  have hρ : Real.sinh (radialXi q.α q.L low) ≤ q.seedCoreRadius :=
    (Real.sinh_lt_sinh.2 (radialXi_lt_of_kappa_lt q.alpha_pos q.L_pos (by norm_num)
      (by linarith only [hlow]))).le
  have hest := hcore q rfl hΩ hBr hk h (by linarith only [hlow]) hlowK hρ
    (hloc p hp hpε q rfl rfl hα (by linarith only [hv.1, hv.2]) hm hkm y₀) hPs hPp
  obtain ⟨htime, hspace⟩ := hbudget p hp hpε
  rw [← hα] at htime hspace
  have hα₁ : q.α < 1 := q.alpha_lt.trans (by norm_num)
  have h₁ : q.α * q.ε ≤ 1 :=
    (mul_le_of_le_one_left q.eps_pos.le hα₁.le).trans q.eps_lt_one.le
  refine seedResidual_segments hest.core hrd hg hg.seedResidual_gap
    ⟨fun κ => c₃ / max 1 κ, fun _ => T / q.ε ^ N₄, T / q.ε ^ N₄, T / q.ε ^ N₄, htime, fun κ hκ =>
      ⟨hspace κ ⟨hlow₀.trans hκ.1, hκ.2⟩, fun θ y e hy => ?_⟩⟩
    zero_le_one (by rw [mul_one]; exact hε₃.le) (by rwa [mul_one]) hlow₀ hlowK
  obtain ⟨h₂, h₃⟩ := hjet θ κ hκ y e hy
  have n₂ := (norm_snd_le _).trans h₃
  have n₃ := (norm_snd_le _).trans n₂
  exact ⟨h₂, (norm_fst_le _).trans h₃, (norm_fst_le _).trans n₂, (norm_fst_le _).trans n₃,
    (norm_snd_le _).trans n₃⟩

/-- The contraction in the proof of Proposition 6.1, with the damping `δ`: the residual slots for
all small `ε` and for every regular readout.

Let `10 ≤ m`, `2 ≤ a`, `dampingCoreOrder ≤ k` and `k + 3 ≤ mid`. There is an exponent `c`, which
depends on `m`, `mid`, `a` and `k`, such that for every `Br ≥ c`, all numbers `N₄`, `c₃ > 0`,
`T ≥ 0`, `ℓ > 0` and all small `ε` the following holds for all parameters `q` with a rounded odd
exponent and `‖Ω‖ ≤ 1`, every radial profile `g`, and every base `A`, `P₁`, `U` with the conditions
`SeedTrialOpCorrection`, `SeedTrialOpWaveBase` and `SeedTrialOpRepresents`, with `P₁ = 0` for
`κ > K / 2`. There is a smooth joined source `s₁`, the damping source. Let `A` represent the
approximation `P` above the height `low`, where `1 - ε ^ (1/8) / 2 ≤ low`, and let `P` have `k`
derivatives off the polar axis for `low < κ < K`, period one, radial derivative at least
`c₃ / max 1 κ` and first jet at most `T / ε ^ N₄`. Let `h` be a solver of the seed in the trial ball
of radius `ε ^ Br`, whose damping source is `s₁`, whose undamped source is zero on the ball for
`κ ≥ K` and has the values of the outer prescription for `low < κ < K`, and whose trial operators
are the limits of the operators of smooth fields. Then the residual slots exist for every readout
with the values of the smooth fields, `k` continuous derivatives and the bound of the derivatives of
order at most two. -/
theorem exists_eventually_seedResidualSlots_of_readout {m mid a k : ℕ} (hm : 10 ≤ m) (ha : 2 ≤ a)
    (hk : dampingCoreOrder ≤ k) (hkm : k + 3 ≤ mid) : ∃ c : ℕ, ∀ Br : ℕ, c ≤ Br →
    ∀ (N₄ : ℕ) {c₃ T : ℝ}, 0 < c₃ → 0 ≤ T → ∀ {ℓ : ℝ}, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → ‖q.Ω‖ ≤ 1 →
        ∀ g : ℝ → ℝ, SeedTrialOpProfile q g → ∀ (A P₁ : Smooth) (U : Cover → ℝ),
          SeedTrialOpCorrection (m + 3) a q A → SeedTrialOpWaveBase (m + 2) a q A P₁ →
          SeedTrialOpRepresents q U A →
          (∀ w : Outer, 1 / 2 * q.K < 1 + q.ε * w.1 → (P₁ : Outer → ℝ) w = 0) →
          ∃ s₁ : q.sourceSpace, ∀ (P : Cover → ℝ) (low : ℝ), SeedResidualFinalBase q P A low →
            1 - q.ε ^ (1 / 8 : ℝ) / 2 ≤ low →
            (∀ x : Cover, x.2.1 ∈ Ioo low q.K → x.2.2 ≠ 0 → ContDiffAt ℝ k P x) →
            (∀ i : Fin 2, ∀ x : Cover, P (x.1 + Fin.cases (1, 0) (fun _ ↦ (0, 1)) i, x.2) = P x) →
            (∀ θ : Angles, ∀ κ ∈ Ioo low (3 / 2 * q.K), ∀ (y : UnitSphere)
              (e : OrthonormalBasis (Fin 3) ℝ Space), e 0 = (y : Space) →
              let a := acousticOuterFirst (scaledAcousticGraphJet (nullSphereRadius (q.α * q.L))
                (seedShellBase q.K q.ε q.Ω (seedRadialPotential q.α q.L g) P θ) 0 κ y e)
              c₃ / max 1 κ ≤ a.1 ∧ ‖a‖ ≤ T / q.ε ^ N₄) →
            ∀ (y₀ : UnitSphere) {c' : ℕ}
            {Ev Ed : q.FieldSlots m (some y₀) →
                q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀)}
            {cap t t' d b : ℝ} (s₀ : q.sourceSpace)
            (h : SeedTheory q P₁ m mid c' y₀ Ev Ed (q.seedSourceOf m y₀ s₀) (q.seedSourceOf m y₀ s₁)
              (q.ε ^ Br) cap t t' d b),
            SeedTrialOpIsLimit q m y₀ (q.ε ^ Br) (seedTrialOpTotal q g A P₁) Ev →
            SeedTrialOpIsLimit q m y₀ (q.ε ^ Br) (seedTrialOpTotalDamping q g A) Ed →
            (∀ y : Slow, q.K ≤ q.ballKappa y.2 → ((s₀ : Ball × Smooth).1 : Slow → ℝ) y = 0) →
            (∀ y : Slow, low < q.ballKappa y.2 → q.ballKappa y.2 < q.K →
              ∀ e : OrthonormalBasis (Fin 3) ℝ Space, e 0 = (sphereNormalize y.2 : Space) →
                ((s₀ : Ball × Smooth).2 : Outer → ℝ) (q.readPoint y) =
                  q.ε * q.amplitudeAt (hyperbolicRadius y.2) *
                      seedInputsOuterSource q.α q.L q.K q.ε 0
                    q.Ω (seedRadialPotential q.α q.L g) P e y) →
            ∀ rd : q.FieldSlots mid (some y₀) →ₗ[ℝ] (Torus × Space → ℝ),
              (∀ v : q.fieldSpace, ∀ z : Slow, ‖z.2‖ ≤ Real.sinh (radialXi q.α q.L low) →
                graphTrialSeedLift (rd (h.solver.mid (q.fieldJet m (some y₀) v))) z =
                  (q.readBall v.1 : Slow → ℝ) z) →
              (∀ u, ContDiff ℝ k (graphTrialSeedLift (rd u))) →
              (∃ C : ℝ, ∀ u, ∀ i ≤ 2, ∀ z : Slow,
                ‖iteratedFDeriv ℝ i (graphTrialSeedLift (rd u)) z‖ ≤ C * ‖u‖) →
              Nonempty (SeedCoreResidualSlots h.solver (q.fieldJet m (some y₀)) rd q.α q.L
                  q.K q.ε low
                q.Ω g P (fun θ : Angles => seedResidualBox θ (Real.sinh (radialXi q.α q.L low)))
                (fun θ => seedResidualMeasure θ (Real.sinh (radialXi q.α q.L low)))) := by
  obtain ⟨c₁, hslots⟩ := exists_eventually_seedResidualSlots hm ha
  obtain ⟨c₀, hseg⟩ := exists_eventually_seedResidual_segments
  refine ⟨c₁ + c₀ + 1, fun Br hBr N₄ c₃ T hc₃ hT ℓ hℓ => ?_⟩
  have hpow : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ^ (1 / 8 : ℝ) < 1 / 5 := by
    have h : Tendsto (fun ε : ℝ => ε ^ (1 / 8 : ℝ)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (1 / 8 : ℝ))) :=
      (Real.continuousAt_rpow_const 0 _ (Or.inr (by norm_num))).tendsto
    rw [Real.zero_rpow (by norm_num)] at h
    exact (h.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by norm_num))
  have hk₂ : 2 ≤ k := by
    unfold dampingCoreOrder at hk
    exact le_trans (by omega) hk
  filter_upwards [hslots ℓ 1 hℓ, hseg hk N₄ hc₃ hT hℓ,
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), hpow]
    with ε hslots hseg hε₂ hedge
  rintro p hp hpε q rfl hqℓ hα hΩ g hg A P₁ U hA hP hU hP₁
  obtain ⟨s₁, hs₁⟩ := hslots p hp hpε q rfl hqℓ hα hΩ g hg A P₁ U hA hP hU hP₁
  refine ⟨s₁, fun P low hbase hcut hPs hPp hjet y₀ c' Ev Ed cap t t' d b s₀ h hEv hEd h₀ h₁ rd
      hval hsm
    hbd => ?_⟩
  have hε₂ : q.ε < 1 / 2 := hε₂
  have hr : 2 * q.ε ^ Br ≤ q.ε ^ c₁ := by
    have h₂ : q.ε ^ Br ≤ q.ε ^ c₁ * q.ε := by
      rw [← pow_succ]
      exact pow_le_pow_of_le_one q.eps_pos.le q.eps_lt_one.le (by omega)
    have h₃ : q.ε ^ c₁ * q.ε ≤ q.ε ^ c₁ * (1 / 2) :=
      mul_le_mul_of_nonneg_left hε₂.le (pow_nonneg q.eps_pos.le _)
    linarith only [h₂, h₃]
  have hrd : SeedResidualFinalReadout h low rd :=
    ⟨hval, fun u => (hsm u).of_le (by exact_mod_cast hk₂), hbd⟩
  exact hs₁ P low hbase hcut y₀ s₀ h hr hEv hEd h₀ h₁ rd hrd
    (hseg p hp hpε q rfl hqℓ hα hΩ g hg (by omega) (by omega) hkm h (by linarith only [hcut, hedge])
      hbase.low_lt hPs hPp hjet rd hrd)

end NLW
