module

public import NLW.Acoustic.SeedTrialOpOuter
import NLW.Acoustic.ShiftedInteriorEndpointBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The outer operator of a trial field and its leading part

Proof of Lemma 6.2 on the outer interval. The operator which evaluates the principal coefficients at
the trial endpoint and averages the first variation on the trial segment has polynomial coefficient
bounds. It is Lipschitz in the first jet of the trial field and in `α`
(`exists_outerSeedTrialOperator_pair`). At `α = 0` and the trial field zero it is the linearization
of the leading equation (`outerSeedTrialOperator_zero_zero`).
-/

public section

open Filter Set MeasureTheory
open scoped Topology Interval ContDiff

namespace NLW

open ScaledAcousticJet

private theorem contDiffOn_residual (α L : ℝ) (H : AcousticOuterSecondJet) :
    ContDiffOn ℝ ∞ (fun z : ℝ × AcousticOuterFirstJet => acousticOuterResidual α L z.1 0 z.2 H)
      (outerSeedChirpDomain α L) :=
  (contDiffOn_acoustic_outer_seed_residual α L).comp
    (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hz => ⟨hz, trivial⟩

/-- The outer operator with its averaged part written through the explicit first
variation. -/
theorem outerSeedTrialOperator_eq_integral {α L κ c : ℝ} (p v q : AcousticOuterFirstJet)
    (H K : AcousticOuterSecondJet)
    (hz : ∀ t ∈ Icc (0 : ℝ) 1, (κ, p + t • (c • v)) ∈ outerSeedChirpDomain α L) :
    outerSeedTrialOperator α L κ c p v q H K =
      acousticOuterPrincipal α L κ (p + c • v) K +
        ∫ t in (0 : ℝ)..1, seedTrialOpOuterVar α L κ 0 (p + t • (c • v)) q H := by
  have he (t : ℝ) : ((κ, p) : ℝ × AcousticOuterFirstJet) + t • (c • ((0 : ℝ), v)) =
      (κ, p + t • (c • v)) := by
    simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
  have hmem : (((κ, p), (0, v)) : (ℝ × AcousticOuterFirstJet) × (ℝ × AcousticOuterFirstJet)) ∈
      seedChirpSegmentDomain (outerSeedChirpDomain α L) c := fun t ht => by
    rw [he]
    exact hz t ht
  rw [outerSeedTrialOperator, seedChirpAverage_apply (isOpen_outerSeedChirpDomain α L)
    (contDiffOn_residual α L H) hmem]
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  simp only [he]
  exact fderiv_acousticOuterResidual_eq_seedTrialOpOuterVar _ q H (hz t ht)

section

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem SeedTrialOpOuterFirst.continuousAt {m k : ℕ} {Λ η : ℝ}
    {X X' : D → AcousticOuterFirstJet} {x : D} (h : SeedTrialOpOuterFirst m Λ η k X X' x) :
    ContinuousAt X x :=
  h.radial.left.smooth.continuousAt.prodMk (h.time.left.smooth.continuousAt.prodMk
    (h.angular₁.left.smooth.continuousAt.prodMk h.angular₂.left.smooth.continuousAt))

theorem SeedTrialOpOuterFirst.symm {m k : ℕ} {Λ η : ℝ} {X X' : D → AcousticOuterFirstJet}
    {x : D} (h : SeedTrialOpOuterFirst m Λ η k X X' x) : SeedTrialOpOuterFirst m Λ η k X' X x :=
  ⟨h.radial.symm, h.time.symm, h.angular₁.symm, h.angular₂.symm⟩

theorem SeedTrialOpOuterTest.mono {m k l : ℕ} {Λ : ℝ} {q : D → AcousticOuterFirstJet}
    {K : D → AcousticOuterSecondJet} {x : D} (h : SeedTrialOpOuterTest m k Λ q K x) (hΛ : 1 ≤ Λ)
    (hkl : k ≤ l) : SeedTrialOpOuterTest m l Λ q K x :=
  have hp : Λ ^ k ≤ Λ ^ l := pow_le_pow_right₀ hΛ hkl
  ⟨h.radial.mono hp, h.time.mono hp, h.angular₁.mono hp, h.angular₂.mono hp,
    fun i => (h.second i).mono hp⟩

/-- A constant factor in the unit interval passes to the size of the change. -/
theorem SeedTrialOpOuterFirst.const_smul {m k : ℕ} {Λ η : ℝ} {X X' : D → AcousticOuterFirstJet}
    {x : D} (h : SeedTrialOpOuterFirst m Λ η k X X' x) {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hΛ : 0 ≤ Λ) :
    SeedTrialOpOuterFirst m Λ (c * η) k (fun y => c • X y) (fun y => c • X' y) x :=
  ⟨h.radial.const_mul hc hc1 hΛ, h.time.const_mul hc hc1 hΛ, h.angular₁.const_mul hc hc1 hΛ,
    h.angular₂.const_mul hc hc1 hΛ⟩

/-- The segment with a parameter in the unit interval. -/
theorem SeedTrialOpOuterFirst.segment {m k : ℕ} {Λ η α α' L : ℝ}
    (s : SeedTrialOpOuterScale m Λ η α α' L) {τ : D → ℝ} {p p' u u' : D → AcousticOuterFirstJet}
    {x : D} (hτ : SeedTrialOpJet m τ x 1) (hp : SeedTrialOpOuterFirst m Λ η k p p' x)
    (hu : SeedTrialOpOuterFirst m Λ η k u u' x) :
    SeedTrialOpOuterFirst m Λ η (k + (0 + k + 1) + 1) (fun y => p y + τ y • u y)
      (fun y => p' y + τ y • u' y) x := by
  have hT : SeedTrialOpPair m Λ η 0 τ τ x :=
    SeedTrialOpPair.same (by simpa only [pow_zero] using hτ) s.nonneg s.eta
  exact ⟨s.add hp.radial (s.mul hT hu.radial), s.add hp.time (s.mul hT hu.time),
    s.add hp.angular₁ (s.mul hT hu.angular₁), s.add hp.angular₂ (s.mul hT hu.angular₂)⟩

end

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem SeedTrialOpOuterFirst.fst {m k : ℕ} {Λ η : ℝ} {X X' : E → AcousticOuterFirstJet}
    {x : E} (h : SeedTrialOpOuterFirst m Λ η k X X' x) (t : ℝ) :
    SeedTrialOpOuterFirst m Λ η k (fun z : E × ℝ => X z.1) (fun z => X' z.1) (x, t) :=
  ⟨h.radial.fst t, h.time.fst t, h.angular₁.fst t, h.angular₂.fst t⟩

theorem SeedTrialOpOuterTest.fst {m k : ℕ} {Λ : ℝ} {q : E → AcousticOuterFirstJet}
    {K : E → AcousticOuterSecondJet} {x : E} (h : SeedTrialOpOuterTest m k Λ q K x) (t : ℝ) :
    SeedTrialOpOuterTest m k Λ (fun z : E × ℝ => q z.1) (fun z => K z.1) (x, t) :=
  ⟨h.radial.fst t, h.time.fst t, h.angular₁.fst t, h.angular₂.fst t, fun i => (h.second i).fst t⟩

/-- Near a point whose whole segment is in the domain the operator is the sum of
the principal part and the averaged explicit variation. -/
private theorem eventually_operator_eq {m k : ℕ} {Λ η α L c A : ℝ} {j : ℕ} {κ : E → ℝ}
    {p p' v v' : E → AcousticOuterFirstJet} {H : E → AcousticOuterSecondJet} {x : E}
    (hκ : SeedTrialOpJet m κ x A) (hp : SeedTrialOpOuterFirst m Λ η k p p' x)
    (hv : SeedTrialOpOuterFirst m Λ η k (fun y => c • v y) v' x)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, SeedTrialOpOuterGap j Λ α L (κ x) (p x + t • (c • v x)))
    (q : E → AcousticOuterFirstJet) (K : E → AcousticOuterSecondJet) :
    (fun y => outerSeedTrialOperator α L (κ y) c (p y) (v y) (q y) (H y) (K y)) =ᶠ[𝓝 x]
      fun y => acousticOuterPrincipal α L (κ y) (p y + c • v y) (K y) +
        ∫ t in (0 : ℝ)..1, seedTrialOpOuterVar α L (κ y) 0 (p y + t • (c • v y)) (q y) (H y) := by
  have he (y : E) (t : ℝ) : ((κ y, p y) : ℝ × AcousticOuterFirstJet) +
      t • ((1 : ℝ) • ((0 : ℝ), c • v y)) = (κ y, p y + t • (c • v y)) := by
    simp only [one_smul, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
  have hc : ContinuousAt (fun y => (((κ y, p y), (0, c • v y)) :
      (ℝ × AcousticOuterFirstJet) × (ℝ × AcousticOuterFirstJet))) x :=
    (hκ.smooth.continuousAt.prodMk hp.continuousAt).prodMk
      (continuousAt_const.prodMk hv.continuousAt)
  have hmem : (((κ x, p x), (0, c • v x)) :
      (ℝ × AcousticOuterFirstJet) × (ℝ × AcousticOuterFirstJet)) ∈
      seedChirpSegmentDomain (outerSeedChirpDomain α L) 1 := fun t ht => by
    rw [he]
    exact (hg t ht).mem
  filter_upwards [hc.preimage_mem_nhds ((isOpen_seedChirpSegmentDomain
    (isOpen_outerSeedChirpDomain α L) 1).mem_nhds hmem)] with y hy
  refine outerSeedTrialOperator_eq_integral _ _ _ _ _ fun t ht => ?_
  rw [← he]
  exact hy t ht

/-- Proof of Lemma 6.2 on the outer interval: the outer operator of a trial field for two systems.
The parameters `α, α'`, the base jets and the trial jets differ by at most `η` in the derivatives
through order `m`. The denominators are bounded below on the two segments, the numerator by a
negative power of `Λ`. Then the coefficients have derivatives through order `m` at most `Λ ^ N` and
differ by at most `Λ ^ N * η`. The exponent depends only on `m, j, k`. The argument has the jets `q,
K`, for example constant ones. -/
theorem exists_outerSeedTrialOperator_pair (m j k : ℕ) : ∃ N : ℕ,
    ∀ {Λ η α α' L c : ℝ} {κ : E → ℝ} {p p' v v' : E → AcousticOuterFirstJet}
      {H H' : E → AcousticOuterSecondJet} {q : E → AcousticOuterFirstJet}
      {K : E → AcousticOuterSecondJet} {x : E},
    SeedTrialOpOuterScale m Λ η α α' L → SeedTrialOpJet m κ x (Λ ^ k) →
    SeedTrialOpOuterFirst m Λ η k p p' x →
    SeedTrialOpOuterFirst m Λ η k (fun y => c • v y) (fun y => c • v' y) x →
    (∀ i, SeedTrialOpPair m Λ η k (fun y => H y i) (fun y => H' y i) x) →
    (∀ t ∈ Icc (0 : ℝ) 1, SeedTrialOpOuterGap j Λ α L (κ x) (p x + t • (c • v x))) →
    (∀ t ∈ Icc (0 : ℝ) 1, SeedTrialOpOuterGap j Λ α' L (κ x) (p' x + t • (c • v' x))) →
    SeedTrialOpOuterTest m k Λ q K x →
    SeedTrialOpPair m Λ η N
      (fun y => outerSeedTrialOperator α L (κ y) c (p y) (v y) (q y) (H y) (K y))
      (fun y => outerSeedTrialOperator α' L (κ y) c (p' y) (v' y) (q y) (H' y) (K y)) x := by
  obtain ⟨N, hN⟩ := exists_seedTrialOp_outerPrincipal_pair (D := E)
    m j (k + (0 + k + 1) + 1)
  obtain ⟨M, hM⟩ := exists_seedTrialOp_outerVariation_pair (D := E × ℝ)
    m j (k + (0 + k + 1) + 1)
  refine ⟨N + M + 1, ?_⟩
  intro Λ η α α' L c κ p p' v v' H H' q K x s hκ hp hv hH hg hg' hK₀
  have h1 : (1 : ℝ) ≤ Λ := one_le_two.trans s.two_le
  have hle : k ≤ k + (0 + k + 1) + 1 := by omega
  have ht1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hK := hK₀.mono h1 hle
  have hκ' := hκ.mono (pow_le_pow_right₀ h1 hle)
  have hend : SeedTrialOpOuterData m j (k + (0 + k + 1) + 1) Λ η α α' L κ
      (fun y => p y + c • v y) (fun y => p' y + c • v' y) H H' x := by
    refine ⟨s, hκ', ?_, fun i => (hH i).mono h1 s.eta hle, ?_, ?_⟩
    · simpa only [one_smul] using hp.segment s (τ := fun _ => 1)
        (SeedTrialOpJet.const (by rw [abs_one])) hv
    · simpa only [one_smul] using hg 1 ht1
    · simpa only [one_smul] using hg' 1 ht1
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      SeedTrialOpOuterData m j (k + (0 + k + 1) + 1) Λ η α α' L (fun z : E × ℝ => κ z.1)
        (fun z => p z.1 + z.2 • (c • v z.1)) (fun z => p' z.1 + z.2 • (c • v' z.1))
        (fun z => H z.1) (fun z => H' z.1) (x, t) :=
    ⟨s, hκ'.fst t, (hp.fst t).segment s
      (SeedTrialOpJet.snd (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)) (hv.fst t),
      fun i => ((hH i).mono h1 s.eta hle).fst t, hg t ht, hg' t ht⟩
  exact (s.add (hN hend hK) (SeedTrialOpPair.average fun t ht => hM (hseg t ht) (hK.fst t))).congr
    (eventually_operator_eq hκ hp hv hg q K) (eventually_operator_eq hκ hp.symm hv.symm hg' q K)

/-- Proof of Lemma 6.2 on the outer interval: at `α = 0` and trial field zero the outer operator is
the linearization of the leading part of (3.6), `U_τ + (κ - 1 / R) U_κ + (R_κ / R²) U + Δ F / 2`,
where `U` is the variation of the slot `R` and the index `τ` is the slow time. -/
theorem outerSeedTrialOperator_zero_zero {L κ c : ℝ} (p q : AcousticOuterFirstJet)
    (H K : AcousticOuterSecondJet) (hp : p.1 ≠ 0) :
    outerSeedTrialOperator 0 L κ c p 0 q H K =
      K 1 + (κ - 1 / p.1) * K 0 + H 0 / p.1 ^ 2 * q.1 + (K 7 + K 9) / 2 := by
  have hN : acousticOuterNumerator 0 L κ p = 2 * p.1 := by
    simp [acousticOuterNumerator, ScaledAcousticJet.numerator, acousticOuterJet]
  have hw : acousticOuterSlope 0 p = 1 := by
    rw [acousticOuterSlope, ScaledAcousticJet.slope, zero_mul, add_zero]
  have hz : ∀ t ∈ Icc (0 : ℝ) 1, (κ, p + t • (c • (0 : AcousticOuterFirstJet))) ∈
      outerSeedChirpDomain 0 L := by
    intro t _
    rw [smul_zero, smul_zero, add_zero]
    refine ⟨by simp [chartDenom], ?_, hw.trans_ne one_ne_zero⟩
    change acousticOuterNumerator 0 L κ p ≠ 0
    rw [hN]
    exact mul_ne_zero two_ne_zero hp
  rw [outerSeedTrialOperator_eq_integral _ _ _ _ _ hz]
  simp only [smul_zero, add_zero, intervalIntegral.integral_const, sub_zero, one_smul,
    acousticOuterPrincipal_eq, seedTrialOpOuterVar_eq, numeratorκ_acousticOuterJet,
    numeratorA_acousticOuterJet, hN, zero_mul, mul_zero, seedTrialOpNumeratorVar,
    seedTrialOpNumeratorRadialVar, seedTrialOpNumeratorTimeVar, neg_zero, Pi.zero_apply,
    angularCoeff, chartDenom, hw]
  field_simp
  ring

end NLW
