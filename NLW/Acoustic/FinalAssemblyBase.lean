module

public import NLW.Acoustic.FinalAssemblyFamily
public import NLW.Acoustic.RayPhasePassageNear
public import NLW.Acoustic.FinalAssemblyParams
public import NLW.Acoustic.OuterDampingLaterComparison
import NLW.Acoustic.BaseFamilySeedCoreBudget
import NLW.Acoustic.RayPhasePassageFamily
import all NLW.Acoustic.OddExponentParameter
import NLW.Radial.CutScale
import NLW.Radial.HyperboloidCartesian
import NLW.Radial.HyperboloidReference
import NLW.Radial.ScaleLimit
import NLW.Scalar.RoundedExponentPowerBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The base family for the normalized radial background

Section 3.2, (2.5), Proposition 6.1 and Corollary 6.4. The base family of Input 1 of
`GraphJoinFourInputs` for a given normalized radial background, with all its properties
`FinalAssemblyFamily`. The radial background is a variable here, since the other hypotheses of the
final assembly refer to it.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Cover" => Angles × ℝ × Space
local notation "Phys" => ℝ × Angles × Space
local notation "Torus[" L₁ "," L₂ "]" => (AddCircle L₁ × AddCircle L₂)

universe u₁ u₂

/-- The undamped outer profile of a family is, at unit directions, a graph with the property `Φ`, and
the outer profiles converge to it with two derivatives for `-1 / 4 ≤ κ ≤ K`. This is a definition,
not an assertion. -/
@[expose] def FinalAssemblyPassage (Φ : (Phys → ℝ) → Prop) (K cap : ℝ) (Gc : ℝ → Cover → ℝ) : Prop :=
  ∃ graph : Phys → ℝ, Φ graph ∧ ContDiff ℝ 2 graph ∧ AcousticPhysicalPeriodic graph ∧
    (∀ θ : Angles, ∀ κ ∈ Ico (-(1 / 4 : ℝ)) (2 * K), ∀ y : UnitSphere,
      Gc 0 (θ, κ, (y : Space)) = graph (κ, θ, (y : Space))) ∧
    ∀ τ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Icc 0 (min δ₀ cap),
      RayPhaseNear K τ (Gc δ) fun q ↦ graph (q.2.1, q.1, q.2.2)

/-- The hypothesis on the comparison functions of Section 6.3 for an exact undamped seed `S`: there
are comparison data `T`, and the graph of every exact undamped outer solution which continues `S`
and is close to the comparison functions of `T` has the property `Φ`. This is a definition, not an
assertion. -/
@[expose] def FinalAssemblyComparison {n : ℕ} (pole : Fin n → UnitSphere) (η : Fin n → Space → UnitSphere)
    (n₁ q N₁ N₂ N₃ : ℕ) (C₁ C₂ μ₁ μ₂ M₁ R₀ R₁ Hg ε α L K low c₀ C₀ A : ℝ) (Ω : Angles)
    (Φ : (Phys → ℝ) → Prop) (S : Cover → ℝ) : Prop :=
  ∃ T : DampingLaterComparisonData pole η n₁ q N₁ N₂ N₃ C₁ C₂ μ₁ μ₂ M₁ R₀ R₁ Hg ε α L K low c₀ C₀ A Ω S,
    ∀ (D ς : ℝ) (v : OuterDampingUndamped (2 * (n₁ - 1)) ε α L T.J 1 D Ω),
      OuterDampingContinues v K T.low₁ c₀ C₀ A ς S → T.toDampingComparisonData.Close v.graph → Φ v.graph

/-- Section 3.2, (2.5), Proposition 6.1 and Corollary 6.4: the base family from the solver of
Section 6.1 and from exact undamped outer solutions with a later start, for every normalized radial
background `g`. The constants and the orders `dampingCoreOrder ≤ k ≤ k'` are fixed first; `ε` is
small and `p` is a rounded odd exponent; then `g`, the spaces, the solver, `low`, `Ω` and the
approximation `P` are given. Assumed are: the estimates `SeedCoreEstimatesOrder` on the smooth core;
the lower bound `c / max 1 κ` of the radial derivative and the bound `T / ε ^ N` of the first jet of
the approximate seed for `low < κ < 3K/2`; for the readout `rd`, the residual slots of Section 6.1;
and, for the exact seed of every fixed point of the undamped contraction in the trial ball, an
undamped outer solution which continues it above some height `low₁ ≥ low`, with a later graph for
the start of the damped evolution, and whose graph has a given property `Φ`. The conclusion is the
limit in `C⁴⁸`, the base inputs with one margin, `FinalAssemblyFamily`, and `FinalAssemblyPassage`:
the undamped outer profile is a graph with the property `Φ`. -/
theorem eventually_finalAssembly_family_of_undamped {ℓ B Bo c T c₀ C₀ A : ℝ} (N : ℕ) {k k' : ℕ}
    (hk : dampingCoreOrder ≤ k) (hkk : k ≤ k')
    (hℓ : 0 < ℓ) (hB : 0 ≤ B) (hBo : 0 ≤ Bo) (hc : 0 < c) (hT : 0 ≤ T)
    (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p →
      |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      let α : ℝ := 2 / ((p : ℝ) - 1)
      let L := ε ^ 2 * ℓ
      let K := radialCut ε
      let R := fullConeSimilarityRadius α L
      ∀ g : ℝ → ℝ, FinalAssemblyRadial α L K g →
        ∀ {S I Lo M G Gm Q V : Type*} [Fintype S] {X E : S → Type*}
          [∀ i, MeasurableSpace (X i)] [∀ i, NormedAddCommGroup (E i)]
          [∀ i, InnerProductSpace ℝ (E i)] {μ : (i : S) → Measure (X i)}
          {ν : I → (i : S) → Measure (X i)}
          [NormedAddCommGroup Lo] [NormedSpace ℝ Lo] [NormedAddCommGroup M]
          [InnerProductSpace ℝ M] [NormedAddCommGroup G] [NormedSpace ℝ G]
          [NormedAddCommGroup Gm] [NormedSpace ℝ Gm] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
          [AddCommGroup V] [Module ℝ V] [∀ i, CompleteSpace (E i)] [CompleteSpace Lo]
          [CompleteSpace M] (jet : V →ₗ[ℝ] SeedJoinedSlots E μ)
          (f : SeedCoreSolver E μ ν (joinedHigherSource jet) Lo M G Gm Q)
          (low ρ : ℝ) (Ω : Angles) (P : Cover → ℝ)
          (val : V →ₗ[ℝ] (Torus[1,1] × Space → ℝ)),
          0 < low → low < K / 2 → Real.sinh (radialXi α L low) < ρ →
          SeedCoreEstimatesOrder k' jet f α L K ε low ρ B Bo Ω P val →
          (∀ θ : Angles, ∀ κ ∈ Ioo low (3 / 2 * K), ∀ (y : UnitSphere)
            (e : OrthonormalBasis (Fin 3) ℝ Space), e 0 = (y : Space) →
            let q := acousticOuterFirst (scaledAcousticGraphJet (nullSphereRadius (α * L))
              (seedShellBase K ε Ω (seedRadialPotential α L g) P θ) 0 κ y e)
            c / max 1 κ ≤ q.1 ∧ ‖q‖ ≤ T / ε ^ N) →
          ∀ {J : Type u₁} (Y : J → Type u₂) [∀ j, TopologicalSpace (Y j)]
            [∀ j, MeasurableSpace (Y j)] [∀ j, OpensMeasurableSpace (Y j)]
            (m : (j : J) → Measure (Y j)) [∀ j, (m j).IsOpenPosMeasure] (Φ : (Phys → ℝ) → Prop),
          ∃ rd : M →ₗ[ℝ] (Torus[1,1] × Space → ℝ),
            (∀ v, ∀ z : Slow, ‖z.2‖ ≤ Real.sinh (radialXi α L low) →
              graphTrialSeedLift (rd (f.mid (jet v))) z = graphTrialSeedLift (val v) z) ∧
            (∀ u, ContDiff ℝ k' (graphTrialSeedLift (rd u))) ∧
            (∃ C : ℝ, ∀ u, ∀ i ≤ 2, ∀ z : Slow,
              ‖iteratedFDeriv ℝ i (graphTrialSeedLift (rd u)) z‖ ≤ C * ‖u‖) ∧
            (SeedCoreResidualSlots f jet rd α L K ε low Ω g P Y m →
              (∀ u₀ ∈ f.ball, f.operator 0 u₀ u₀ = f.inject f.source →
                let S₀ := dampingSeed α L K ε (seedRadialPotential α L g) P
                  (graphTrialSeedLift (rd (f.mid u₀)))
                DampingSeedExact ε α L K low Ω k' S₀ →
                ∃ (low₁ J' a D ς a₁ s₂ level : ℝ) (v : OuterDampingUndamped k ε α L J' a D Ω),
                  low ≤ low₁ ∧ low₁ < K ∧ OuterDampingContinues v K low₁ c₀ C₀ A ς S₀ ∧
                    OuterDampingLaterStart v low₁ a₁ s₂ level ∧ Φ v.graph) →
              ∃ (cap : ℝ) (fb : ℝ → Slow → ℝ) (Gc : ℝ → Cover → ℝ), 1 < R ∧
                GraphJoinBaseFamilyC48Limit (ε⁻¹ • Ω) (conditionalBlowupRadius R)
                  (seedDampingBase α L K ε g fb Gc) ∧
                (∃ η > (0 : ℝ), ∃ δ₂ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₂,
                  GraphJoinBaseInputs p (ε⁻¹ • Ω) 1 1 δ R η
                    (seedDampingBase α L K ε g fb Gc δ)) ∧
                FinalAssemblyFamily ε α L K low c₀ C₀ A cap Ω g P fb Gc (dampingTrialFields f rd)
                  (finalAssemblyFixedFields f rd) ∧ FinalAssemblyPassage Φ K cap Gc) := by
  have he : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hBlim : Tendsto (fun ε : ℝ ↦ ε * B) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using he.mul_const B
  filter_upwards [self_mem_nhdsWithin, eventually_three_lt_radial_scale hℓ,
    eventually_roundedOddExponent_le_pow_div_hundred hℓ 2,
    nhdsWithin_le_nhds (Iio_mem_nhds (one_pos : (0 : ℝ) < 1)),
    tendsto_radialCut_atTop.eventually_ge_atTop 1,
    (tendsto_sq_mul_radialCut_zero ℓ).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hBlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3)),
    (tendsto_orderedInputs_outerReserve C₀ A).eventually (Iio_mem_nhds hc₀),
    eventually_seedCore_segment_budget N hℓ hc hT hBo]
    with ε hε hlarge hpow hε₁ hK₁ hLK hεB hres hsegment
  intro p hp hround α L K R g hrad
  have hε' : 0 < ε := hε
  have hε₁' : ε < 1 := hε₁
  have hK₁' : 1 ≤ K := hK₁
  have hround' := hround
  unfold oddExponentParameter at hround'
  have hp5 : (5 : ℝ) < p := by linarith only [(abs_le.mp hround').1, hlarge]
  have hα : 0 < α := div_pos two_pos (by linarith only [hp5])
  have hαsq : α ≤ ε ^ 2 := (hpow p hp hround).trans
    (div_le_self (sq_nonneg ε) (by norm_num))
  have hα₁ : α < 1 := hαsq.trans_lt (pow_lt_one₀ hε'.le hε₁' two_ne_zero)
  have hL : 0 < L := mul_pos (pow_pos hε' 2) hℓ
  have hK : 0 < K := radialCut_pos hε'
  have hLK' : L * K < 1 / 2 := hLK
  have hscale : α * L * K ≤ 1 / 2 := by
    rw [mul_assoc]
    exact (mul_le_of_le_one_left (mul_pos hL hK).le hα₁.le).trans hLK'.le
  have hαL : α * L < 1 := by
    have h := le_mul_of_one_le_right (mul_pos hα hL).le hK₁'
    linarith only [h, hscale]
  have hεB' : ε * B < 1 / 3 := hεB
  have hbudget : α * ε * B ≤ 1 := by
    rw [mul_assoc]
    exact (mul_le_of_le_one_left (mul_nonneg hε'.le hB) hα₁.le).trans
      (hεB'.le.trans (by norm_num))
  have houter : α * (K * C₀ ^ 2 + 4 * A ^ 2) ≤ c₀ / max 1 K := by
    rw [max_eq_right hK₁', le_div_iff₀ hK]
    have hnn : 0 ≤ (K * C₀ ^ 2 + 4 * A ^ 2) * K := by positivity
    have hres' : (ε * K) ^ 2 * C₀ ^ 2 + ε * (ε * K) * (4 * A ^ 2) < c₀ := hres
    calc α * (K * C₀ ^ 2 + 4 * A ^ 2) * K
        = α * ((K * C₀ ^ 2 + 4 * A ^ 2) * K) := by ring
      _ ≤ ε ^ 2 * ((K * C₀ ^ 2 + 4 * A ^ 2) * K) := mul_le_mul_of_nonneg_right hαsq hnn
      _ = (ε * K) ^ 2 * C₀ ^ 2 + ε * (ε * K) * (4 * A ^ 2) := by ring
      _ ≤ c₀ := hres'.le
  have hg := hrad.smooth
  have hge := hrad.even
  have hslope : ∀ t ≥ 0, α ≤ 1 - deriv g t ^ 2 :=
    fun t ht ↦ radial_slope_gap hα hα₁ (by
      have h := hrad.slope.odd 0
      rw [neg_zero] at h
      linarith only [h]) hrad.range ht
  have hgap := hyperboloidReferenceHeight_spacelike (hg.of_le (by simp)) hge hslope
  intro S I Lo M G Gm Q V _ X E _ _ _ μ ν _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ jet f low ρ Ω P val
    hlow hlow' hρ hcore hjet J Y _ _ _ m _ Φ
  have hR := one_lt_fullConeSimilarityRadius hα hL hαL
  obtain ⟨htime, hspace⟩ := hsegment p hp hround
  obtain ⟨rd, hval, hreg, hrdb, hin⟩ := hcore.exists_rayPhasePassage_family (c₀ := c₀) (C₀ := C₀)
    (A := A) hk hkk
    ⟨fun κ ↦ c / max 1 κ, fun _ ↦ T / ε ^ N, T / ε ^ N, T / ε ^ N, htime, fun κ hκ ↦
      ⟨hspace κ ⟨hlow.trans hκ.1, hκ.2⟩, fun θ y e hy ↦ by
        obtain ⟨h1, h2⟩ := hjet θ κ hκ y e hy
        have n2 := (norm_snd_le _).trans h2
        have n3 := (norm_snd_le _).trans n2
        exact ⟨h1, (norm_fst_le _).trans h2, (norm_fst_le _).trans n2, (norm_fst_le _).trans n3,
          (norm_snd_le _).trans n3⟩⟩⟩
    hα hL hαL hK hscale hε' hB hεB'.le hbudget hc₀ hC₀ (one_lt_conditionalBlowupRadius hR)
    (conditionalBlowupRadius_lt hR) hlow hlow' hρ hg hge hgap Y m Φ
  refine ⟨rd, hval, hreg, hrdb, fun slots hout ↦ ?_⟩
  obtain ⟨cap, fb, Gc, F, hF, hdata, graph, hΦ, hsm, hper, hz, hnear⟩ := hin slots hout
  have hk₂ : 2 ≤ k := le_trans (by unfold dampingCoreOrder trialWaveBallOrder; omega) hk
  obtain ⟨hlim, η, hη, hbase⟩ := hF.familyInputs (p := p) rfl hεB'.le hbudget houter hg hge
    (fun κ _ ang ↦ seedRadialPotential_match hα hge κ ang)
    (hyperboloidReferenceHeight_interior_premises hg hge hslope)
  exact ⟨cap, fb, Gc, hR, hlim, ⟨η, hη, cap, hF.cap_pos, hbase⟩, hdata, graph, hΦ,
    hsm.of_le (by exact_mod_cast hk₂), hper, hz, hnear⟩

/-- Section 3.2, (2.5), Proposition 6.1 and Corollary 6.4: the base family from the solver of
Section 6.1 and the comparisons of Section 6.3, for every normalized radial background `g`. The net
of caps, the order `n₁` with `2 (n₁ - 1) ≥ dampingCoreOrder`, an order `k' ≥ 4 n₁ + 20`, the
constants of the comparisons and of the bounds are fixed first. Then there are exponents `N₁`, `N₂`
of the residuals of the comparisons and `N₃` of the initial differences for all small `ε` and every
rounded odd exponent. The hypotheses are those of `eventually_finalAssembly_family_of_undamped`,
with `FinalAssemblyComparison` for the seed of every fixed point of the undamped contraction in
place of the undamped outer solutions. -/
theorem eventually_finalAssembly_family_of_comparison {n : ℕ} {pole : Fin n → UnitSphere}
    {η : Fin n → Space → UnitSphere} (hnet : OuterExactNet pole η) {n₁ : ℕ} (hn₁ : 12 ≤ n₁)
    (hk : dampingCoreOrder ≤ 2 * (n₁ - 1)) {k' : ℕ} (hkk : 4 * n₁ + 20 ≤ k')
    {C₁ C₂ μ₁ μ₂ M₁ R₀ R₁ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hR₀ : 1 ≤ R₀) (hR₁ : R₀ < R₁) {q : ℕ} (hq : 1 ≤ q)
    {Hg ω₀ : ℝ} (hHg : 0 ≤ Hg) (hω : 0 ≤ ω₀)
    {ℓ B Bo c T c₀ C₀ A : ℝ} (N : ℕ)
    (hℓ : 0 < ℓ) (hB : 0 ≤ B) (hBo : 0 ≤ Bo) (hc : 0 < c) (hT : 0 ≤ T)
    (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀) :
    ∃ N₁ N₂ N₃ : ℕ, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p →
      |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      let α : ℝ := 2 / ((p : ℝ) - 1)
      let L := ε ^ 2 * ℓ
      let K := radialCut ε
      let R := fullConeSimilarityRadius α L
      ∀ g : ℝ → ℝ, FinalAssemblyRadial α L K g →
        ∀ {S I Lo M G Gm Q V : Type*} [Fintype S] {X E : S → Type*}
          [∀ i, MeasurableSpace (X i)] [∀ i, NormedAddCommGroup (E i)]
          [∀ i, InnerProductSpace ℝ (E i)] {μ : (i : S) → Measure (X i)}
          {ν : I → (i : S) → Measure (X i)}
          [NormedAddCommGroup Lo] [NormedSpace ℝ Lo] [NormedAddCommGroup M]
          [InnerProductSpace ℝ M] [NormedAddCommGroup G] [NormedSpace ℝ G]
          [NormedAddCommGroup Gm] [NormedSpace ℝ Gm] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
          [AddCommGroup V] [Module ℝ V] [∀ i, CompleteSpace (E i)] [CompleteSpace Lo]
          [CompleteSpace M] (jet : V →ₗ[ℝ] SeedJoinedSlots E μ)
          (f : SeedCoreSolver E μ ν (joinedHigherSource jet) Lo M G Gm Q)
          (low ρ : ℝ) (Ω : Angles) (P : Cover → ℝ)
          (val : V →ₗ[ℝ] (Torus[1,1] × Space → ℝ)),
          |Ω.1| ≤ ω₀ → |Ω.2| ≤ ω₀ → 0 < low → low < K / 2 → Real.sinh (radialXi α L low) < ρ →
          SeedCoreEstimatesOrder k' jet f α L K ε low ρ B Bo Ω P val →
          (∀ θ : Angles, ∀ κ ∈ Ioo low (3 / 2 * K), ∀ (y : UnitSphere)
            (e : OrthonormalBasis (Fin 3) ℝ Space), e 0 = (y : Space) →
            let q := acousticOuterFirst (scaledAcousticGraphJet (nullSphereRadius (α * L))
              (seedShellBase K ε Ω (seedRadialPotential α L g) P θ) 0 κ y e)
            c / max 1 κ ≤ q.1 ∧ ‖q‖ ≤ T / ε ^ N) →
          ∀ {J : Type u₁} (Y : J → Type u₂) [∀ j, TopologicalSpace (Y j)]
            [∀ j, MeasurableSpace (Y j)] [∀ j, OpensMeasurableSpace (Y j)]
            (m : (j : J) → Measure (Y j)) [∀ j, (m j).IsOpenPosMeasure] (Φ : (Phys → ℝ) → Prop),
          ∃ rd : M →ₗ[ℝ] (Torus[1,1] × Space → ℝ),
            (∀ v, ∀ z : Slow, ‖z.2‖ ≤ Real.sinh (radialXi α L low) →
              graphTrialSeedLift (rd (f.mid (jet v))) z = graphTrialSeedLift (val v) z) ∧
            (∀ u, ContDiff ℝ k' (graphTrialSeedLift (rd u))) ∧
            (∃ C : ℝ, ∀ u, ∀ i ≤ 2, ∀ z : Slow,
              ‖iteratedFDeriv ℝ i (graphTrialSeedLift (rd u)) z‖ ≤ C * ‖u‖) ∧
            (SeedCoreResidualSlots f jet rd α L K ε low Ω g P Y m →
              (∀ u₀ ∈ f.ball, f.operator 0 u₀ u₀ = f.inject f.source →
                FinalAssemblyComparison pole η n₁ q N₁ N₂ N₃ C₁ C₂ μ₁ μ₂ M₁ R₀ R₁ Hg ε α
                  L K low c₀ C₀ A Ω Φ (dampingSeed α L K ε (seedRadialPotential α L g) P
                    (graphTrialSeedLift (rd (f.mid u₀))))) →
              ∃ (cap : ℝ) (fb : ℝ → Slow → ℝ) (Gc : ℝ → Cover → ℝ), 1 < R ∧
                GraphJoinBaseFamilyC48Limit (ε⁻¹ • Ω) (conditionalBlowupRadius R)
                  (seedDampingBase α L K ε g fb Gc) ∧
                (∃ η > (0 : ℝ), ∃ δ₂ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₂,
                  GraphJoinBaseInputs p (ε⁻¹ • Ω) 1 1 δ R η
                    (seedDampingBase α L K ε g fb Gc δ)) ∧
                FinalAssemblyFamily ε α L K low c₀ C₀ A cap Ω g P fb Gc (dampingTrialFields f rd)
                  (finalAssemblyFixedFields f rd) ∧ FinalAssemblyPassage Φ K cap Gc) := by
  obtain ⟨N₁, N₂, N₃, hcmp⟩ := eventually_exists_laterStart_of_data hnet hn₁ hC₁ hC₂ hμ₁ hμ₂
    hℓ M₁ hR₀ hR₁ hq hHg hω
  refine ⟨N₁, N₂, N₃, ?_⟩
  filter_upwards [eventually_finalAssembly_family_of_undamped (A := A) N hk
    (by omega : 2 * (n₁ - 1) ≤ k') hℓ hB hBo hc hT hc₀ hC₀, hcmp,
    eventually_roundedOddExponent_le_pow_div_hundred hℓ 0, eventually_three_lt_radial_scale hℓ]
    with ε hmain hcmp hsmall hlarge
  intro p hp hround α L K R g hrad
  have hround' := hround
  unfold oddExponentParameter at hround'
  have hp5 : (5 : ℝ) < p := by linarith only [(abs_le.mp hround').1, hlarge]
  have hα : 0 < 2 / ((p : ℝ) - 1) := div_pos two_pos (by linarith only [hp5])
  have hα₁ : 2 / ((p : ℝ) - 1) ≤ 1 := (hsmall p hp hround).trans (by norm_num)
  intro S I Lo M G Gm Q V _ X E _ _ _ μ ν _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ jet f low ρ Ω P val
    hΩ₁ hΩ₂ hlow hlow' hρ hcore hjet J Y _ _ _ m _ Φ
  obtain ⟨rd, hval, hreg, hrdb, hin⟩ := hmain p hp hround g hrad jet f low ρ Ω P val hlow hlow' hρ hcore hjet Y m Φ
  refine ⟨rd, hval, hreg, hrdb, fun slots hout ↦ hin slots fun u₀ hu₀ hfix hexact ↦ ?_⟩
  obtain ⟨T', hΦ⟩ := hout u₀ hu₀ hfix
  obtain ⟨D, ς, a₁, s₂, v, h₁, h₂, hv, hl, hclose⟩ :=
    hcmp p hp hround hα hα₁ hΩ₁ hΩ₂ (hexact.mono hkk) T'
  have hK : 0 < K := by linarith only [hlow, hlow']
  exact ⟨T'.low₁, T'.J, 1, D, ς, a₁, s₂, T'.level, v, h₁.le, by linarith only [h₂, hK], hv, hl,
    hΦ D ς v hv hclose⟩

end NLW
