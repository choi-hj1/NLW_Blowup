module

public import NLW.Radial.JoinedMiddleHarmonics

/-! # Phase test family for the joined wave test

Lemma 5.5, (5.31) and (5.40). This module combines the summable incident middle-harmonic estimates
of `JoinedMiddleHarmonics` with the phase sandwich construction of `JoinedWavePremise` to produce
the operator family `(A, D)` with its uniform norm bound `B₀`, strong phase derivative along the
torus drift, and pointwise self-adjointness, together with the modal chart orbit derivative lemma
matching `hA`, `hu`, `hs`, `hAb` in `joined_basic_B_of_principal_identification`.
-/

public section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace NLW

local notation "PlaneL2" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => PlaneL2 →L[ℂ] PlaneL2
local notation "e" => shellWaveEmbedding

/-- Lemma 5.5, (5.31) and (5.40): for a single incident direction, combine
`exists_joinedIncidentMiddleHarmonic_bounds` with `exists_joinedWaveIncidentSandwichFamily` to
obtain a continuous, uniformly bounded, pointwise self-adjoint phase test family `A` with strong
phase derivative `D` along the normalized incident torus drift. -/
theorem exists_joinedPhaseTest_single {N : ℕ} {Λ : ℝ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) :
    ∃ δ > (0 : ℝ), ∀ (lam : ℝ × ℝ → ℝ), ContDiff ℝ ∞ lam → HasCompactSupport lam →
      (∀ y, lam y ∈ Icc (0 : ℝ) 1) → ∀ (i : AngularIndex N) (x : Space)
        (z : Space → ProfilePoint) (χ J : Space → ℝ) (σ : ℝ),
        ContDiff ℝ ∞ z → ContDiff ℝ ∞ χ → HasCompactSupport χ →
        (∀ y ∈ tsupport χ, z y ∈ interior (profileDomain (1 - δ))) →
        (∀ ξ, J ξ ∈ Icc (0 : ℝ) 1) → (Complex.ofReal ∘ J).HasTemperateGrowth →
        let L := waveCancellationQuotient (angularRadial N Λ i)
          (angularWaveVector N Λ i).1 (angularWaveVector N Λ i).2 J
        L.HasTemperateGrowth → ∀ (d : ℝ), 0 ≤ d →
        (∀ ξ, ‖L ξ‖ ≤ d * sobolevWeight (-2) ξ) →
        let M := joinedIncidentMiddleHarmonic N Λ lam i z χ J σ
        let X := (SchwartzMap.fourierMultiplierCLM ℂ (waveMomentumSymbol x)).toLinearMap
        let Ω : ℝ × ℝ := (2 * Real.pi)⁻¹ • angularTime N
        ∃ (A D : C(OuterTorus, Op)) (B₀ : ℝ),
          0 ≤ B₀ ∧
          (∀ θ, ‖A θ‖ ≤ B₀) ∧
          (∀ θ, HasDerivAt (fun t => A (θ + outerPhaseShift Ω t)) (D θ) 0) ∧
          (∀ θ u v, ⟪A θ u, v⟫_ℂ = ⟪u, A θ v⟫_ℂ) ∧
          ∀ θ w, A θ (e w) = ∑' l : ℤ,
            ballTimeCharacter (l • angularLabel N i) θ • e ((X * M l * X) w) := by
  obtain ⟨δ, hδ, hmid⟩ := exists_joinedIncidentMiddleHarmonic_bounds hN hΛ
  refine ⟨δ, hδ, ?_⟩
  intro lam hlam hc hr i x z χ J σ hz hχ hcχ hs hJ hJt L hLt d hd hL M X Ω
  obtain ⟨b, hb, hsum, hsum', hMb, hstar⟩ :=
    hmid lam hlam hc hr i z χ J σ hz hχ hcχ hs hJ hJt hLt d hd hL
  obtain ⟨A, D, hAb, hA, hAs, hcore⟩ :=
    exists_joinedWaveIncidentSandwichFamily N i x M b hb hsum hsum' hMb hstar
  exact ⟨A, D, (2 * Real.pi * ‖x‖) ^ 2 * ∑' l, b l,
    mul_nonneg (sq_nonneg _) (tsum_nonneg hb), hAb, hA, hAs, hcore⟩

/-- Lemma 5.5, (5.31) and (5.40): finite-chart version of `exists_joinedPhaseTest_single`, producing
the phase test family `(A, D)` and a common bound `B₀ ≥ 0` in the exact shape of `hA`, `hs`, and
`hAb` in `joined_basic_B_of_principal_identification`. -/
theorem exists_joinedPhaseTest_family {ι : Type*} {N : ℕ} {Λ : ℝ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) :
    ∃ δ > (0 : ℝ), ∀ (I : Finset ι) (lam : ℝ × ℝ → ℝ),
      ContDiff ℝ ∞ lam → HasCompactSupport lam → (∀ y, lam y ∈ Icc (0 : ℝ) 1) →
      ∀ (idx : ι → AngularIndex N) (x : ι → Space) (z : ι → Space → ProfilePoint)
        (χ J : ι → Space → ℝ) (σ d : ι → ℝ),
        (∀ k ∈ I, ContDiff ℝ ∞ (z k)) →
        (∀ k ∈ I, ContDiff ℝ ∞ (χ k)) →
        (∀ k ∈ I, HasCompactSupport (χ k)) →
        (∀ k ∈ I, ∀ y ∈ tsupport (χ k), z k y ∈ interior (profileDomain (1 - δ))) →
        (∀ k ∈ I, ∀ ξ, J k ξ ∈ Icc (0 : ℝ) 1) →
        (∀ k ∈ I, (Complex.ofReal ∘ J k).HasTemperateGrowth) →
        (∀ k ∈ I, (waveCancellationQuotient (angularRadial N Λ (idx k))
          (angularWaveVector N Λ (idx k)).1 (angularWaveVector N Λ (idx k)).2
          (J k)).HasTemperateGrowth) →
        (∀ k ∈ I, 0 ≤ d k) →
        (∀ k ∈ I, ∀ ξ, ‖waveCancellationQuotient (angularRadial N Λ (idx k))
          (angularWaveVector N Λ (idx k)).1 (angularWaveVector N Λ (idx k)).2 (J k) ξ‖ ≤
          d k * sobolevWeight (-2) ξ) →
        let Ω : ℝ × ℝ := (2 * Real.pi)⁻¹ • angularTime N
        ∃ (A D : ι → C(OuterTorus, Op)) (B₀ : ℝ),
          0 ≤ B₀ ∧
          (∀ k ∈ I, ∀ θ, HasDerivAt (fun t => A k (θ + outerPhaseShift Ω t)) (D k θ) 0) ∧
          (∀ k ∈ I, ∀ θ u v, ⟪A k θ u, v⟫_ℂ = ⟪u, A k θ v⟫_ℂ) ∧
          (∀ θ, ∀ k ∈ I, ‖A k θ‖ ≤ B₀) ∧
          ∀ k ∈ I, ∀ θ w,
            let X := (SchwartzMap.fourierMultiplierCLM ℂ (waveMomentumSymbol (x k))).toLinearMap
            let M := joinedIncidentMiddleHarmonic N Λ lam (idx k) (z k) (χ k) (J k) (σ k)
            A k θ (e w) = ∑' l : ℤ,
              ballTimeCharacter (l • angularLabel N (idx k)) θ • e ((X * M l * X) w) := by
  obtain ⟨δ, hδ, hsingle⟩ := exists_joinedPhaseTest_single hN hΛ
  refine ⟨δ, hδ, ?_⟩
  intro I lam hlam hc hr idx x z χ J σ d hz hχ hcχ hs hJ hJt hLt hd hL Ω
  classical
  have hex (k : ι) : ∃ (Ak Dk : C(OuterTorus, Op)) (Bk : ℝ),
      k ∈ I →
        0 ≤ Bk ∧
        (∀ θ, ‖Ak θ‖ ≤ Bk) ∧
        (∀ θ, HasDerivAt (fun t => Ak (θ + outerPhaseShift Ω t)) (Dk θ) 0) ∧
        (∀ θ u v, ⟪Ak θ u, v⟫_ℂ = ⟪u, Ak θ v⟫_ℂ) ∧
        ∀ θ w,
          let X := (SchwartzMap.fourierMultiplierCLM ℂ (waveMomentumSymbol (x k))).toLinearMap
          let M := joinedIncidentMiddleHarmonic N Λ lam (idx k) (z k) (χ k) (J k) (σ k)
          Ak θ (e w) = ∑' l : ℤ,
            ballTimeCharacter (l • angularLabel N (idx k)) θ • e ((X * M l * X) w) := by
    by_cases hk : k ∈ I
    · obtain ⟨Ak, Dk, Bk, hBk, hAb, hD, hstar, hcore⟩ :=
        hsingle lam hlam hc hr (idx k) (x k) (z k) (χ k) (J k) (σ k)
          (hz k hk) (hχ k hk) (hcχ k hk) (hs k hk) (hJ k hk) (hJt k hk)
          (hLt k hk) (d k) (hd k hk) (hL k hk)
      exact ⟨Ak, Dk, Bk, fun _ => ⟨hBk, hAb, hD, hstar, hcore⟩⟩
    · exact ⟨0, 0, 0, fun h => (hk h).elim⟩
  choose A D B hspec using hex
  let B₀ : ℝ := ∑ k ∈ I, B k
  refine ⟨A, D, B₀, Finset.sum_nonneg (fun k hk => (hspec k hk).1), ?_, ?_, ?_, ?_⟩
  · intro k hk θ
    exact (hspec k hk).2.2.1 θ
  · intro k hk θ u v
    exact (hspec k hk).2.2.2.1 θ u v
  · intro θ k hk
    exact ((hspec k hk).2.1 θ).trans
      (Finset.single_le_sum (fun j hj => (hspec j hj).1) hk)
  · intro k hk θ w
    exact (hspec k hk).2.2.2.2 θ w

/-- Lemma 5.5: applying a fixed continuous linear chart map to a continuous modal phase family
preserves the strong orbit derivative, supplying the `hu` hypothesis in
`joined_basic_B_of_principal_identification`. -/
theorem hasDerivAt_joinedPhaseTest_modalChart {a b S : ℝ}
    (B : Lp ℂ 2 (Measure.prod (physicalSphereArea S) (volume : Measure ℝ)) →L[ℂ] PlaneL2)
    (m : ℤ × ℤ) (Ω : ℝ × ℝ) (Y : C(UnitSphere, ℝ))
    (q : Lp ℂ 2 (shellIntervalMeasure a b)) (θ : OuterTorus) :
    let d : ℂ := Complex.I * ↑(2 * Real.pi * ((m.1 : ℝ) * Ω.1 + (m.2 : ℝ) * Ω.2))
    let u : C(OuterTorus, PlaneL2) :=
      ⟨fun φ => B (joinedWaveModalFamily (J := S) m Y q φ),
       B.continuous.comp (joinedWaveModalFamily (J := S) m Y q).continuous⟩
    let v : C(OuterTorus, PlaneL2) :=
      ⟨fun φ => B (joinedWaveModalFamily (J := S) m Y (d • q) φ),
       B.continuous.comp (joinedWaveModalFamily (J := S) m Y (d • q)).continuous⟩
    HasDerivAt (fun t => u (θ + outerPhaseShift Ω t)) (v θ) 0 := by
  intro d u v
  exact (B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_joinedWaveModalFamily (J := S) m Ω Y q θ)

/-- Proposition 5.7, (5.40), Lemma 5.5: combined phase test family with modal chart fields `(u, v)`,
delivering `0 ≤ B₀`, `hA`, `hu`, `hs`, and `hAb` together in the form consumed by
`joined_basic_B_of_principal_identification`. -/
theorem exists_joinedPhaseTest_family_with_modal {ι : Type*} {a b S : ℝ} {N : ℕ} {Λ : ℝ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) :
    ∃ δ > (0 : ℝ), ∀ (I : Finset ι) (lam : ℝ × ℝ → ℝ),
      ContDiff ℝ ∞ lam → HasCompactSupport lam → (∀ y, lam y ∈ Icc (0 : ℝ) 1) →
      ∀ (idx : ι → AngularIndex N) (x : ι → Space) (z : ι → Space → ProfilePoint)
        (χ J : ι → Space → ℝ) (σ d : ι → ℝ)
        (B : ι → Lp ℂ 2 (Measure.prod (physicalSphereArea S) (volume : Measure ℝ)) →L[ℂ] PlaneL2)
        (m : ι → ℤ × ℤ) (Y : ι → C(UnitSphere, ℝ))
        (q : ι → Lp ℂ 2 (shellIntervalMeasure a b)),
        (∀ k ∈ I, ContDiff ℝ ∞ (z k)) →
        (∀ k ∈ I, ContDiff ℝ ∞ (χ k)) →
        (∀ k ∈ I, HasCompactSupport (χ k)) →
        (∀ k ∈ I, ∀ y ∈ tsupport (χ k), z k y ∈ interior (profileDomain (1 - δ))) →
        (∀ k ∈ I, ∀ ξ, J k ξ ∈ Icc (0 : ℝ) 1) →
        (∀ k ∈ I, (Complex.ofReal ∘ J k).HasTemperateGrowth) →
        (∀ k ∈ I, (waveCancellationQuotient (angularRadial N Λ (idx k))
          (angularWaveVector N Λ (idx k)).1 (angularWaveVector N Λ (idx k)).2
          (J k)).HasTemperateGrowth) →
        (∀ k ∈ I, 0 ≤ d k) →
        (∀ k ∈ I, ∀ ξ, ‖waveCancellationQuotient (angularRadial N Λ (idx k))
          (angularWaveVector N Λ (idx k)).1 (angularWaveVector N Λ (idx k)).2 (J k) ξ‖ ≤
          d k * sobolevWeight (-2) ξ) →
        let Ω : ℝ × ℝ := (2 * Real.pi)⁻¹ • angularTime N
        ∃ (A D : ι → C(OuterTorus, Op)) (u v : ι → C(OuterTorus, PlaneL2)) (B₀ : ℝ),
          0 ≤ B₀ ∧
          (∀ k ∈ I, ∀ θ, HasDerivAt (fun t => A k (θ + outerPhaseShift Ω t)) (D k θ) 0) ∧
          (∀ k ∈ I, ∀ θ, HasDerivAt (fun t => u k (θ + outerPhaseShift Ω t)) (v k θ) 0) ∧
          (∀ k ∈ I, ∀ θ w₁ w₂, ⟪A k θ w₁, w₂⟫_ℂ = ⟪w₁, A k θ w₂⟫_ℂ) ∧
          (∀ θ, ∀ k ∈ I, ‖A k θ‖ ≤ B₀) ∧
          ∀ k ∈ I, ∀ θ w,
            let X := (SchwartzMap.fourierMultiplierCLM ℂ (waveMomentumSymbol (x k))).toLinearMap
            let M := joinedIncidentMiddleHarmonic N Λ lam (idx k) (z k) (χ k) (J k) (σ k)
            A k θ (e w) = ∑' l : ℤ,
              ballTimeCharacter (l • angularLabel N (idx k)) θ • e ((X * M l * X) w) := by
  obtain ⟨δ, hδ, hfam⟩ := exists_joinedPhaseTest_family (ι := ι) hN hΛ
  refine ⟨δ, hδ, ?_⟩
  intro I lam hlam hc hr idx x z χ J σ d B m Y q hz hχ hcχ hs hJ hJt hLt hd hL Ω
  obtain ⟨A, D, B₀, hB₀, hA, hAs, hAb, hcore⟩ :=
    hfam I lam hlam hc hr idx x z χ J σ d hz hχ hcχ hs hJ hJt hLt hd hL
  let u : ι → C(OuterTorus, PlaneL2) := fun k =>
    ⟨fun φ => B k (joinedWaveModalFamily (J := S) (m k) (Y k) (q k) φ),
     (B k).continuous.comp (joinedWaveModalFamily (J := S) (m k) (Y k) (q k)).continuous⟩
  let v : ι → C(OuterTorus, PlaneL2) := fun k =>
    let freq : ℂ := Complex.I * ↑(2 * Real.pi * (((m k).1 : ℝ) * Ω.1 + ((m k).2 : ℝ) * Ω.2))
    ⟨fun φ => B k (joinedWaveModalFamily (J := S) (m k) (Y k) (freq • q k) φ),
     (B k).continuous.comp (joinedWaveModalFamily (J := S) (m k) (Y k) (freq • q k)).continuous⟩
  exact ⟨A, D, u, v, B₀, hB₀, hA,
    fun k _ θ => hasDerivAt_joinedPhaseTest_modalChart (B k) (m k) Ω (Y k) (q k) θ,
    hAs, hAb, hcore⟩

end NLW
