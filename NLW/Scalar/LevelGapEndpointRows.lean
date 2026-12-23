module

public import NLW.Scalar.LevelGapEndpointAnnular

import Mathlib.Algebra.Order.Star.Real

/-! # Endpoint gap data and Weyl blocks for the integrated annular bound

Section 9.2 (scalar level gap), Lemma 9.4, last step of the integrated annular bound `hann`. The
theorems below take, at each level, as hypotheses (not as output of
`GraphJoinPlateauPhysicalEstimates`) a smooth `π`-periodic symmetric matrix `S` whose annular energy
matrix is positive definite on `|k - n| ≤ 2 w`. Doubling `S` gives the quantitative frozen gap used
by `integral_endpoint_gap_annular_square_le_of_row_costs` (no compactness is needed: positive
semidefiniteness of the energy matrix already gives the factor two after the normalization `P = 2 •
S`). The three localized profiles of `P` are smooth, and the five operator blocks are produced by
`exists_levelGapPhysicalWeylBlocks`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform InnerProductSpace Matrix Matrix.Norms.Elementwise SchwartzMap

namespace NLW

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "κ" => (2 * Real.pi)

/-- The annular energy matrix in the angle direction, written with the
explicit Hill generator. -/
theorem annularEnergyMatrix_levelGap_eq_endpointRows {V : ℝ → ℝ} {S : ℝ → Mat}
    (hS : ContDiff ℝ ∞ S) (k θ : ℝ) :
    annularEnergyMatrix (S ∘ Prod.snd) (levelGapGenerator V) (0, 1) (k, θ) =
      deriv S θ + (annularHillGenerator k (V θ))ᵀ * S θ +
        S θ * annularHillGenerator k (V θ) - 1 := by
  have hd := (hS.differentiable (by simp) θ).hasFDerivAt.comp (k, θ)
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  change HasFDerivAt (S ∘ Prod.snd) _ (k, θ) at hd
  have hf : fderiv ℝ (S ∘ (Prod.snd : ℝ × ℝ → ℝ)) (k, θ) (0, 1) = deriv S θ := by
    rw [hd.fderiv]
    rfl
  simp only [annularEnergyMatrix, hf, levelGapGenerator, Function.comp_apply]

/-- The doubled endpoint matrix has the doubled derivative. -/
theorem deriv_two_smul_endpointRows {S : ℝ → Mat} (hS : ContDiff ℝ ∞ S) (θ : ℝ) :
    deriv (fun t ↦ (2 : ℝ) • S t) θ = (2 : ℝ) • deriv S θ :=
  ((hS.differentiable (by simp) θ).hasDerivAt.const_smul (2 : ℝ)).deriv

/-- Doubling: the Lyapunov expression of `2 • S` is twice the energy matrix
of `S` plus twice the identity. -/
theorem levelGap_two_smul_lyapunov_eq_endpointRows {V : ℝ → ℝ} {S : ℝ → Mat}
    (hS : ContDiff ℝ ∞ S) (k θ : ℝ) :
    let G := annularHillGenerator k (V θ)
    deriv (fun t ↦ (2 : ℝ) • S t) θ + Gᵀ * ((2 : ℝ) • S θ) + ((2 : ℝ) • S θ) * G =
      (2 : ℝ) • (annularEnergyMatrix (S ∘ Prod.snd) (levelGapGenerator V) (0, 1) (k, θ) + 1) := by
  intro G
  rw [annularEnergyMatrix_levelGap_eq_endpointRows hS, sub_add_cancel,
    deriv_two_smul_endpointRows hS, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_add]

/-- The annular energy matrix of `2 • S` is positive definite wherever that of
`S` is. -/
theorem posDef_two_smul_annularEnergy_endpointRows {V : ℝ → ℝ} {S : ℝ → Mat}
    (hS : ContDiff ℝ ∞ S) {k θ : ℝ}
    (hpos : (annularEnergyMatrix (S ∘ Prod.snd) (levelGapGenerator V) (0, 1) (k, θ)).PosDef) :
    (annularEnergyMatrix ((fun t ↦ (2 : ℝ) • S t) ∘ Prod.snd) (levelGapGenerator V) (0, 1)
      (k, θ)).PosDef := by
  have h2 : ContDiff ℝ ∞ (fun t ↦ (2 : ℝ) • S t) := hS.const_smul (2 : ℝ)
  have he : annularEnergyMatrix ((fun t ↦ (2 : ℝ) • S t) ∘ Prod.snd) (levelGapGenerator V)
      (0, 1) (k, θ) =
      (2 : ℝ) • annularEnergyMatrix (S ∘ Prod.snd) (levelGapGenerator V) (0, 1) (k, θ) + 1 := by
    have hl := levelGap_two_smul_lyapunov_eq_endpointRows (V := V) hS k θ
    rw [annularEnergyMatrix_levelGap_eq_endpointRows h2, hl, smul_add, two_smul ℝ (1 : Mat)]
    abel
  rw [he]
  exact (hpos.smul two_pos).add_posSemidef Matrix.PosSemidef.one

/-- Section 9.2, Lemma 9.4: the quantitative frozen gap for the doubled endpoint matrix. Positive
definiteness of the energy matrix of `S` gives `2 ‖x‖² ≤ x ⬝ (P' + Gᵀ P + P G) x` for `P = 2 • S`.
-/
theorem levelGap_frozen_gap_two_smul_endpointRows {V : ℝ → ℝ} {S : ℝ → Mat}
    (hS : ContDiff ℝ ∞ S) {k θ : ℝ}
    (hpos : (annularEnergyMatrix (S ∘ Prod.snd) (levelGapGenerator V) (0, 1) (k, θ)).PosDef)
    (x : Fin 2 → ℝ) :
    let G := annularHillGenerator k (V θ)
    2 * ‖WithLp.toLp 2 x‖ ^ 2 ≤ x ⬝ᵥ ((deriv (fun t ↦ (2 : ℝ) • S t) θ +
      Gᵀ * ((2 : ℝ) • S θ) + ((2 : ℝ) • S θ) * G) *ᵥ x) := by
  intro G
  rw [levelGap_two_smul_lyapunov_eq_endpointRows hS k θ, Matrix.smul_mulVec,
    dotProduct_smul, Matrix.add_mulVec, dotProduct_add, Matrix.one_mulVec, smul_eq_mul]
  have h0 := hpos.posSemidef.dotProduct_mulVec_nonneg x
  rw [star_trivial] at h0
  have hn : ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, sq]
  rw [hn]
  linarith

/-- The localized profiles of the doubled endpoint matrix are smooth, for the
radial cutoff of width `w` about `n`, when the energy matrix of `S` is
positive definite on `|k - n| ≤ 2 w`. -/
theorem contDiff_levelGapProfiles_two_smul_endpointRows {V : ℝ → ℝ} {S : ℝ → Mat}
    {n w : ℝ} (hw : 0 < w) (hV : ContDiff ℝ ∞ V) (hVp : Function.Periodic V Real.pi)
    (hS : ContDiff ℝ ∞ S) (hSp : Function.Periodic S Real.pi)
    (hpos : ∀ k, |k - n| ≤ 2 * w → ∀ θ,
      (annularEnergyMatrix (S ∘ Prod.snd) (levelGapGenerator V) (0, 1) (k, θ)).PosDef)
    (j : Fin 3) :
    ContDiff ℝ ∞ (levelGapProfiles V (fun t ↦ (2 : ℝ) • S t) (levelGapRadialCutoff n w) j) := by
  have hsub : tsupport (levelGapRadialCutoff n w) ⊆ Metric.ball n (2 * w) := by
    intro k hk
    have hk' := tsupport_levelGapRadialCutoff_subset (k := n) hw hk
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith only [hk'.1, hw], by linarith only [hk'.2, hw]⟩
  have hP : Function.Periodic (fun t ↦ (2 : ℝ) • S t) Real.pi := fun θ ↦ by
    simp only [hSp θ]
  refine (levelGapProfiles_spec Metric.isOpen_ball hV (hS.const_smul (2 : ℝ)) hVp hP
    (contDiff_levelGapRadialCutoff n w) hsub ?_ j).1
  intro k hk θ
  rw [Metric.mem_ball, Real.dist_eq] at hk
  exact posDef_two_smul_annularEnergy_endpointRows hS (hpos k hk.le θ)

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "Sc" => 𝓢(Space, ℂ)
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "GapL²" => WithLp 2 (L² × L²)
local notation "Blocks" => Fin 2 → Fin 2 → L² →L[ℂ] L²
local notation "Σ" => (volume + Measure.dirac (0 : Space))

/-- Section 9.2, Lemma 9.4 (integrated annular bound `hann` for the endpoint), with the frozen gap
and the operator blocks discharged.

The endpoint matrix `Sg` of level `i` is smooth, `π`-periodic, symmetric, and
its annular energy matrix is positive definite on `|k - κ K i| ≤ 2 κ width i`.
These are hypotheses here (`hSg`, `hSgp`, `hSgsym`, `hpos`): they are inputs
supplied by the caller, and `GraphJoinPlateauPhysicalEstimates` does not
return them. With the normalization
`P = 2 • Sg` the quantitative gap `hgap` holds, the profiles are smooth, and
the five Weyl blocks are produced by `exists_levelGapPhysicalWeylBlocks`
before the schedule `A, t`, the tail `a₀` and the test `w` are chosen. For
every such choice the conclusion of
`integral_endpoint_gap_annular_square_le_of_row_costs` holds; only the five
error-row costs remain, as the hypothesis inside that conclusion. -/
theorem exists_endpoint_gap_blocks_annular_square_le_of_row_costs
    {S : Set Space} (hS : IsCompact S) {y₀ : Space} (hy₀ : y₀ ∉ S)
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ}
    {g₀ : Fin 3 → Fin 3 → ℝ} {V₀ : ℝ → ℝ} {Sg P : ℝ → Mat}
    {h δ c : ℝ} {K width : ℕ → ℝ} (i j : ℕ)
    (hij : i + 1 = j ∨ i = j)
    (hh : 0 < h) (hh₁ : h < 1) (hδ : 0 < δ) (hc : 0 < c)
    (hB : ∀ k, ContDiff ℝ ∞ (B k)) (hg : ∀ k l, ContDiff ℝ ∞ (g k l))
    (hV : ContDiff ℝ ∞ V) (hsym : ∀ k l, g l k = g k l)
    (hBout : ∀ k s x, x ∉ S → B k (s, x) = 0)
    (hgout : ∀ s x, x ∉ S → ∀ k l, g k l (s, x) = g₀ k l)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ k, ∑ l, g k l z * ξ k * ξ l)
    (hwid : 0 < width i) (hwK : width i < K i)
    (hV₀ : ContDiff ℝ ∞ V₀) (hV₀p : Function.Periodic V₀ Real.pi)
    (hSg : ContDiff ℝ ∞ Sg) (hSgp : Function.Periodic Sg Real.pi)
    (hSgsym : ∀ θ, (Sg θ).IsSymm)
    (hpos : ∀ k, |k - κ * K i| ≤ 2 * (κ * width i) → ∀ θ,
      (annularEnergyMatrix (Sg ∘ Prod.snd) (levelGapGenerator V₀) (0, 1) (k, θ)).PosDef)
    (hPS : P = fun θ ↦ (2 : ℝ) • Sg θ) :
    ∃ Q₀ Qfast Qslow Sroot Qc : ℝ → Blocks,
    ((∀ s k l (v : L²), Q₀ s k l v =ᵐ[volume] weylFourierOp Σ
      (levelGapPhysicalAmplitude V₀ P (levelGapRadialCutoff (κ * K i) (κ * width i)) 0
        (fun z ↦ levelScheduleMetric g z.1 z.2) (sourceScheduleScale h δ)
        (levelGapFastPhase h δ) y₀ k l s) v) ∧
    (∀ s k l (v : L²),
      let W := levelGapPhysicalMatrixKernel (levelGapPhysicalProfile V₀ P
        (levelGapRadialCutoff (κ * K i) (κ * width i)) 1
        (fun z ↦ levelScheduleMetric g z.1 z.2) (sourceScheduleScale h δ)
        (levelGapFastPhase h δ) s) y₀
      Qc s k l v =ᵐ[volume] weylFourierOp W.measure (fun x ξ ↦ W.amplitude x ξ k l) v) ∧
    (∀ s k l (v : L²), Sroot s k l v =ᵐ[volume] weylFourierOp Σ
      (levelGapPhysicalAmplitude V₀ P (levelGapRadialCutoff (κ * K i) (κ * width i)) 2
        (fun z ↦ levelScheduleMetric g z.1 z.2) (sourceScheduleScale h δ)
        (levelGapFastPhase h δ) y₀ k l s) v) ∧
    (∀ s k l (v : L²), Qfast s k l v =ᵐ[volume] weylFourierOp Σ
      (levelGapPhysicalAmplitude V₀ (deriv P) (levelGapRadialCutoff (κ * K i) (κ * width i)) 0
        (fun z ↦ levelScheduleMetric g z.1 z.2) (sourceScheduleScale h δ)
        (levelGapFastPhase h δ) y₀ k l s) v) ∧
    (∀ s k l (v : L²), Qslow s k l v =ᵐ[volume] weylFourierOp Σ
      (levelGapShiftAmplitude
        (fun y ξ ↦
          let χ := levelGapRadialCutoff (κ * K i) (κ * width i)
          let ρ := fun a ↦ levelGapAngularRadius (levelScheduleMetric g a y)
            (sourceScheduleScale h δ a) ξ
          (2 * χ (ρ s) * deriv χ (ρ s) * deriv ρ s) • (P (levelGapFastPhase h δ s) k l : ℂ))
        (fun ξ ↦
          let χ := levelGapRadialCutoff (κ * K i) (κ * width i)
          let ρ := fun a ↦ levelGapAngularRadius (levelScheduleMetric g a y₀)
            (sourceScheduleScale h δ a) ξ
          (2 * χ (ρ s) * deriv χ (ρ s) * deriv ρ s) • (P (levelGapFastPhase h δ s) k l : ℂ))) v) ∧
    (∀ s, HasDerivAt (fun a ↦ levelGapWeylBlock (Q₀ a))
      ((sourceScheduleScale h δ s)⁻¹ • levelGapWeylBlock (Qfast s) +
        levelGapWeylBlock (Qslow s)) s)) ∧
    ∀ (A t : ℕ → ℝ) (r Cw b a₀ R₀ : ℝ) (x₀ : Space) (ha₀ : 0 ≤ a₀)
    (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (hmono : Monotone (fun i ↦ A i - Real.sqrt (A i))) (hA : ∀ i, 0 < A i)
    (ht : ∀ i, 0 < t i)
    (w : weightedLevelCompactTests (Ioi a₀ ×ˢ Metric.closedBall x₀ R₀))
    (p₁ p₂ : 𝓢(ST, ℂ))
    (hp₁ : ∀ a y, p₁ (a, y) = (((sourceScheduleScale h δ a)⁻¹ * (w : ST → ℝ) (a, y) : ℝ) : ℂ))
    (hp₂ : ∀ a y, p₂ (a, y) = ((scalarTransport (fun k ↦ B k ∘ levelPhysicalCoordinates)
      ((w : ST → ℝ) ∘ levelPhysicalCoordinates) (scalarSliceMap a y) : ℝ) : ℂ))
    (Dsign : Fin 5 → ℕ → ℕ → ℝ) (hDs : ∀ k i n, 0 ≤ Dsign k i n),
    let H := sourceScheduleScale h δ
    let N := delayedLevelCount A hs
    let kernels := levelPhysicalCutoffKernels r H g (levelTransitionLo K width)
      (levelTransitionHi K width)
    let χ := levelGapRadialCutoff (κ * K i) (κ * width i)
    let m := fun z : ST ↦ levelScheduleMetric g z.1 z.2
    let z (s : ℝ) : GapL² := WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ s,
      spacetimeSchwartzSliceL2 p₂ s)
    ∃ (b' : ℝ) (g₁ : ℝ → Fin 3 → Fin 3 → Sc) (d u : ℝ → L² × L²),
      a₀ < b' ∧ (∀ x ∈ tsupport (w : ST → ℝ), x.1 < b') ∧
      (∀ s k l, g₁ s l k = g₁ s k l) ∧
      (∀ s k l y, (g k l (s, y) : ℂ) = (g k l (s, y₀) : ℂ) + g₁ s k l y) ∧
      let M (s : ℝ) := annularPhysicalHillAction (H s) (V₀ (levelGapFastPhase h δ s))
        (fun k l ↦ (g k l (s, y₀) : ℂ)) (g₁ s)
        (physicalGapSchwartzSlice p₁ s, physicalGapSchwartzSlice p₂ s)
      let Az (s : ℝ) : GapL² := WithLp.toLp 2 ((annularRealSchwartzPart (M s).1).toLp 2,
        (annularRealSchwartzPart (M s).2).toLp 2)
      let B' := fun k ↦ B k ∘ levelPhysicalCoordinates
      let Z₁ := fun x : CT ↦ (H x.1)⁻¹ * (w : ST → ℝ) (levelPhysicalCoordinates x)
      let Z₂ := scalarTransport B' (w ∘ levelPhysicalCoordinates)
      let res (s : ℝ) (y : Space) :=
        let x := scalarSliceMap s y
        annularPhysicalRemainder δ b (H s)
          (V (s, y) - (H s)⁻¹ ^ 2 * V₀ (levelGapFastPhase h δ s))
          (annularPhysicalMetricCorrection (g₁ s) y).re (Z₁ x, Z₂ x) +
          (0, physicalLevelOperator B g V b w (s, y))
      (∀ s, ((d s).1 : Space → ℂ) =ᵐ[volume] (fun y ↦
        (annularPhysicalDrift B' Z₁ (scalarSliceMap s y) : ℝ))) ∧
      (∀ s, ((d s).2 : Space → ℂ) =ᵐ[volume] (fun y ↦
        (annularPhysicalDrift B' Z₂ (scalarSliceMap s y) : ℝ))) ∧
      (∀ s, ((u s).1 : Space → ℂ) =ᵐ[volume] (fun y ↦ ((res s y).1 : ℂ))) ∧
      (∀ s, ((u s).2 : Space → ℂ) =ᵐ[volume] (fun y ↦ ((res s y).2 : ℂ))) ∧
      (∀ s, HasDerivAt z ((H s)⁻¹ • Az s + WithLp.toLp 2 (u s) - WithLp.toLp 2 (d s)) s) ∧
      z a₀ = 0 ∧ z b' = 0 ∧
      let q := fun s ↦ levelGapWeylBlock (Q₀ s)
      let qs := fun s ↦ levelGapWeylBlock (Qslow s)
      let cc := fun s ↦ levelGapWeylBlock (Qc s)
      let sr := fun s ↦ levelGapWeylBlock (Sroot s)
      let Bz := fun s ↦ WithLp.toLp 2 (d s)
      let uz := fun s ↦ WithLp.toLp 2 (u s)
      let Wk := fun s k ↦ levelGapPhysicalMatrixKernel
        (levelGapPrincipalProfiles V₀ P χ m H (levelGapFastPhase h δ) s k) y₀
      let f : ℝ → Fin 2 → Sc := fun s ↦ ![𝓕 (physicalGapSchwartzSlice p₁ s),
        𝓕 (physicalGapSchwartzSlice p₂ s)]
      let Kₐ := fun s ↦ annularHillMatrixKernel (H s) (V₀ (levelGapFastPhase h δ s))
        (fun k l ↦ (g k l (s, y₀) : ℂ)) (g₁ s)
      ∃ (v0 BQz : ℝ → GapL²) (p : Fin 4 → ℝ → GapL²),
        (∀ s k, (Lp.fourierTransformₗᵢ Space ℂ (physicalGapRow (v0 s) k) : L²) =ᵐ[volume]
          (Kₐ s).adjoint.action ((Wk s 1).action (fun l ↦ f s l)) k) ∧
        (∀ s k, (Lp.fourierTransformₗᵢ Space ℂ (physicalGapRow (BQz s) k) : L²) =ᵐ[volume]
          (levelGapTransportKernel B s).action ((Wk s 1).action (fun l ↦ f s l)) k) ∧
        (∀ s k, MemLp ((levelGapTransportKernel B s).action
          ((Wk s 1).action (fun l ↦ f s l)) k) 2 volume) ∧
        (∀ s l k, (Lp.fourierTransformₗᵢ Space ℂ (physicalGapRow (p l s) k) : L²) =ᵐ[volume]
          (gapOrderedFactors (Kₐ s) (Wk s 1) (Wk s 2) (Wk s 3) l).1.principalProductAction
            (gapOrderedFactors (Kₐ s) (Wk s 1) (Wk s 2) (Wk s 3) l).2 (fun n ↦ f s n) k) ∧
        let rr := levelRamp (A i) (Real.sqrt (A i))
        let F := smoothLevel (100 * δ) (δ / 32) A t i
        let Wt := fun a ↦ rr a ^ 2 * Real.exp (-2 * F a) * H a ^ (1 / 2 : ℝ)
        let Wt' := fun a ↦ (2 * rr a * deriv rr a - rr a ^ 2 * (2 * deriv F a + δ / 2)) *
          (Real.exp (-2 * F a) * H a ^ (1 / 2 : ℝ))
        let pairs := physicalLevelTestPairs H A kernels w
        let density := fun a ↦ H a ^ (1 / 4 : ℝ) *
          (lpNorm (levelWeightedOutput (levelDelayLog h δ a)
            (fun ξ ↦ Real.log (weightedLevelFrequencyWeight hs t K (100 * δ) h δ Cw⁻¹ (a, ξ)))
              (pairs 0 a)) 2 volume ^ 2 +
          lpNorm (fun ξ ↦ (weightedLevelFrequencyWeight hs t K (100 * δ) h δ Cw (a, ξ))⁻¹ •
            weightedLevelTestFourier (physicalLevelOperator B g V b w) (a, ξ)) 2 volume ^ 2)
        (∀ a > a₀, i < N a → ∀ k, |(![
          Wt a * (H a)⁻¹ * (inner ℝ (z a) (v0 a - p 0 a) +
            inner ℝ (z a) (q a (Az a) - p 1 a) -
            inner ℝ (z a) ((cc a).adjoint (cc a (z a)) - p 2 a) -
            inner ℝ (z a) ((sr a).adjoint (sr a (z a)) - p 3 a)),
          Wt a * inner ℝ (z a) (BQz a - q a (Bz a)),
          Wt a * inner ℝ (z a) (qs a (z a)),
          Wt a * (inner ℝ (uz a) (q a (z a)) + inner ℝ (z a) (q a (uz a))),
          Wt' a * inner ℝ (z a) (q a (z a))] : Fin 5 → ℝ) k| ≤ Dsign k i (N a) * density a) →
        let Fj := smoothLevel (100 * δ) (δ / 32) A t j
        let μ := ((volume : Measure ℝ).restrict (Ioi a₀)).restrict {a | max j 1 ≤ N a}
        let sq := fun a ↦ rr a ^ 2 * Real.exp (-Fj a) ^ 2 * H a ^ (1 / 2 : ℝ) * (H a)⁻¹ *
          ‖cc a (z a)‖ ^ 2
        Integrable sq μ ∧
          (∫ a, sq a ∂μ) ≤ 2 * ∫ a, levelGapSignedStageBudget Dsign (N a - 1) * density a ∂μ := by
  subst hPS
  have hκ : (0 : ℝ) < κ := mul_pos two_pos Real.pi_pos
  have hHp (s : ℝ) : 0 < sourceScheduleScale h δ s := mul_pos hh (Real.exp_pos _)
  have hl : 0 < κ * K i - κ * width i := sub_pos.mpr (mul_lt_mul_of_pos_left hwK hκ)
  have hχs : ∀ k ∉ Icc (κ * K i - κ * width i) (κ * K i + κ * width i),
      levelGapRadialCutoff (κ * K i) (κ * width i) k = 0 :=
    fun k hk ↦ image_eq_zero_of_notMem_tsupport fun hk' ↦
      hk (tsupport_levelGapRadialCutoff_subset (mul_pos hκ hwid) hk')
  have hm : ContDiff ℝ ∞ (fun z : ST ↦ levelScheduleMetric g z.1 z.2) :=
    contDiff_levelScheduleMetric_endpointAnnular hg
  have hell' (s : ℝ) (y ξ : Space) :
      c * ‖ξ‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g s y) ξ :=
    (hell (s, y) ξ).trans_eq (levelScheduleMetric_sq g s y ξ).symm
  have hExt (s : ℝ) (y : Space) (hy : y ∉ S) :
      levelScheduleMetric g s y = levelScheduleMetric g s y₀ := by
    unfold levelScheduleMetric
    congr 1
    ext k l
    simp only [Matrix.of_apply]
    rw [hgout s y hy, hgout s y₀ hy₀]
  have hH : ContDiff ℝ ∞ (sourceScheduleScale h δ) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hprof := contDiff_levelGapProfiles_two_smul_endpointRows (mul_pos hκ hwid) hV₀ hV₀p
    hSg hSgp hpos
  obtain ⟨Q₀, Qc, Sroot, Qfast, Qslow, hQ₀, hQc, hSroot, hQfast, hQslow, hQd⟩ :=
    exists_levelGapPhysicalWeylBlocks hl hc (hSg.const_smul (2 : ℝ))
      (contDiff_levelGapRadialCutoff _ _) hprof hχs hS y₀ hm hH
      (contDiff_levelGapFastPhase hh hδ) hHp (hasDerivAt_levelGapFastPhase hh hδ)
      (fun s y ξ ↦ hell' s y ξ) (fun s y hy ↦ hExt s y hy)
  refine ⟨Q₀, Qfast, Qslow, Sroot, Qc,
    ⟨hQ₀, fun s k l v ↦ hQc s k l v, hSroot, hQfast, hQslow, hQd⟩, ?_⟩
  intro A t r Cw b a₀ R₀ x₀ ha₀ hs hmono hA ht w p₁ p₂ hp₁ hp₂ Dsign hDs
  have hgap : ∀ k ∈ Icc (κ * K i - κ * width i) (κ * K i + κ * width i), ∀ θ (x : Fin 2 → ℝ),
      let G := annularHillGenerator k (V₀ θ)
      2 * ‖WithLp.toLp 2 x‖ ^ 2 ≤ x ⬝ᵥ ((deriv (fun t ↦ (2 : ℝ) • Sg t) θ +
        Gᵀ * ((2 : ℝ) • Sg θ) + ((2 : ℝ) • Sg θ) * G) *ᵥ x) := by
    intro k hk θ x
    have hk' : |k - κ * K i| ≤ 2 * (κ * width i) := by
      rw [abs_le]
      constructor <;> linarith only [hk.1, hk.2, mul_pos hκ hwid]
    exact levelGap_frozen_gap_two_smul_endpointRows hSg (hpos k hk' θ) x
  exact integral_endpoint_gap_annular_square_le_of_row_costs (r := r) (Cw := Cw) (b := b)
    hS hy₀ i j hij hh hh₁ hδ hc ha₀ hB hg hV hsym hBout hgout hell hwid hwK
    (hSg.const_smul (2 : ℝ)) (fun θ ↦ (hSgsym θ).smul 2) hprof hgap
    Q₀ Qfast Qslow Sroot Qc hQ₀ (fun s k l v ↦ hQc s k l v) hSroot hQfast hQslow
    hs hmono hA ht w p₁ p₂ hp₁ hp₂ Dsign hDs

end NLW
