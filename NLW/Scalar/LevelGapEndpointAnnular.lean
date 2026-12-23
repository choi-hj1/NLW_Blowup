module

public import NLW.Scalar.LevelGapPhysicalPrincipalRows

/-! # The integrated annular square bound for the endpoint level gap

Section 9.2 (scalar level gap), Lemma 9.4. The scale `h` is fixed first; the cutoff of level `i` is
the actual radial cutoff `levelGapRadialCutoff (2π K i) (2π width i)` of the endpoint, and the
square-factor operator is the one fixed in
`exists_scheduled_gap_commutator_bound_of_symbol_moments`, through its Weyl identification by
`levelGapPhysicalMatrixKernel`. The compact-test slices are the actual physical rows `p₁, p₂` of
that theorem.

From `integral_compact_test_physical_gap_principal_rows_estimate` we obtain the
actual principal rows (with their Fourier characterizations) and show that, once
the five actual error rows obey the signed stage budget `Dsign` at level `i`,
the integrated annular square of level `i`, weighted by `F_j` on the tail
`max j 1 ≤ N`, satisfies exactly the hypothesis `hann` of
`exists_scheduled_gap_commutator_bound_of_symbol_moments` (with the factor two).
The constants involved depend only on `h` and the fixed gap data.

The metric symbol `fun z ↦ levelScheduleMetric g z.1 z.2` is shown to be smooth,
to have the coordinate entries of `g`, to be elliptic and constant off the
support; these Weyl identifications are discharged here.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform InnerProductSpace Matrix Matrix.Norms.Elementwise SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "Sc" => 𝓢(Space, ℂ)
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "GapL²" => WithLp 2 (L² × L²)
local notation "Blocks" => Fin 2 → Fin 2 → L² →L[ℂ] L²
local notation "Σ" => (volume + Measure.dirac (0 : Space))
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "κ" => (2 * Real.pi)

/-- The physical cutoff metric of a smooth coordinate metric is smooth. -/
theorem contDiff_levelScheduleMetric_endpointAnnular {g : Fin 3 → Fin 3 → ST → ℝ}
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) :
    ContDiff ℝ ∞ (fun z : ST ↦ levelScheduleMetric g z.1 z.2) := by
  have he : (fun z : ST ↦ levelScheduleMetric g z.1 z.2) = fun z ↦
      ∑ i, ∑ j, g i j z • Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) (Matrix.single i j 1) := by
    funext z
    simp only [levelScheduleMetric]
    rw [Matrix.matrix_eq_sum_single (Matrix.of fun i j ↦ g i j (z.1, z.2))]
    simp only [map_sum, Matrix.of_apply, Prod.mk.eta]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [he]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ (hg i j).smul contDiff_const

/-- The physical cutoff metric has the coordinate entries of `g`. -/
theorem levelScheduleMetric_apply_single_endpointAnnular (g : Fin 3 → Fin 3 → ST → ℝ)
    (i j : Fin 3) (x : ST) :
    g i j x = levelScheduleMetric g x.1 x.2 (EuclideanSpace.single j 1) i := by
  change g i j x = levelScheduleMetric g x.1 x.2 (WithLp.toLp 2 (Pi.single j (1 : ℝ))) i
  rw [levelScheduleMetric, Matrix.toEuclideanCLM_toLp]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite]

/-- Section 9.2, Lemma 9.4 (integrated annular bound for the endpoint), at a fixed scale `h` and a
fixed level `i` with `i + 1 = j ∨ i = j`.

The actual principal rows are produced, with their Fourier characterizations,
by `integral_compact_test_physical_gap_principal_rows_estimate` for the actual
radial cutoff of level `i`, the endpoint physical rows `p₁, p₂` and the actual
square-factor operator `Qc` (identified as in
`exists_scheduled_gap_commutator_bound_of_symbol_moments`). If the five actual
error rows are bounded by the signed stage budget `Dsign` times the source
density, then the integrated annular square of level `i` with weight `F_j` on
the tail `max j 1 ≤ N` is bounded by twice the integrated stage budget: this
is the hypothesis `hann` of `exists_scheduled_gap_commutator_bound_of_symbol_moments`
for this level. -/
theorem integral_endpoint_gap_annular_square_le_of_row_costs
    {S : Set Space} (hS : IsCompact S) {y₀ : Space} (hy₀ : y₀ ∉ S)
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ}
    {g₀ : Fin 3 → Fin 3 → ℝ} {V₀ : ℝ → ℝ} {P : ℝ → Mat}
    {h δ c r Cw b a₀ R₀ : ℝ} {x₀ : Space} {K width A t : ℕ → ℝ} (i j : ℕ)
    (hij : i + 1 = j ∨ i = j)
    (hh : 0 < h) (hh₁ : h < 1) (hδ : 0 < δ) (hc : 0 < c) (ha₀ : 0 ≤ a₀)
    (hB : ∀ k, ContDiff ℝ ∞ (B k)) (hg : ∀ k l, ContDiff ℝ ∞ (g k l))
    (hV : ContDiff ℝ ∞ V) (hsym : ∀ k l, g l k = g k l)
    (hBout : ∀ k s x, x ∉ S → B k (s, x) = 0)
    (hgout : ∀ s x, x ∉ S → ∀ k l, g k l (s, x) = g₀ k l)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ k, ∑ l, g k l z * ξ k * ξ l)
    (hwid : 0 < width i) (hwK : width i < K i)
    (hP : ContDiff ℝ ∞ P) (hsymP : ∀ θ, (P θ).IsSymm)
    (hprofiles : ∀ n, ContDiff ℝ ∞
      (levelGapProfiles V₀ P (levelGapRadialCutoff (κ * K i) (κ * width i)) n))
    (hgap : ∀ k ∈ Icc (κ * K i - κ * width i) (κ * K i + κ * width i), ∀ θ (x : Fin 2 → ℝ),
      let G := annularHillGenerator k (V₀ θ)
      2 * ‖WithLp.toLp 2 x‖ ^ 2 ≤ x ⬝ᵥ ((deriv P θ + Gᵀ * P θ + P θ * G) *ᵥ x))
    (Q₀ Qfast Qslow Sroot Qc : ℝ → Blocks)
    (hQ₀ : ∀ s k l (v : L²), Q₀ s k l v =ᵐ[volume] weylFourierOp Σ
      (levelGapPhysicalAmplitude V₀ P (levelGapRadialCutoff (κ * K i) (κ * width i)) 0
        (fun z ↦ levelScheduleMetric g z.1 z.2) (sourceScheduleScale h δ)
        (levelGapFastPhase h δ) y₀ k l s) v)
    (hQc : ∀ s k l (v : L²),
      let W := levelGapPhysicalMatrixKernel (levelGapPhysicalProfile V₀ P
        (levelGapRadialCutoff (κ * K i) (κ * width i)) 1
        (fun z ↦ levelScheduleMetric g z.1 z.2) (sourceScheduleScale h δ)
        (levelGapFastPhase h δ) s) y₀
      Qc s k l v =ᵐ[volume] weylFourierOp W.measure (fun x ξ ↦ W.amplitude x ξ k l) v)
    (hSroot : ∀ s k l (v : L²), Sroot s k l v =ᵐ[volume] weylFourierOp Σ
      (levelGapPhysicalAmplitude V₀ P (levelGapRadialCutoff (κ * K i) (κ * width i)) 2
        (fun z ↦ levelScheduleMetric g z.1 z.2) (sourceScheduleScale h δ)
        (levelGapFastPhase h δ) y₀ k l s) v)
    (hQfast : ∀ s k l (v : L²), Qfast s k l v =ᵐ[volume] weylFourierOp Σ
      (levelGapPhysicalAmplitude V₀ (deriv P) (levelGapRadialCutoff (κ * K i) (κ * width i)) 0
        (fun z ↦ levelScheduleMetric g z.1 z.2) (sourceScheduleScale h δ)
        (levelGapFastPhase h δ) y₀ k l s) v)
    (hQslow : ∀ s k l (v : L²), Qslow s k l v =ᵐ[volume] weylFourierOp Σ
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
          (2 * χ (ρ s) * deriv χ (ρ s) * deriv ρ s) • (P (levelGapFastPhase h δ s) k l : ℂ))) v)
    (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (hmono : Monotone (fun i ↦ A i - Real.sqrt (A i))) (hA : ∀ i, 0 < A i)
    (ht : ∀ i, 0 < t i)
    (w : weightedLevelCompactTests (Ioi a₀ ×ˢ Metric.closedBall x₀ R₀))
    (p₁ p₂ : 𝓢(ST, ℂ))
    (hp₁ : ∀ a y, p₁ (a, y) = (((sourceScheduleScale h δ a)⁻¹ * (w : ST → ℝ) (a, y) : ℝ) : ℂ))
    (hp₂ : ∀ a y, p₂ (a, y) = ((scalarTransport (fun k ↦ B k ∘ levelPhysicalCoordinates)
      ((w : ST → ℝ) ∘ levelPhysicalCoordinates) (scalarSliceMap a y) : ℝ) : ℂ))
    (Dsign : Fin 5 → ℕ → ℕ → ℝ) (hDs : ∀ k i n, 0 ≤ Dsign k i n) :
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
  intro H N kernels χ m z
  have hκ : (0 : ℝ) < κ := mul_pos two_pos Real.pi_pos
  have hHp (s : ℝ) : 0 < H s := mul_pos hh (Real.exp_pos _)
  have hstart : ∀ x ∈ tsupport (w : ST → ℝ), a₀ < x.1 := fun x hx ↦ (w.property.2.2 hx).1
  have hcB (k : Fin 3) (s : ℝ) : HasCompactSupport (fun y ↦ B k (s, y)) :=
    HasCompactSupport.intro hS fun y hy ↦ hBout k s y hy
  have hl : 0 < κ * K i - κ * width i := sub_pos.mpr (mul_lt_mul_of_pos_left hwK hκ)
  have hχs : ∀ k ∉ Icc (κ * K i - κ * width i) (κ * K i + κ * width i), χ k = 0 :=
    fun k hk ↦ image_eq_zero_of_notMem_tsupport fun hk' ↦
      hk (tsupport_levelGapRadialCutoff_subset (mul_pos hκ hwid) hk')
  have hm : ContDiff ℝ ∞ m := contDiff_levelScheduleMetric_endpointAnnular hg
  have hmetric (k l : Fin 3) (x : ST) : g k l x = m x (EuclideanSpace.single l 1) k :=
    levelScheduleMetric_apply_single_endpointAnnular g k l x
  have hell' (s : ℝ) (y ξ : Space) : c * ‖ξ‖ ^ 2 ≤ levelMetricSq (m (s, y)) ξ :=
    (hell (s, y) ξ).trans_eq (levelScheduleMetric_sq g s y ξ).symm
  have hExt (s : ℝ) (y : Space) (hy : y ∉ S) : m (s, y) = m (s, y₀) := by
    change levelScheduleMetric g s y = levelScheduleMetric g s y₀
    unfold levelScheduleMetric
    congr 1
    ext k l
    simp only [Matrix.of_apply]
    rw [hgout s y hy, hgout s y₀ hy₀]
  obtain ⟨b', p₁', p₂', g₁, d, u, hab, hb, hp₁', hp₂', hg₁, hsplit, hrest⟩ :=
    integral_compact_test_physical_gap_principal_rows_estimate (A := A) (widths := t) (Kseq := K)
      (γ := 100 * δ) (bphys := b) (Cweight := Cw)
      hs hmono hA ht i w ha₀ hstart hh hh₁ hδ hB hcB hg hV hsym hl hc hP
      (contDiff_levelGapRadialCutoff _ _) hprofiles hχs hsymP hgap hS y₀ hm hmetric hell' hExt
      Q₀ Qfast Qslow Qc Sroot hQ₀ (fun s k l v ↦ hQc s k l v) hSroot hQfast hQslow kernels
      Dsign hDs
  have e₁ : p₁' = p₁ := SchwartzMap.ext fun x ↦ (hp₁' x.1 x.2).trans (hp₁ x.1 x.2).symm
  have e₂ : p₂' = p₂ := SchwartzMap.ext fun x ↦ (hp₂' x.1 x.2).trans (hp₂ x.1 x.2).symm
  subst e₁ e₂
  refine ⟨b', g₁, d, u, hab, hb, hg₁, hsplit, ?_⟩
  intro M Az B' Z₁ Z₂ res
  obtain ⟨hd₁, hd₂, hu₁, hu₂, hz, hza, hzb, hrest⟩ := hrest
  refine ⟨hd₁, hd₂, hu₁, hu₂, hz, hza, hzb, ?_⟩
  intro q qs cc sr Bz uz Wk f Kₐ
  obtain ⟨v0, BQz, p, hv0, hBQz, hBQzL, hp, hconc⟩ := hrest
  refine ⟨v0, BQz, p, hv0, hBQz, hBQzL, hp, ?_⟩
  intro rr F Wt Wt' pairs density hcost Fj μ sq
  unfold fastScheduledSignedAnnularConclusion at hconc
  have hrow := hconc hcost
  have hbud (a : ℝ) : 0 ≤ levelGapSignedStageBudget Dsign (N a - 1) * density a :=
    mul_nonneg (Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun k _ ↦ hDs k l _)
      (mul_nonneg (Real.rpow_nonneg (hHp a).le _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have key : (∫ a, levelGapSignedStageBudget Dsign (N a - 1) * density a ∂μ) ≤
      2 * ∫ a, levelGapSignedStageBudget Dsign (N a - 1) * density a ∂μ :=
    le_mul_of_one_le_left (integral_nonneg hbud) one_le_two
  rcases hij with hi | hi
  · obtain ⟨h₁, h₂⟩ := hrow j (Or.inr hi.symm) Fj
      (Or.inr (Set.mem_singleton_iff.mpr (by simp only [Fj, ← hi])))
    exact ⟨h₁, h₂.trans key⟩
  · obtain ⟨h₁, h₂⟩ := hrow j (Or.inl hi.symm) Fj (Or.inl (by simp only [Fj, hi]))
    exact ⟨h₁, h₂.trans key⟩

end NLW
