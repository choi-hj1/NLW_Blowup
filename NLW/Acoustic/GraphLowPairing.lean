module

public import NLW.Acoustic.GraphTransposeMatch
public import NLW.Scalar.JoinPhysicalError

/-! # Real compact tests for the regular graph join

The cutoff branch test realizes the physical transpose on the graph ball.
The same test in the low equation pairs the decoded corrected source with
the localized multiplier and uses the signed graph commutator.
-/

public section

noncomputable section

namespace NLW

open Filter Function MeasureTheory Metric Set FourierTransform
open scoped ComplexConjugate ContDiff ENNReal SchwartzMap

local notation "ST" => ℝ × Space
local notation "Tests" => spacetimeTests Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "E[" a "]" => Lp ℂ 2 (sourceTailMeasure a)
local notation "ν[" a "]" => (volume.restrict (Ioi a) : Measure ℝ)
local notation "μ[" a "]" => backwardSourceMeasure a

variable {p : ℕ} {h δ t₀ a R C : ℝ}
  {levels : ℝ → Finset ℕ} {K : ℕ → ℝ} {Δ : ℕ → ℝ → ℝ}

local notation "H" => sourceScheduleScale h δ
local notation "Ω[" graph "]" => Set.prod (Ioi a) (ball (0 : Space) (@RegularGraphTrial.r h δ t₀ graph))
local notation "lead[" graph "]" => (fun s ↦ (@RegularGraphTrial.P h δ t₀ graph) (1 / (δ * H s)))
local notation "potential[" graph "]" => (fun s ↦ (p : ℝ) * lead[graph] s ^ (p - 1))
local notation "bδ" => graphTrialDensityRate p δ
local notation "f₀" => (fun s : ℝ ↦ 100 * δ * s)
local notation "exponent" => sourceFullExponent levels Δ f₀
local notation "plusWeight" => sourcePlusWeight levels K Δ f₀ H C
local notation "decode" => sourceDecode H exponent plusWeight

/-- Complex embedding preserves smoothness and compact support of real tests,
and its support lies in that of the real test. -/
theorem graph_real_test_regular {φ : ST → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ContDiff ℝ ∞ (fun x ↦ (φ x : ℂ)) ∧ HasCompactSupport (fun x ↦ (φ x : ℂ)) ∧
      tsupport (fun x ↦ (φ x : ℂ)) ⊆ tsupport φ := by
  have hs : tsupport (fun x ↦ (φ x : ℂ)) ⊆ tsupport φ :=
    tsupport_comp_subset (g := Complex.ofRealCLM) rfl φ
  exact ⟨Complex.ofRealCLM.contDiff.comp hφ, hc.of_isClosed_subset (isClosed_tsupport _) hs, hs⟩

/-- On the plateau, the cutoff branch test with the density rate and
the graph's leading potential is the complex embedding of the physical
transpose. The global coefficients may be extensions of the graph coefficients. -/
theorem RegularGraphTrial.cutAdj_eq_graphLinearWaveTranspose
    (graph : RegularGraphTrial h δ t₀) (g : GraphJoinCutoffGeometry R)
    (ha : t₀ ≤ a) (hr : graph.r ≤ g.r₁) (hp : 1 < p) (hh : 0 < h)
    {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ} {W₀ : ST → ℝ}
    (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hDrift : ∀ i, EqOn (fun x ↦ B x i) (graphTrialDrift graph.ψ i) Ω[graph])
    (hMatrix : ∀ i j, EqOn (d i j) (graphTrialSpatialMatrix graph.ψ i j) Ω[graph])
    (hW₀ : EqOn W₀ (graphTrialPotential p graph.ψ graph.V H lead[graph]) Ω[graph])
    {φ : ST → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ω[graph]) :
    (fun x ↦ g.ψ x.2 * joinWaveSelectionAdjoint B bδ d H potential[graph] W₀
      (fun y ↦ (φ y : ℂ)) x) =
      fun x ↦ (graphLinearWaveTranspose p graph.ψ h δ graph.V φ x : ℂ) := by
  have hdom : Ω[graph] ⊆ Ioi t₀ ×ˢ ball (0 : Space) graph.r :=
    prod_mono (Ioi_subset_Ioi ha) Subset.rfl
  have hmatch : joinWaveSelectionAdjoint B bδ d H potential[graph] W₀
      (fun x ↦ (φ x : ℂ)) = fun x ↦ (graphLinearWaveTranspose p graph.ψ h δ graph.V φ x : ℂ) :=
    joinWaveSelectionAdjoint_eq_graphLinearWaveTranspose (isOpen_Ioi.prod isOpen_ball)
      hp hh graph.gap_pos (graph.phase_smooth.mono hdom) (graph.trial_smooth.mono hdom)
      (fun x hx ↦ graph.spacelike_gap x (hdom hx))
      (fun x hx ↦ graph.min_slope_pos.trans_le (graph.slope_bounds x (hdom hx)).1)
      hB hd hDrift hMatrix (fun _ ↦ rfl) hW₀ hφ hc hs
  rw [hmatch]
  funext x
  by_cases hx : x ∈ tsupport φ
  · have hone : g.ψ x.2 = 1 := interior_subset (g.outer_plateau
      (ball_subset_closedBall (ball_subset_ball hr (hs hx).2)))
    simp only [hone, one_mul]
  · have hz := image_eq_zero_of_notMem_tsupport
      (fun hx' ↦ hx (tsupport_graphLinearWaveTranspose_subset p graph.ψ h δ graph.V φ hx'))
    simp only [hz, Complex.ofReal_zero, mul_zero]

/-- The real test realizes the graph residual with the selected displacement
and velocity. The Fourier residual pairs the decoded original source and
the uncut joined displacement against the corresponding branch tests. -/
theorem RegularGraphTrial.wave_correction_test_residual
    (graph : RegularGraphTrial h δ t₀) (sel : GraphRegularSelection h δ C t₀ levels K Δ)
    (F : E[a]) (g : GraphJoinCutoffGeometry R)
    (ha : t₀ ≤ a) (hr : graph.r ≤ g.r₁) (hp : 1 < p) (hh : 0 < h)
    {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ} {W₀ : ST → ℝ}
    (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hDrift : ∀ i, EqOn (fun x ↦ B x i) (graphTrialDrift graph.ψ i) Ω[graph])
    (hMatrix : ∀ i j, EqOn (d i j) (graphTrialSpatialMatrix graph.ψ i j) Ω[graph])
    (hW₀ : EqOn W₀ (graphTrialPotential p graph.ψ graph.V H lead[graph]) Ω[graph])
    {pre : ST → ℂ} (hv : Measurable pre)
    (hvneg : MemLp (fun x ↦ (japaneseBracket x.2)⁻¹ • pre x) 2 μ[a])
    (hq : uncurry (sel.q a F) =ᵐ[sourceTailMeasure a] joinRegularCutoff g.ψ pre)
    (hfm : Measurable (decode F))
    (hq₂ : MemLp (uncurry (sel.q a F)) 2 μ[a])
    (hf₂ : MemLp (decode F) 2 μ[a])
    (hq₁ : ∀ᵐ s ∂ν[a], Integrable (sel.q a F s))
    (hf₁ : ∀ᵐ s ∂ν[a], Integrable (fun ξ ↦ decode F (s, ξ)))
    (ht : HasWeakSpacetimePartialOn Ω[graph] 0
      (realSpatialJet (sel.q a F) []) (realSpatialJet (sel.q' a F) []))
    (hqs : ∀ (i : Fin 3) w, HasWeakSpacetimePartialOn Ω[graph] i.succ
      (realSpatialJet (sel.q a F) w) (realSpatialJet (sel.q a F) (i :: w)))
    (hdqs : ∀ i : Fin 3, HasWeakSpacetimePartialOn Ω[graph] i.succ
      (realSpatialJet (sel.q' a F) []) (realSpatialJet (sel.q' a F) [i]))
    {φ : ST → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ω[graph]) :
    (∫ x, realSpatialJet (sel.q' a F) [] x * spacetimeBasisPartial 0 φ x) +
      (∫ x, (graphLinearWaveSource p graph.ψ h δ graph.V
        (realSpatialJet (sel.q a F)) (realSpatialJet (sel.q' a F)) x +
        (𝓕⁻ (fun ξ ↦ decode F (x.1, ξ)) x.2).re) * φ x) =
      (joinWaveSelectionPairing a (fun x ↦ (φ x : ℂ)) (decode F) -
        joinWaveSelectionPairing a (fun x ↦ g.ψ x.2 *
          joinWaveSelectionAdjoint B bδ d H potential[graph] W₀ (fun y ↦ (φ y : ℂ)) x) pre).re := by
  have hdom : Ω[graph] ⊆ Ioi t₀ ×ˢ ball (0 : Space) graph.r :=
    prod_mono (Ioi_subset_Ioi ha) Subset.rfl
  have hq' : uncurry (sel.q a F) =ᵐ[μ[a]] joinRegularCutoff g.ψ pre :=
    (backwardSourceMeasure_eq_sourceTailMeasure a).symm ▸ hq
  rw [graph.cutAdj_eq_graphLinearWaveTranspose g ha hr hp hh hB hd hDrift hMatrix hW₀ hφ hc hs]
  exact g.graphLinearWave_test_residual hr hp hh graph.gap_pos
    (graph.phase_smooth.mono hdom) (graph.trial_smooth.mono hdom)
    (fun x hx ↦ graph.spacelike_gap x (hdom hx))
    (fun x hx ↦ graph.min_slope_pos.trans_le (graph.slope_bounds x (hdom hx)).1)
    hv hvneg hq' (sel.measurable_q a ha F) (f := curry (decode F)) hfm hq₂ hf₂ hq₁ hf₁
    ht hqs hdqs hφ hc hs

section Low

local notation "graph₁[" B "," d "," W "]" =>
  (fun i (q : ST) ↦ JoinTemporalCoefficient.coefficient (joinT1JetIndex i) (-bδ) B d W (Prod.fst q) (Prod.snd q))
local notation "graph₂[" B "," d "," W "]" =>
  (fun i (q : ST) ↦ joinT2JetSlot (fun j ↦ JoinTemporalCoefficient.coefficient j (-bδ) B d W (Prod.fst q) (Prod.snd q)) i)
local notation "ext₁[" β "," βt "," dInf "," WInf "]" =>
  (fun i ↦ JoinTemporalCoefficient.exteriorConstant (joinT1JetIndex i) (-bδ) β βt dInf WInf)
local notation "ext₂[" β "," βt "," dInf "," WInf "]" =>
  (fun i s ↦ joinT2JetSlot (fun j ↦ JoinTemporalCoefficient.exteriorConstant j (-bδ) β βt dInf WInf s) i)
local notation "tab₁[" hs "]" => joinSpatialTableOperator Finset.univ joinT1Monomial hs
local notation "tab₂[" hs "]" => joinSpatialTableOperator Finset.univ joinT2Monomial hs

/-- The low part of the graph join tested against a real compact test.
The source is decoded from the corrected coordinate and the commutator uses
the same localized displacement and velocity as the low equation. Its
forward coefficient table carries the negative graph density rate. -/
theorem RegularGraphTrial.wave_correction_low_pairing
    (graph : RegularGraphTrial h δ t₀) (g : GraphJoinCutoffGeometry R) (F' : E[a])
    (hh : 0 < h) (hr : graph.r ≤ g.r₁) {R₂ : ℝ} (hR : g.r + graph.r < R₂)
    {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ} {W₀ : ST → ℝ}
    (β βt : Fin 3 → ℝ → ℝ) (dInf : Fin 3 → Fin 3 → ℝ → ℝ) (WInf : ℝ → ℝ)
    (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hW₀ : ContDiff ℝ ∞ W₀)
    (hs₁ : ∀ i, ContDiff ℝ ∞ (fun q ↦ (graph₁[B,d,curry W₀] i q : ℂ)))
    (hs₂ : ∀ i, ContDiff ℝ ∞ (fun q ↦ (graph₂[B,d,curry W₀] i q : ℂ)))
    (hU : ContDiff ℝ ∞ (fun s ↦ ((H s ^ (-2 : ℤ) * potential[graph] s : ℝ) : ℂ)))
    {u w dw : ST → ℂ} {v qv GF : ℝ → L²}
    (hu : LocallyIntegrable u μ[a])
    (hu₁ : MemLp (fun q ↦ g.χ₁ q.2 * u q) 2 μ[a])
    (hw : MemLp w 2 μ[a]) (hdw : MemLp (sourceHnegOneProfile dw) 2 μ[a])
    (hv : ∀ᵐ s ∂ν[a], v s =ᵐ[volume] fun x ↦ g.χ₁ x * u (s, x))
    (hFourier : ∀ᵐ s ∂ν[a], (𝓕 (v s) : L²) =ᵐ[volume] fun ξ ↦ w (s, ξ))
    (hqv : ∀ᵐ s ∂ν[a], qv s =ᵐ[volume] fun ξ ↦ sourceHnegOneProfile dw (s, ξ))
    (hvelocity : ∀ f : Tests, Prod.fst '' tsupport (f : ST → ℂ) ⊆ Ioi a →
      (∫ q, (g.χ₁ q.2 * u q) * (spacetimeTestDt f).val q ∂μ[a]) =
        -(∫ s, physicalHnegOneSlice (qv s) (joinSpatialTestSlice f s) ∂ν[a]))
    (hGF : ∀ᵐ s ∂ν[a], GF s =ᵐ[volume] fun ξ ↦ sourceHnegOneProfile (decode F') (s, ξ))
    (hH : Measurable H) (hS : Measurable plusWeight) {c : ℝ} (hc : 0 < c)
    (hlo : ∀ᵐ q ∂μ[a], c ≤ sourceTimeWeight H q.1 * plusWeight q)
    (hF' : MemLp (sourceX0Profile H plusWeight (decode F')) 2 μ[a])
    (hweak : ∀ f : Tests, tsupport (f : ST → ℂ) ⊆ Ioi a ×ˢ ball (0 : Space) R₂ →
      (∫ q, u q * (joinScalarOperator tab₁[hs₁] tab₂[hs₂] hU).transpose.apply f q ∂μ[a]) =
        ∫ s, physicalHnegOneTest GF (contDiff_weightedPhysicalTest_conj f.property.1)
          (hasCompactSupport_weightedPhysicalTest_conj f.property.2) s ∂ν[a])
    (hlate : ∀ s ∈ Ioi a, 1 < Real.log (H s)⁻¹)
    {K₀ : Set Space} (hK₀ : IsCompact K₀)
    (hjets : ∀ T ⊆ Ioi a, IsCompact T → ∀ j : JoinTemporalCoefficient,
      JoinCoefficientJetBounds K₀ T H 0 (j.coefficient (-bδ) B d (curry W₀))
        (j.exteriorConstant (-bδ) β βt dInf WInf))
    (hb₁ : ∀ i, ContinuousOn (ext₁[β,βt,dInf,WInf] i) (Ioi a))
    (hb₂ : ∀ i, ContinuousOn (ext₂[β,βt,dInf,WInf] i) (Ioi a))
    (P Pt : Fin 3 → ℝ → TemporalCoefficientSlice)
    (D : Fin 3 → Fin 3 → ℝ → TemporalCoefficientSlice) (Q : ℝ → TemporalCoefficientSlice)
    (hP : ∀ s ∈ Ioi a, ∀ i, (P i s).physical = fun x ↦ (B (s, x) i : ℂ))
    (hPt : ∀ s ∈ Ioi a, ∀ i,
      (Pt i s).physical = fun x ↦ ((fderiv ℝ B (s, x) (1, 0)) i : ℂ))
    (hD : ∀ s ∈ Ioi a, ∀ i j, (D i j s).physical = fun x ↦ (d j i (s, x) : ℂ))
    (hQ : ∀ s ∈ Ioi a, (Q s).physical = fun x ↦ (W₀ (s, x) : ℂ))
    (hpre : MemLp (fun q ↦ (japaneseBracket q.2)⁻¹ •
      joinLowPreCutoffError g.ρ h δ graph₁[B,d,curry W₀] graph₂[B,d,curry W₀]
        ext₁[β,βt,dInf,WInf] ext₂[β,βt,dInf,WInf] w dw q) 2 μ[a])
    (hpost : MemLp (fun q ↦ (japaneseBracket q.2)⁻¹ •
      joinGraphLowError g.ψ g.ρ h δ (-bδ) B d (curry W₀) β βt dInf WInf w dw q) 2 μ[a])
    {φ : ST → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ω[graph]) :
    let comm := joinGraphLowError g.ψ g.ρ h δ (-bδ) B d (curry W₀) β βt dInf WInf w dw
    let pF' := fun q : ST ↦ localizedJoinSymbol g.ρ h δ q.1 q.2 * decode F' q
    let cutAdj := fun q : ST ↦ g.ψ q.2 *
      joinWaveSelectionAdjoint B bδ d H potential[graph] W₀ (fun x ↦ (φ x : ℂ)) q
    joinWaveSelectionPairing a cutAdj (fun q ↦ joinLowSymbol g.ρ h δ q * w q) =
      joinWaveSelectionPairing a (fun q ↦ (φ q : ℂ)) pF' +
      joinWaveSelectionPairing a (fun q ↦ (φ q : ℂ)) comm := by
  obtain ⟨hφz, hφzc, hφzs⟩ := graph_real_test_regular hφ hφc
  let f : Tests := ⟨(fun q ↦ (φ q : ℂ)), hφz, hφzc⟩
  have hfs : tsupport (f : ST → ℂ) ⊆ Ioi a ×ˢ closedBall (0 : Space) graph.r :=
    hφzs.trans (hφs.trans (prod_mono Subset.rfl ball_subset_closedBall))
  have htime : Prod.fst '' tsupport (f : ST → ℂ) ⊆ Ioi a := by
    rintro s ⟨q, hq, rfl⟩
    exact (hfs hq).1
  have hT : IsCompact (Prod.fst '' tsupport (f : ST → ℂ)) := hφzc.image continuous_fst
  have hone (x : Space) (hx : x ∈ closedBall (0 : Space) graph.r) : g.ψ x = 1 :=
    interior_subset (g.outer_plateau (closedBall_subset_closedBall hr hx))
  have hχ₁ (x : Space) (hx : x ∈ closedBall (0 : Space) graph.r)
      (y : Space) (hy : y ∈ closedBall x (2 * g.r)) : g.χ₁ y = 1 := by
    have hx' : x ∈ tsupport (g.ψ : Space → ℂ) :=
      subset_closure (show g.ψ x ≠ 0 by rw [hone x hx]; exact one_ne_zero)
    exact interior_subset (g.input_plateau x hx' hy)
  have hvel : (fun q : ST ↦ (japaneseBracket q.2 : ℂ) * sourceHnegOneProfile dw q) = dw := by
    funext q
    rw [sourceHnegOneProfile, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (japaneseBracket_pos q.2).ne', Complex.ofReal_one, one_mul]
  have hre (x : Space) : ((g.ψ x).re : ℂ) = g.ψ x := by
    apply Complex.ext
    · exact Complex.ofReal_re _
    · rw [Complex.ofReal_im, g.outer_real]
  have htest (q : ST) : conj (f.val q) = (φ q : ℂ) := Complex.conj_ofReal _
  have hlow := joinWaveSelection_low_eq_on_ball hh g.r_pos.le hR 0 g.ρ g.ψ
    (g.kernel_support.trans ball_subset_closedBall) bδ B d (curry W₀) β βt dInf WInf
    hB hd hW₀ g.outer_real hs₁ hs₂ potential[graph] hU hu hχ₁ hu₁ hw hdw hv hFourier hqv
    hvelocity hGF hH hS hc hlo hF' hweak hlate f hfs hone hK₀ (hjets _ htime hT)
    (fun i ↦ (hb₁ i).mono htime) (fun i ↦ (hb₂ i).mono htime) P Pt D Q
    (fun s hs ↦ hP s (htime hs)) (fun s hs ↦ hPt s (htime hs))
    (fun s hs ↦ hD s (htime hs)) (fun s hs ↦ hQ s (htime hs))
    (hvel.symm ▸ hpre) (hvel.symm ▸ hpost)
  simpa only [htest, hre, hvel, joinLowSymbol, localizedJoinSymbol, uncurry_curry] using hlow

end Low

end NLW
