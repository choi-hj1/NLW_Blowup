module

public import NLW.Acoustic.GraphSelectionByCorrection
public import NLW.Acoustic.GraphJoinSignedBranchBounds

public import NLW.Scalar.TerminalTail

import all NLW.Acoustic.GraphJoinSignedSelection
import NLW.Scalar.SliceMeasurable
import NLW.Scalar.TerminalAlgebra

/-! # Signed graph selection with its endpoint witnesses -/

public section

noncomputable section

open Filter FourierTransform Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff ENNReal FourierTransform SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "ν[" a "]" => (volume.restrict (Ioi a) : Measure ℝ)
local notation "μs[" a "]" => Measure.prod (ν[a]) (volume : Measure Space)
local notation "E[" a "]" => Lp ℂ 2 μs[a]
local notation "J[" a "]" => jointConjReflection (ν[a])
local notation "μ[" a "]" => backwardSourceMeasure a
local notation "L[" a "]" => Lp ℂ 2 μ[a]

section Selection

variable {h δ C_b a₀ t₀ : ℝ}
variable {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
variable {β βt : Fin 3 → ℝ → ℝ} {dInf : Fin 3 → Fin 3 → ℝ → ℝ} {WInf : ℝ → ℝ}

local notation "H" => sourceScheduleScale h δ
local notation "bδ[" p "]" => graphTrialDensityRate p δ
local notation "JB[" a "]" => graphJoinBackwardReflection a
local notation "ref" => jointHermitianReflect

/-- Construct the regular selection together with the low and backward branch
witnesses on the same tails. The tested low inverse supplies both the original
and corrected source pairings. The weighted norms concern the exact inputs
used in the two cutoff identities. -/
theorem RegularGraphTrial.exists_joinGeometry_signed_selection_with_witnesses
    (graph : RegularGraphTrial h δ t₀) (p : ℕ) (b₀ : ℕ → ℝ)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (hCb : 1 ≤ C_b)
    (ha₀ : 0 ≤ a₀)
    {K₀ : Set Space} (hK₀ : IsCompact K₀)
    (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    {V₀ : ℝ → ℝ} {W₀ : ST → ℝ} (hW₀ : ContDiff ℝ ∞ W₀)
    (hβ : ∀ i, Measurable (β i)) (hβt : ∀ i, Measurable (βt i))
    (hdInf : ∀ i j, Measurable (dInf i j)) (hWInf : Measurable WInf)
    (hBj : ∀ i, JoinCoefficientJetBounds K₀ (Ioi a₀) H 2 (fun s x ↦ B (s, x) i) (β i))
    (hBtj : ∀ i, JoinCoefficientJetBounds K₀ (Ioi a₀) H 1
      (fun s x ↦ (fderiv ℝ B (s, x) (1, 0)) i) (βt i))
    (hdj : ∀ i j, JoinCoefficientJetBounds K₀ (Ioi a₀) H 1
      (fun s x ↦ d i j (s, x)) (dInf i j))
    (hWj : JoinCoefficientJetBounds K₀ (Ioi a₀) H 0 (curry W₀) WInf)
    (Bbase : ℝ → Space) (dbase : Fin 3 → Fin 3 → ℝ → ℝ)
    (hBbase : ContDiff ℝ ∞ Bbase) (hdbase : ∀ i j, ContDiff ℝ ∞ (dbase i j))
    (hB_out : ∀ s x, x ∉ K₀ → B (s, x) = Bbase s)
    (hd_out : ∀ i j s x, x ∉ K₀ → d i j (s, x) = dbase i j s)
    {M ell : ℝ} (hM : 0 ≤ M) (hell : 0 < ell)
    (hβc : ∀ s ∈ Ioi a₀, ∀ i, ‖Bbase s i‖ ≤ M)
    (hgc : ∀ s ∈ Ioi a₀, ∀ i j, ‖dbase i j s‖ ≤ M ∧ ‖deriv (dbase i j) s‖ ≤ M)
    (hβjet : ∀ s ∈ Ioi a₀, ∀ i n, n ≤ 7 → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y ↦ B (s, y) i - Bbase s i) x‖ ≤ M)
    (hgjet : ∀ s ∈ Ioi a₀, ∀ i j n, n ≤ 6 → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y ↦ d i j (s, y) - dbase i j s) x‖ ≤ M)
    (hgdjet : ∀ s ∈ Ioi a₀, ∀ i j n, n ≤ 2 → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ (d i j) (s, y) (1, 0) - deriv (dbase i j) s) x‖ ≤ M)
    (hsymm : ∀ s x i j, d i j (s, x) = d j i (s, x))
    (helliptic : ∀ s ∈ Ioi a₀, ∀ x (η : Fin 3 → ℝ),
      ell * (∑ i, η i ^ 2) ≤ ∑ i, ∑ j, d i j (s, x) * (η i * η j))
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hVboundTail : ∀ s ∈ Ioi a₀, ‖V₀ s‖ ≤ M₀)
    (hWtail : ∀ s ∈ Ioi a₀, ContDiff ℝ 8 (fun x ↦ W₀ (s, x)) ∧
      ∀ n : ℕ, n ≤ 8 → ∀ x, ‖iteratedFDeriv ℝ n (fun y ↦ W₀ (s, y)) x‖ ≤ M₁)
    {B₀ : ℝ}
    (v : Fin 3 → BackwardBesselCoefficientFamily)
    (m : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily)
    {Wconst : ℝ → ℂ} {Vprofile : ℝ → 𝓢(Space, ℂ)}
    (hWconst : Continuous Wconst) (hVprofile : Continuous Vprofile)
    (hV₀ : Continuous V₀) (hB₀ : 0 ≤ B₀) (hVbound : ∀ x, |V₀ x| ≤ B₀)
    (hV : ContDiff ℝ ∞ (fun z : ST ↦ W₀ z +
      (sourceScheduleScale h δ z.1 ^ (2 : ℕ))⁻¹ * V₀ z.1))
    (hmatch : ∀ t i x,
      backwardBesselPhysicalCoefficient ((v i).constant t) ((v i).profile t) x = (B (t, x) i : ℂ))
    (hmatchDeriv : ∀ t i x,
      backwardBesselPhysicalCoefficient ((v i).constantDeriv t) ((v i).profileDeriv t) x =
        ((fderiv ℝ B (t, x) (1, 0)) i : ℂ))
    (hmetric : ∀ t i j x,
      backwardBesselPhysicalCoefficient ((m j i).constant t) ((m j i).profile t) x =
        (d i j (t, x) : ℂ))
    (hW : ∀ t x, backwardBesselPhysicalCoefficient (Wconst t) (Vprofile t) x = (W₀ (t, x) : ℂ)) :
    let geom := graph.joinGeometry
    let Ω := ball (0 : Space) graph.joinCoefficientRadius
    let hc := contDiff_backwardHalfDivergenceShift hB (-bδ[p])
    ∃ (ε : ℕ → ℝ) (aMoment : ℝ) (delay : ℕ → ℝ) (Ctemporal Creg : ℝ),
      (∀ i, ε i ∈ Ioc (0 : ℝ) 1) ∧ a₀ ≤ aMoment ∧ (∀ i, b₀ i ≤ delay i) ∧
      0 ≤ Ctemporal ∧ 0 ≤ Creg ∧
    ∀ {A t K : ℕ → ℝ}
      (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
      (ht : ∀ i, 0 < t i),
      (∀ i, 0 ≤ A i) →
      (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) →
      1 ≤ K 0 → (∀ i, 2 * K i ≤ K (i + 1)) →
      (∀ i x, A i - Real.sqrt (A i) ≤ x →
        K i ≤ Real.log (H x)⁻¹ ^ (1 / 16 : ℝ)) →
      (∀ x > aMoment,
        0 < (sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hs x).card →
        H x ≤ ε (sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hs x).card) →
      Monotone (fun i ↦ A i - Real.sqrt (A i)) →
      (∀ i, delay i ≤ A i - Real.sqrt (A i)) →
      (∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ A i - Real.sqrt (A i)) →
      (∀ᶠ a in atTop,
        let plus := weightedLevelFrequencyWeight hs t K (100 * δ) h δ C_b⁻¹
        let minus := weightedLevelFrequencyWeight hs t K (100 * δ) h δ C_b
        let Vpot := fun z : ST ↦ W₀ z + H z.1 ^ (-2 : ℤ) * V₀ z.1
        let adjoint := weightedLevelWaveAdjoint (Ioi a ×ˢ Ω) (V := Vpot) hB hc hd
        ∃ S : E[a] →L[ℝ] E[a], ‖S‖ ≤ 1 ∧
          (∀ F, S (J[a] F) = J[a] (S F)) ∧
          ∀ F (test : weightedLevelCompactTests (Ioi a ×ˢ Ω)),
            let l := fun z ↦ ((minus z)⁻¹ • S F z) * conj (weightedLevelTestFourier (adjoint test) z)
            let r := fun z ↦ (weightedFourierSourceReciprocal (levelDelayLog h δ) plus z • F z) *
              conj (weightedLevelTestFourier (test : ST → ℝ) z)
            Integrable l (sourceTailMeasure a) ∧ Integrable r (sourceTailMeasure a) ∧
              (∫ z, (l z).re ∂sourceTailMeasure a) = ∫ z, (r z).re ∂sourceTailMeasure a) →
      ∃ a₂ ≥ a₀, ∃ ha₂ : 0 ≤ a₂, ∃ hLate : Real.log h / δ < a₂,
        ∃ (sel : GraphRegularSelection h δ C_b a₂ (sourceActiveLevels _ hs) K
            (smoothStageIncrement A t δ)) (Vreg : ∀ a, E[a] →L[ℝ] E[a])
          (S : ∀ a, E[a] →L[ℝ] E[a])
          (V : ∀ a, E[a] → ST → ℂ)
          (R Q : ∀ a, L[a] →L[ℝ] L[a])
          (G : ∀ a, L[a] →L[ℝ] (L[a] × L[a])),
        ∀ a (ha : a₂ ≤ a),
          let U := backwardWaveWeight h δ (100 * δ) A t
          let hlim := tendsto_atTop_mono (fun i ↦ sub_le_self _ (Real.sqrt_nonneg (A i))) hs
          let plus := weightedLevelFrequencyWeight hs t K (100 * δ) h δ C_b⁻¹
          let minus := weightedLevelFrequencyWeight hs t K (100 * δ) h δ C_b
          let f := smoothLevelLimit (100 * δ) (δ / 32) A t
          let W := sourceTemporalWeightedProfile hs t K (100 * δ) h δ (2 * C_b)
          let decode := sourceDecode H f plus
          let X := sourceXNorm μ[a] H f plus
          let enc := weightedTemporalJoinSourceEncode (K := K) (C_b := C_b)
            hs ht hh hh₁ hδ (ha₂.trans ha)
          let raw := fun F z ↦ (minus z)⁻¹ • S a F z
          let low := fun F ↦ (temporalPhysicalCutoffCoefficient geom.χ₁).applyCutoff (raw F)
          let Vpot := fun z : ST ↦ W₀ z + H z.1 ^ (-2 : ℤ) * V₀ z.1
          let adjoint := weightedLevelWaveAdjoint (Ioi a ×ˢ Ω) (V := Vpot) hB hc hd
          closure (range (fun z : backwardWaveTestSpace ↦
            (backwardWaveEncodedRealLinear (γ := 100 * δ) bδ[p] hB hd hh hδ ht hlim (hLate.trans_le ha) z,
              (backwardWaveEncodedField (γ := 100 * δ) hh hδ ht hlim (hLate.trans_le ha) z,
                backwardWaveEncodedTimeDerivative (γ := 100 * δ) hh hδ ht hlim (hLate.trans_le ha) z)))) =
            (fun y ↦ G a y).graph ∧
          (∀ u : L[a], Q a u =ᵐ[μ[a]] backwardEncode U 1 (joinBackwardSource geom.ρ h δ (decode u))) ∧
          (∀ u : L[a], joint_hermitian_ae μ[a] u →
            joint_hermitian_ae μ[a] (R a u) ∧ joint_hermitian_ae μ[a] (decode (R a u))) ∧
          (∀ u : L[a], X (R a u) ≤ 2 * X u) ∧
          ‖S a‖ ≤ 1 ∧ (∀ F, S a (J[a] F) = J[a] (S a F)) ∧
          (∀ F (test : weightedLevelCompactTests (Ioi a ×ˢ Ω)),
            let l := fun z ↦ raw F z * conj (weightedLevelTestFourier (adjoint test) z)
            let r := fun z ↦ (weightedFourierSourceReciprocal (levelDelayLog h δ) plus z • F z) *
              conj (weightedLevelTestFourier (test : ST → ℝ) z)
            Integrable l (sourceTailMeasure a) ∧ Integrable r (sourceTailMeasure a) ∧
              (∫ z, (l z).re ∂sourceTailMeasure a) = ∫ z, (r z).re ∂sourceTailMeasure a) ∧
          ∀ F : E[a],
            let u := R a ((graphJoinSourceEquiv a).symm F)
            let F' := graphJoinSourceEquiv a u
            let f' := enc F'
            let w := low f'
            let dw := V a f'
            let z := backwardDecode U 0 (G a (Q a u)).1
            let dz := backwardDecode U 1 (G a (Q a u)).2
            let comm := joinGraphLowError geom.ψ geom.ρ h δ (-bδ[p]) B d (curry W₀) β βt dInf WInf w dw
            let χ := fun x : Space ↦ (geom.ψ x).re
            let Epot := joinWavePotential H (fun x ↦ (χ x : ℂ)) (fun s _ ↦ (V₀ s : ℂ))
              (fun s x ↦ (W₀ (s, x) : ℂ)) z
            let pre := graphJoinUncutPair geom.ρ h δ w dw z dz
            let T := fun (j : ℕ) (v : ST → ℂ) (x : ST) ↦
              (U 0 x.1 * (d4 (H x.1) (japaneseBracket x.2) * (japaneseBracket x.2)⁻¹ ^ j)) • v x
            graphJoinSourceEquiv a (R a ((graphJoinSourceEquiv a).symm (J[a] F))) = J[a] F' ∧
            sel.Q a (J[a] F) = J[a] (sel.Q a F) ∧ Vreg a (J[a] F) = J[a] (Vreg a F) ∧
            Measurable w ∧ Measurable dw ∧ Measurable z ∧ Measurable dz ∧
            Nonempty (TemporalBranchRepresentative a w dw) ∧
            (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
              (∫ s, deriv φ s • backwardBesselLower 2 (jointSpatialSlice w s)) =
                -(∫ s, φ s • jointSpatialSlice (temporalHnegTwoProfile dw) s)) ∧
            (∀ test : weightedLevelCompactTests (Ioi a ×ˢ Ω),
              let l := fun x ↦ raw f' x * conj (weightedLevelTestFourier (adjoint test) x)
              let r := fun x ↦ decode F' x * conj (weightedLevelTestFourier (test : ST → ℝ) x)
              Integrable l (sourceTailMeasure a) ∧ Integrable r (sourceTailMeasure a) ∧
                (∫ x, (l x).re ∂sourceTailMeasure a) = ∫ x, (r x).re ∂sourceTailMeasure a) ∧
            MemLp (W 0 w) 2 (sourceTailMeasure a) ∧ MemLp (W 1 dw) 2 (sourceTailMeasure a) ∧
            lpNorm (W 0 w) 2 (sourceTailMeasure a) + lpNorm (W 1 dw) 2 (sourceTailMeasure a) ≤
              Ctemporal * ‖f'‖ ∧
            MemLp (T 0 z) 2 (sourceTailMeasure a) ∧ MemLp (T 1 dz) 2 (sourceTailMeasure a) ∧
            lpNorm (T 0 z) 2 (sourceTailMeasure a) + lpNorm (T 1 dz) 2 (sourceTailMeasure a) ≤
              (2 * Creg) * X ((graphJoinSourceEquiv a).symm F) ∧
            (decode u =ᵐ[μ[a]] decode ((graphJoinSourceEquiv a).symm F) - (comm + Epot)) ∧
            (∀ n : ℕ, scalarTailDecay H japaneseBracket n a volume comm) ∧
            uncurry (sel.q a F) =ᵐ[sourceTailMeasure a] joinRegularCutoff geom.ψ pre.1 ∧
            uncurry (sel.q' a F) =ᵐ[sourceTailMeasure a] joinRegularCutoff geom.ψ pre.2 := by
  classical
  intro geom Ω hc
  let χ := fun x : Space ↦ (geom.ψ x).re
  have hχ : ContDiff ℝ ∞ χ := Complex.reCLM.contDiff.comp geom.ψ.smooth'
  have hχc : HasCompactSupport χ := geom.outer_compact.comp_left Complex.zero_re
  obtain ⟨_, _, _, D₀, D₁, hD₀, hD₁, hcoeff⟩ :=
    exists_joinWavePhysicalPotential_bounds hχ hχc hV₀.measurable hW₀.continuous.measurable
      hM₀ hM₁ hVboundTail hWtail
  obtain ⟨ε, aMoment, Ttemporal, Ctemporal, delay, D, Derror, Cpot, Creg,
    hε, hMoment, _, hCt, hDelay, _, _, _, hCr, _, _, hCorrection⟩ :=
    graph.exists_joinGeometry_signed_correction_with_branch_bounds p b₀ hh hh₁ hδ hCb ha₀
      hK₀ hB hd hW₀ hβ hβt hdInf hWInf hBj hBtj hdj hWj Bbase dbase hBbase hdbase hB_out
      hd_out hM hell hβc hgc hβjet hgjet hgdjet hsymm helliptic hM₀ hM₁ hVboundTail hWtail
      v m hWconst hVprofile hV₀ hB₀ hVbound hV hmatch hmatchDeriv hmetric hW
  have hCb' : 0 < C_b := zero_lt_one.trans_le hCb
  obtain ⟨aCut, C₁, C₂, dCut, haCut, _, _, hSelect⟩ :=
    exists_graphRegularSelection_of_wave_correction geom.ρ geom.ψ geom.kernel_plateau
      geom.kernel_compact geom.kernel_even geom.kernel_real geom.outer_real hh hh₁ hδ hCb'
      bδ[p] hB hd hsymm hχc (V₀ := V₀) (W₀ := W₀) hD₀ hD₁
  refine ⟨ε, aMoment, fun i ↦ max (delay i) (dCut i), Ctemporal, Creg,
    hε, hMoment, (fun i ↦ (hDelay i).trans (le_max_left _ _)), hCt, hCr, ?_⟩
  intro A t K hs ht hA hgaps hK₀' hKdouble hcap hbudget hmono hactivation hdelayK hInv
  have hK (i : ℕ) : 1 ≤ K i := by
    induction i with
    | zero => exact hK₀'
    | succ i hi => exact (show 1 ≤ 2 * K i by linarith only [hi]).trans (hKdouble i)
  have hlim : Tendsto A atTop atTop :=
    tendsto_atTop_mono (fun i ↦ sub_le_self _ (Real.sqrt_nonneg (A i))) hs
  obtain ⟨aBranch, haBranch, haBranch₀, hBLog, hBranch⟩ :=
    hCorrection hs ht hA hgaps hK₀' hKdouble hcap hbudget hmono
      (fun i ↦ (le_max_left _ _).trans (hactivation i)) hdelayK
  obtain ⟨aInv, hInvTail⟩ := eventually_atTop.mp hInv
  let a₁ := max aBranch (max aInv (max aCut ((Real.log h + 1) / δ)))
  have haB : aBranch ≤ a₁ := le_max_left _ _
  have haI : aInv ≤ a₁ := (le_max_left _ _).trans (le_max_right _ _)
  have haC : aCut ≤ a₁ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have haL : (Real.log h + 1) / δ ≤ a₁ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have ha₁ (a : ℝ) (ha : a₁ ≤ a) : 0 ≤ a := haBranch₀.trans (haB.trans ha)
  have hlog (a : ℝ) (ha : a₁ ≤ a) : Real.log h / δ < a := hBLog.trans_le (haB.trans ha)
  have hlate (a : ℝ) (ha : a₁ ≤ a) (s : ℝ) (hs' : s ∈ Ioi a) : 1 < Real.log (H s)⁻¹ := by
    have h := (div_lt_iff₀ hδ).mp ((haL.trans ha).trans_lt hs')
    rw [log_inv_sourceScheduleScale hh, Real.log_inv]
    linarith only [h]
  let plus := weightedLevelFrequencyWeight hs t K (100 * δ) h δ C_b⁻¹
  have hplusEq : sourcePlusWeight (sourceActiveLevels _ hs) K (smoothStageIncrement A t δ)
      (fun s ↦ (100 * δ) * s) H C_b = plus := rfl
  let minus := weightedLevelFrequencyWeight hs t K (100 * δ) h δ C_b
  let f := smoothLevelLimit (100 * δ) (δ / 32) A t
  let U := backwardWaveWeight h δ (100 * δ) A t
  have hplus (x : ST) : plus (x.1, -x.2) = plus x :=
    weightedLevelFrequencyWeight_even hs t K (100 * δ) h δ C_b⁻¹ x
  choose S₀ hS₀ hS₀r hPair₀ using fun a (ha : a₁ ≤ a) ↦ hInvTail a (haI.trans ha)
  let S (a : ℝ) : E[a] →L[ℝ] E[a] :=
    if ha : a₁ ≤ a then (S₀ a ha).comp (graphJoinRealProjection a) else 0
  have hS (a : ℝ) (ha : a₁ ≤ a) : ‖S a‖ ≤ 1 := by
    rw [show S a = (S₀ a ha).comp (graphJoinRealProjection a) by simp only [S, dite_eq_left ha]]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (hS₀ a ha) (norm_graphJoinRealProjection_le a) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _))
  have hSr (a : ℝ) (ha : a₁ ≤ a) (F : E[a]) : S a (J[a] F) = J[a] (S a F) := by
    have he := graphJoinRealProjection_reflection F
    simp only [S, dite_eq_left ha, ContinuousLinearMap.comp_apply, he.1, ← hS₀r a ha, he.2]
  have hSn (a : ℝ) (ha : a₁ ≤ a) (F : E[a]) (hF : J[a] F = -F) : S a F = 0 := by
    simp only [S, dite_eq_left ha, ContinuousLinearMap.comp_apply,
      graphJoinRealProjection_eq_zero_of_reflection_neg hF, map_zero]
  have hPair (a : ℝ) (ha : a₁ ≤ a) (F : E[a])
      (test : weightedLevelCompactTests (Ioi a ×ˢ Ω)) :=
    projected_inverse_pairing
      (weightedFourierSourceReciprocal_even (t := a) (levelDelayLog h δ) (ae_of_all _ hplus))
      (joint_hermitian_ae_weightedLevelTestFourier (test : ST → ℝ) ν[a])
      (fun F ↦ hPair₀ a ha F test) F
  have hTail (a : ℝ) (ha : a₁ ≤ a) :=
    hBranch a (haB.trans ha) (S a) (hS a ha) (hSr a ha) (hSn a ha) (by
      intro F test l r
      simp only [l, r, S, dite_eq_left ha]
      exact hPair a ha F test)
  choose _ V₀' comm E₀ Q₀ G₀ J₀ P₀ R₀ hgraph hQ hVrep hRep hWeak _ hComm hE₀ _
    hDecay hJ hP _ _ hSmall hFix hSum hUnique hX hHigh _ hReal hCorrectedPair hCorrected _
    using hTail
  let g (a : ℝ) (F : E[a]) := (temporalPhysicalCutoffCoefficient geom.χ₁).applyCutoff
    (fun z ↦ (minus z)⁻¹ • S a F z)
  let V (a : ℝ) (F : E[a]) := if ha : a₁ ≤ a then V₀' a ha F else 0
  let Q (a : ℝ) : L[a] →L[ℝ] L[a] := if ha : a₁ ≤ a then Q₀ a ha else 0
  let G (a : ℝ) : L[a] →L[ℝ] (L[a] × L[a]) := if ha : a₁ ≤ a then G₀ a ha else 0
  let R (a : ℝ) : L[a] →L[ℝ] L[a] := if ha : a₁ ≤ a then R₀ a ha else 0
  let E₁ (a : ℝ) (u : L[a]) := if ha : a₁ ≤ a then E₀ a ha (graphJoinSourceEquiv a u) else 0
  have hlin (a : ℝ) (ha : a₁ ≤ a) :=
    signed_temporal_branch_linearity hs ht hA hδ.le (ha₁ a ha) geom.χ₁
      (fun x ↦ Complex.ext (Complex.conj_re _) (by rw [Complex.conj_im, geom.input_real, neg_zero]))
      (S a) (hSr a ha) (hSn a ha) (V₀' a ha)
      (fun F ↦ (hVrep a ha F).1) (fun F ↦ (hVrep a ha F).2.1) (hRep a ha) (hWeak a ha)
  have hpos (a : ℝ) (ha : a₁ ≤ a) :
      ∀ᵐ x ∂μ[a], 0 < H x.1 ∧ H x.1 < 1 ∧ 0 < plus x := by
    rw [backwardSourceMeasure_eq_sourceTailMeasure]
    exact ae_weighted_join_source_pos (t := t) (K := K) (C_b := C_b) hs hh hh₁ hδ (ha₁ a ha)
  let decode (a : ℝ) (u : L[a]) := sourceDecode H f plus u
  let z (a : ℝ) (u : L[a]) := backwardDecode U 0 (G a (Q a u)).1
  let E₂ (a : ℝ) (u : L[a]) := joinWavePotential H (fun x ↦ (χ x : ℂ))
    (fun s _ ↦ (V₀ s : ℂ)) (fun s x ↦ (W₀ (s, x) : ℂ)) (z a u)
  have hDecodeJ (a : ℝ) (ha : a₁ ≤ a) (u : L[a]) :
      decode a (J₀ a ha u) =ᵐ[μ[a]] E₁ a u := by
    simpa only [E₁, dite_eq_left ha, decode, f, hplusEq] using hJ a ha u
  have hDecodeP (a : ℝ) (ha : a₁ ≤ a) (u : L[a]) :
      decode a (P₀ a ha u) =ᵐ[μ[a]] E₂ a u := by
    simpa only [E₂, z, Q, G, dite_eq_left ha, decode, f, hplusEq, U, χ, geom] using hP a ha u
  have hQrep (a : ℝ) (ha : a₁ ≤ a) (u : L[a]) :
      Q a u =ᵐ[μ[a]] backwardEncode U 1 (joinBackwardSource geom.ρ h δ (decode a u)) := by
    simpa only [Q, dite_eq_left ha, decode, f, hplusEq, U, geom] using hQ a ha u
  have hRealE₁ (a : ℝ) (ha : a₁ ≤ a) (w : L[a]) :
      E₁ a (JB[a] w) =ᵐ[μ[a]] ref (E₁ a w) := by
    have hGraph := hgraph a ha
    have hcoeffa := hcoeff a ((le_max_left _ _).trans (haBranch.trans (haB.trans ha)))
    have hQcomm := graphJoin_complement_reflection hplus geom.kernel_even geom.kernel_real U (Q a)
      (hQrep a ha)
    have hPcomm (u : L[a]) : P₀ a ha (JB[a] u) = JB[a] (P₀ a ha u) := by
      have hz : z a (JB[a] u) =ᵐ[μ[a]] ref (z a u) := by
        dsimp only [z]
        rw [hQcomm u]
        simpa only [G, dite_eq_left ha, U] using
          (backwardWaveGraph_reflection hh hδ ht hlim (hlog a ha) bδ[p] hB hd hGraph (Q a u)).1
      have hp := graphJoin_potential_reflection hh hδ ht hlim (hlog a ha) hχc hD₀ hD₁ hcoeffa
        (G a (Q a u)).1 (G a (Q a (JB[a] u))).1 hz
      apply sourceDecode_injective_ae (f := f) (hpos a ha)
      have hpr : ref (E₂ a u) =ᵐ[μ[a]] ref (decode a (P₀ a ha u)) :=
        ae_backward_iff.mpr (reflect_congr (ae_backward_iff.mp (hDecodeP a ha u).symm))
      have hd : decode a (JB[a] (P₀ a ha u)) =ᵐ[μ[a]] ref (decode a (P₀ a ha u)) :=
        signed_sourceDecode_reflection hplus (P₀ a ha u)
      exact (hDecodeP a ha _).trans (hp.trans (hpr.trans hd.symm))
    have hJneg (u : L[a]) (hu : JB[a] u = -u) : J₀ a ha u = 0 := by
      let e := graphJoinSourceEquiv a u
      let enc := weightedTemporalJoinSourceEncode (K := K) (C_b := C_b) hs ht hh hh₁ hδ (ha₁ a ha)
      have he : J[a] e = -e := (graphJoinSourceEquiv_reflection_neg_iff u).mpr hu
      have hencNeg : J[a] (enc e) = -(enc e) := by
        rw [← weightedTemporalJoinSourceEncode_reflection hs ht hh hh₁ hδ (ha₁ a ha) e, he]
        have hn := weightedTemporalJoinSourceEncode_smul_add (C := C_b) (K := K) hs ht hh hh₁ hδ
          (ha₁ a ha) (-1) 0 e e
        simp only [neg_one_smul, zero_smul, add_zero] at hn
        exact hn
      obtain ⟨hg, hv⟩ := (hlin a ha).2.2.2 (enc e) hencNeg
      have hz : joinGraphLowError geom.ψ geom.ρ h δ (-bδ[p]) B d
          (curry W₀) β βt dInf WInf (g a (enc e)) (V₀' a ha (enc e)) =ᵐ[μ[a]] 0 :=
        graphJoin_low_error_eq_zero geom.ψ geom.ρ _ _ _ _
          (ae_backward_iff.mpr hg) (ae_backward_iff.mpr hv)
      have herr := ((hE₀ a ha e).2.symm.trans (hComm a ha e).2)
      have hz' : E₁ a u =ᵐ[μ[a]] 0 := by
        rw [show E₁ a u = E₀ a ha e by simp only [E₁, dite_eq_left ha, e]]
        exact ae_backward_iff.mpr (herr.trans (ae_backward_iff.mp hz))
      apply sourceDecode_injective_ae (f := f) (hpos a ha)
      exact (hDecodeJ a ha u).trans (hz'.trans (by
        filter_upwards [Lp.coeFn_zero ℂ 2 μ[a]] with x hx
        simp only [sourceDecode, hx, Pi.zero_apply, smul_zero]))
    have hEcomm := neumann_error_commutes_of_eigenspaces (JB[a]) (J₀ a ha + P₀ a ha) (R₀ a ha)
      (fun x ↦ by
        apply (graphJoinSourceEquiv a).injective
        rw [graphJoinSourceEquiv_backwardReflection, graphJoinSourceEquiv_backwardReflection]
        exact jointConjReflection_involutive ν[a] (graphJoinSourceEquiv a x))
      (fun x hx ↦ (backward_fixed_iff _).mpr
        (hReal a ha x ((backward_fixed_iff x).mp hx)).1)
      (fun x hx ↦ by
        change JB[a] (J₀ a ha x + P₀ a ha x) = -(J₀ a ha x + P₀ a ha x)
        rw [hJneg x hx, zero_add, ← hPcomm, hx, map_neg])
      (hFix a ha) (hUnique a ha) (hSum a ha) w
    have hJcomm : J₀ a ha (JB[a] w) = JB[a] (J₀ a ha w) := by
      change J₀ a ha (JB[a] w) + P₀ a ha (JB[a] w) =
        JB[a] (J₀ a ha w + P₀ a ha w) at hEcomm
      rw [map_add, hPcomm] at hEcomm
      exact add_right_cancel hEcomm
    have hd : decode a (JB[a] (J₀ a ha w)) =ᵐ[μ[a]] ref (decode a (J₀ a ha w)) :=
      signed_sourceDecode_reflection hplus (J₀ a ha w)
    rw [← hJcomm] at hd
    exact (hDecodeJ a ha _).symm.trans (hd.trans
      (ae_backward_iff.mpr (reflect_congr (ae_backward_iff.mp (hDecodeJ a ha w)))))
  have hEq (a : ℝ) (ha : a₁ ≤ a) (F : L[a]) :
      decode a (R a F) =ᵐ[μ[a]] decode a F - (E₁ a (R a F) + E₂ a (R a F)) := by
    have hr : R a F = F - (J₀ a ha + P₀ a ha) (R a F) := by
      simpa only [R, dite_eq_left ha] using hFix a ha F
    have hsub : decode a (R a F) =ᵐ[μ[a]]
        decode a F - decode a ((J₀ a ha + P₀ a ha) (R a F)) := by
      conv_lhs => rw [hr]
      exact sourceDecode_sub_ae _ _
    refine hsub.trans ?_
    let w := R a F
    filter_upwards [Lp.coeFn_add (J₀ a ha w) (P₀ a ha w), hDecodeJ a ha w, hDecodeP a ha w]
      with x hx h₁ h₂
    change decode a F x - decode a ((J₀ a ha + P₀ a ha) w) x =
      decode a F x - (E₁ a w x + E₂ a w x)
    rw [show (J₀ a ha + P₀ a ha) w = J₀ a ha w + P₀ a ha w from rfl, ← h₁, ← h₂]
    simp only [decode, sourceDecode, hx, Pi.add_apply, smul_add]
  have hUniq (a : ℝ) (ha : a₁ ≤ a) (F w : L[a])
      (hw : decode a w =ᵐ[μ[a]] decode a F - (E₁ a w + E₂ a w)) : w = R a F :=
    eq_of_sourceDecode_neumann_eq (hpos a ha) (J₀ a ha) (P₀ a ha)
      ((hSmall a ha).trans (by norm_num)) (E₁ a) (E₂ a) (hDecodeJ a ha) (hDecodeP a ha) hw (hEq a ha F)
  obtain ⟨a₂, ha₂, sel, Vreg, hSel⟩ :=
    hSelect hs ht hA hK hmono (fun i ↦ (le_max_right _ _).trans (hactivation i))
      a₁ haC Ctemporal Creg hCt hCr g V R Q G E₁ hlim hlog hlate
      (fun a ha ↦ by simpa only [G, dite_eq_left ha] using hgraph a ha)
      (fun a ha ↦ hcoeff a ((le_max_left _ _).trans (haBranch.trans (haB.trans ha))))
      hQrep hRealE₁ hEq hUniq (fun a ha ↦ (hlin a ha).1)
      (fun a ha r s F F' ↦ by simp only [V, dite_eq_left ha]; exact (hlin a ha).2.1 r s F F')
      (fun a ha F ↦ by simp only [V, dite_eq_left ha]; exact (hlin a ha).2.2.1 F)
      (fun a ha F ↦ by simp only [V, dite_eq_left ha]; exact hRep a ha F)
      (fun a ha F ↦ by simp only [V, dite_eq_left ha]; exact (hVrep a ha F).2.2.2.2)
      (fun a ha F ↦ by simp only [R, dite_eq_left ha]; exact hX a ha F)
      (fun a ha F ↦ by simp only [R, Q, G, dite_eq_left ha]; exact hHigh a ha F)
  refine ⟨a₂, (le_max_left _ _).trans (haBranch.trans (haB.trans ha₂)), ha₁ a₂ ha₂,
    hlog a₂ ha₂, sel, Vreg, S, V, R, Q, G, ?_⟩
  intro a ha U' hlim' plus' minus' f' W decode' X enc raw low Vpot adjoint
  have ha' := ha₂.trans ha
  refine ⟨?_, hQrep a ha', ?_, ?_, hS a ha', hSr a ha', ?_, ?_⟩
  · simpa only [G, dite_eq_left ha'] using hgraph a ha'
  · simpa only [R, decode', f', plus', hplusEq, dite_eq_left ha'] using hReal a ha'
  · simpa only [R, X, f', plus', hplusEq, dite_eq_left ha'] using hX a ha'
  · intro F test
    simpa only [raw, minus', plus', adjoint, Vpot, S, dite_eq_left ha',
      ContinuousLinearMap.comp_apply] using hPair a ha' F test
  intro F u F' input w dw z dz err χ' Epot pre T
  obtain ⟨href, hsel, hv, _, hq, hq', _, _, _⟩ := hSel a ha F
  have hdw : Measurable dw := by
    simpa only [dw, V, dite_eq_left ha'] using (hVrep a ha' input).1
  have hmeas (j : ℤ) (v : L[a]) : Measurable (backwardDecode U j v) :=
    (measurable_backwardTotalWeight (loss := j) fun i _ ↦ measurable_backwardWaveWeight ht hlim i.2).inv.smul
      (Lp.stronglyMeasurable v).measurable
  have hw : Measurable w := by
    let cut := temporalPhysicalCutoffCoefficient geom.χ₁
    have hraw : Measurable (raw input) :=
      (measurable_weightedLevelFrequencyWeight ht hs K (100 * δ) h δ C_b).inv.smul
        (Lp.stronglyMeasurable (S a input)).measurable
    have hconv := measurable_complexConvolution (f := curry cut.kernel) (g := curry (raw input))
      cut.measurable_kernel hraw
    change Measurable (fun x : ST ↦ complexConvolution
      (fun y ↦ (𝓕 geom.χ₁ : 𝓢(Space, ℂ)) y) (fun y ↦ raw input (x.1, y)) x.2) at hconv
    have he : cut.applyCutoff (raw input) = fun x : ST ↦ complexConvolution
        (fun y ↦ (𝓕 geom.χ₁ : 𝓢(Space, ℂ)) y) (fun y ↦ raw input (x.1, y)) x.2 := by
      funext x
      simp only [cut, TemporalFourierCoefficient.applyCutoff, temporalFourierProduct,
        temporalPhysicalCutoffCoefficient, one_mul, zero_mul, zero_add]
    change Measurable (cut.applyCutoff (raw input))
    exact he.symm ▸ hconv
  refine ⟨href, hsel, hv, hw, hdw, hmeas 0 _, hmeas 1 _, ?_, ?_, ?_, ?_⟩
  · simp only [dw, V, dite_eq_left ha']
    exact hRep a ha' input
  · simp only [dw, V, dite_eq_left ha']
    exact hWeak a ha' input
  · simpa only [raw, input, enc, minus', adjoint, Vpot, Ω, decode', f', plus', hplusEq, plus,
      F', u, R, dite_eq_left ha'] using! hCorrectedPair a ha' F
  obtain ⟨hwLp, hdwLp, hlowNorm⟩ := (hVrep a ha' input).2.2.2.2
  obtain ⟨hzLp, hdzLp, hhighNorm⟩ := hHigh a ha' F
  refine ⟨hwLp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [dw, V, dite_eq_left ha'] using hdwLp
  · simp only [dw, V, dite_eq_left ha']
    exact hlowNorm
  · simpa only [T, z, u, G, Q, R, dite_eq_left ha'] using hzLp
  · simpa only [T, dz, u, G, Q, R, dite_eq_left ha'] using hdzLp
  · simpa only [T, z, dz, U', u, G, Q, R, X, f', plus', hplusEq, dite_eq_left ha']
      using hhighNorm
  · simpa only [decode', f', plus', hplusEq, plus, err, w, low, geom, raw, minus', dw, Epot, χ',
      z, U', input, enc, F', u, R, Q, G, V, dite_eq_left ha'] using! hCorrected a ha' F
  · intro n
    have he : comm a ha' F' =ᵐ[sourceTailMeasure a] err := by
      simp only [err, dw, V, dite_eq_left ha']
      exact (hComm a ha' F').2
    exact (hDecay a ha' F' n).congr he
  · simpa only [pre, w, low, raw, dw, z, dz, input, F', u, g, dite_eq_left (ha₁ a ha')] using hq
  · simpa only [pre, w, low, raw, dw, z, dz, input, F', u, g, dite_eq_left (ha₁ a ha')] using hq'

end Selection

end NLW
