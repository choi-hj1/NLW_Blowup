module

public import NLW.Acoustic.GraphJoinNeumannError
public import NLW.Acoustic.GraphJoinSelectionAssembly
public import NLW.Scalar.JoinWaveSolution

import NLW.Acoustic.GraphInverseTestedLow
import NLW.Scalar.JoinFullMoments
import NLW.Scalar.SliceMeasurable
import NLW.Scalar.BackwardWaveOrthogonal

/-! # Signed correction for the regular graph join -/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff ENNReal FourierTransform SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "E[" a "]" => Lp ℂ 2 (sourceTailMeasure a)
local notation "ν[" a "]" => (volume.restrict (Ioi a) : Measure ℝ)
local notation "J[" a "]" => jointConjReflection (ν[a])
local notation "μ[" a "]" => backwardSourceMeasure a
local notation "L[" a "]" => Lp ℂ 2 μ[a]
local notation "dx" => (volume : Measure Space)
local notation "L²" => Lp ℂ 2 dx

variable {h δ C_b a₀ t₀ : ℝ}
variable {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
variable {β βt : Fin 3 → ℝ → ℝ} {dInf : Fin 3 → Fin 3 → ℝ → ℝ} {WInf : ℝ → ℝ}

local notation "H" => sourceScheduleScale h δ

local notation "bδ[" p "]" => graphTrialDensityRate p δ

/-- On a common tail, the forward adjoint at shift `-b` supplies the low field
and velocity. The backward graph keeps rate `b`. Both error estimates use the
same forward tables, cutoffs and encoded source, so the decoded Neumann
identity has the signed graph error and the exact terminal potential. -/
theorem RegularGraphTrial.exists_joinGeometry_signed_correction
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
    let χ := fun x : Space ↦ (geom.ψ x).re
    let hc := contDiff_backwardHalfDivergenceShift hB (-bδ[p])
    ∃ (ε : ℕ → ℝ) (aMoment Ttemporal Ctemporal : ℝ) (delay : ℕ → ℝ)
      (D Derror Cpot : ℝ),
      (∀ i, ε i ∈ Ioc (0 : ℝ) 1) ∧ a₀ ≤ aMoment ∧ aMoment ≤ Ttemporal ∧ 0 ≤ Ctemporal ∧
      (∀ i, b₀ i ≤ delay i) ∧ 0 ≤ D ∧ 0 ≤ Derror ∧ 0 ≤ Cpot ∧
      let Ccomm := joinUniformCommConstant geom.ψ D Ctemporal
      let Cweighted := joinUniformCommConstant geom.ψ Derror Ctemporal
      0 ≤ Ccomm ∧ 0 ≤ Cweighted ∧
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
      ∃ a₁ ≥ max a₀ Ttemporal, ∃ ha₁ : 0 ≤ a₁, ∃ hLate : Real.log h / δ < a₁,
      ∀ a (ha : a₁ ≤ a),
        let f := smoothLevelLimit (100 * δ) (δ / 32) A t
        let plus := sourcePlusWeight (sourceActiveLevels _ hs) K
          (smoothStageIncrement A t δ) (fun s ↦ (100 * δ) * s) H C_b
        let minus := weightedLevelFrequencyWeight hs t K (100 * δ) h δ C_b
        let W := sourceTemporalWeightedProfile hs t K (100 * δ) h δ (2 * C_b)
        let U := backwardWaveWeight h δ (100 * δ) A t
        let enc := weightedTemporalJoinSourceEncode (K := K) (C_b := C_b)
          hs ht hh hh₁ hδ (ha₁.trans ha)
        let Vpot := fun z : ST ↦ W₀ z + H z.1 ^ (-2 : ℤ) * V₀ z.1
        let adjoint := weightedLevelWaveAdjoint (Ioi a ×ˢ Ω) (V := Vpot) hB hc hd
        ∀ (S : E[a] →L[ℝ] E[a]), ‖S‖ ≤ 1 →
        (∀ F, S (J[a] F) = J[a] (S F)) →
        (∀ F, J[a] F = -F → S F = 0) →
        let wF := fun (F : E[a]) z ↦ (minus z)⁻¹ • S F z
        (∀ F (p : weightedLevelCompactTests (Ioi a ×ˢ Ω)),
          let l := fun z ↦ wF F z * conj (weightedLevelTestFourier (adjoint p) z)
          let r := fun z ↦ (weightedFourierSourceReciprocal (levelDelayLog h δ) plus z • F z) *
            conj (weightedLevelTestFourier (p : ST → ℝ) z)
          Integrable l (sourceTailMeasure a) ∧ Integrable r (sourceTailMeasure a) ∧
          (∫ z, (l z).re ∂sourceTailMeasure a) = ∫ z, (r z).re ∂sourceTailMeasure a) →
        let w := fun F ↦ jointSpatialSlice (wF F)
        let q := fun F x ↦ temporalPDECutoff 0 geom.χ₁ (w F x)
        let g := fun F ↦ (temporalPhysicalCutoffCoefficient geom.χ₁).applyCutoff (wF F)
        let decode := sourceDecode H f plus
        let Ltest := backwardWaveEncodedRealLinear (γ := 100 * δ) bδ[p] hB hd hh hδ ht
          (tendsto_atTop_mono (fun i ↦ sub_le_self _ (Real.sqrt_nonneg (A i))) hs) (hLate.trans_le ha)
        let Ztest := backwardWaveEncodedField (γ := 100 * δ) hh hδ ht
          (tendsto_atTop_mono (fun i ↦ sub_le_self _ (Real.sqrt_nonneg (A i))) hs) (hLate.trans_le ha)
        let DtTest := backwardWaveEncodedTimeDerivative (γ := 100 * δ) hh hδ ht
          (tendsto_atTop_mono (fun i ↦ sub_le_self _ (Real.sqrt_nonneg (A i))) hs) (hLate.trans_le ha)
        ∃ (u : E[a] → ℝ → L²) (V comm E₁ : E[a] → ST → ℂ)
          (Q : L[a] →L[ℝ] L[a]) (G : L[a] →L[ℝ] (L[a] × L[a]))
          (J P R : L[a] →L[ℝ] L[a]),
          closure (range (fun w : backwardWaveTestSpace ↦ (Ltest w, (Ztest w, DtTest w)))) =
            (fun y ↦ G y).graph ∧
          (∀ u : L[a], Q u =ᵐ[μ[a]] backwardEncode U 1 (joinBackwardSource geom.ρ h δ (decode u))) ∧
          let z := fun u : L[a] ↦ backwardDecode U 0 (G (Q u)).1
          let Epot := fun u : L[a] ↦ joinWavePotential H (fun x ↦ (χ x : ℂ))
            (fun s _ ↦ (V₀ s : ℂ)) (fun s x ↦ (W₀ (s, x) : ℂ)) (z u)
          (∀ F, Measurable (V F) ∧
            (∀ᵐ x ∂ν[a], q F x =ᵐ[dx] fun ξ ↦ g F (x, ξ)) ∧
            (∀ᵐ x ∂ν[a], u F x =ᵐ[dx] fun ξ ↦ (japaneseBracket ξ ^ (2 : ℕ))⁻¹ • V F (x, ξ)) ∧
            (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
              (∫ x, deriv φ x • backwardBesselLower 2 (q F x)) = -(∫ x, φ x • u F x)) ∧
            MemLp (W 0 (g F)) 2 (sourceTailMeasure a) ∧ MemLp (W 1 (V F)) 2 (sourceTailMeasure a) ∧
            lpNorm (W 0 (g F)) 2 (sourceTailMeasure a) + lpNorm (W 1 (V F)) 2 (sourceTailMeasure a) ≤ Ctemporal * ‖F‖) ∧
          (∀ F : E[a], J[a] F = F →
            let src := jointSpatialSlice (sourceHnegOneProfile (fun z ↦
              weightedFourierSourceReciprocal (levelDelayLog h δ) plus z • F z))
            ∀ (p : ST → ℂ) (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p),
              tsupport p ⊆ Ioi a ×ˢ Ω →
              (∫ x in Ioi a, backwardBesselReconstruct 0 (w F x)
                (backwardTestWave_schwartzSlice hB hc hd hp hpc x)) =
              ∫ x in Ioi a, physicalHnegOneSlice (src x) (weightedPhysicalTestSlice p hp hpc x) -
                backwardBesselReconstruct (-2)
                  (backwardBesselCoefficient (-2)
                    (Wconst x + (((H x ^ (2 : ℕ))⁻¹ * V₀ x : ℝ) : ℂ)) (Vprofile x)
                    (backwardBesselLower 2 (w F x))) (weightedPhysicalTestSlice p hp hpc x)) ∧
            (∀ u, Measurable (comm u) ∧ comm u =ᵐ[sourceTailMeasure a]
              joinGraphLowError geom.ψ geom.ρ h δ (-bδ[p]) B d (curry W₀) β βt dInf WInf (g (enc u)) (V (enc u))) ∧
            (∀ u, Measurable (E₁ u) ∧ comm u =ᵐ[sourceTailMeasure a] E₁ u) ∧
            (∀ u, MemLp (joinedErrorProfile H f (E₁ u)) 2 (sourceTailMeasure a) ∧
              lpNorm (joinedErrorProfile H f (E₁ u)) 2 (sourceTailMeasure a) ≤
                (Cweighted * Real.log (H a)⁻¹ ^ (-(3 / 4) : ℝ)) *
                  sourceX0 (sourceTailMeasure a) H plus (decode u)) ∧
            (∀ u n, scalarTailDecay H japaneseBracket n a volume (comm u)) ∧
            (∀ u, decode (J u) =ᵐ[μ[a]] E₁ (graphJoinSourceEquiv a u)) ∧
            (∀ u, decode (P u) =ᵐ[μ[a]] Epot u) ∧
            ‖J‖ ≤ 4 * (Ccomm * Real.log (H a)⁻¹ ^ (-(3 / 4) : ℝ)) ∧
            ‖P‖ ≤ 2 * (Cpot * H a ^ 2) ∧ ‖J + P‖ < 1 / 2 ∧
            (∀ F, R F = F - (J + P) (R F)) ∧
            HasSum (fun n : ℕ ↦ (-(J + P)) ^ n) R ∧
            (∀ F u, u = F - (J + P) u → u = R F) ∧
            (∀ F, sourceXNorm μ[a] H f plus (R F) ≤ 2 * sourceXNorm μ[a] H f plus F) ∧
            ‖R‖ ≤ 2 ∧
            (∀ F : L[a], joint_hermitian_ae μ[a] F →
              joint_hermitian_ae μ[a] (R F) ∧ joint_hermitian_ae μ[a] (decode (R F))) ∧
            (∀ (F : E[a]) (p : weightedLevelCompactTests (Ioi a ×ˢ Ω)),
              let F' := graphJoinSourceEquiv a (R ((graphJoinSourceEquiv a).symm F))
              let l := fun x ↦ wF (enc F') x * conj (weightedLevelTestFourier (adjoint p) x)
              let r := fun x ↦ decode F' x * conj (weightedLevelTestFourier (p : ST → ℝ) x)
              Integrable l (sourceTailMeasure a) ∧ Integrable r (sourceTailMeasure a) ∧
              (∫ x, (l x).re ∂sourceTailMeasure a) = ∫ x, (r x).re ∂sourceTailMeasure a) ∧
            ∀ F : E[a],
              let u := R ((graphJoinSourceEquiv a).symm F)
              decode u =ᵐ[μ[a]] decode ((graphJoinSourceEquiv a).symm F) -
                (joinGraphLowError geom.ψ geom.ρ h δ (-bδ[p]) B d (curry W₀) β βt dInf WInf
                  (g (enc (graphJoinSourceEquiv a u))) (V (enc (graphJoinSourceEquiv a u))) +
                  Epot u) := by
  intro geom Ω χ hc
  let χin := fun x : Space ↦ (geom.χ₁ x).re
  have hχ : ContDiff ℝ ∞ χ := Complex.reCLM.contDiff.comp geom.ψ.smooth'
  have hχc : HasCompactSupport χ := geom.outer_compact.comp_left Complex.zero_re
  have hχin : ContDiff ℝ ∞ χin := Complex.reCLM.contDiff.comp geom.χ₁.smooth'
  have hχinc : HasCompactSupport χin := geom.input_compact.comp_left Complex.zero_re
  have hχinΩ : tsupport χin ⊆ Ω :=
    (tsupport_comp_subset (g := Complex.re) Complex.zero_re (geom.χ₁ : Space → ℂ)).trans
      geom.input_support
  obtain ⟨hOuter, hInput⟩ := graph.joinGeometry_cutoff_reconstruction hχ hχc hχin hχinc
  have hscale (s : ℝ) (hs : s ∈ Ioi a₀) : H s ∈ Ioc (0 : ℝ) 1 :=
    ⟨mul_pos hh (Real.exp_pos _), (mul_le_of_le_one_right hh.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) (ha₀.trans hs.le)))).trans hh₁⟩
  have hWs : ContDiff ℝ ∞ (uncurry (curry W₀)) := by
    simpa only [uncurry_curry] using hW₀
  let U₁ := fun i (x : ST) ↦ (joinT1JetIndex i).coefficient (-bδ[p]) B d (curry W₀) x.1 x.2
  let U₂ := fun i (x : ST) ↦ joinT2JetSlot (fun j ↦ j.coefficient (-bδ[p]) B d (curry W₀) x.1 x.2) i
  let b₁ := fun i ↦ (joinT1JetIndex i).exteriorConstant (-bδ[p]) β βt dInf WInf
  let b₂ := fun i x ↦ joinT2JetSlot (fun j ↦ j.exteriorConstant (-bδ[p]) β βt dInf WInf x) i
  obtain ⟨hm₁, hm₂, _, _, _⟩ :=
    measurable_joinGraphLowError_coefficients (-bδ[p]) hB hd hWs hβ hβt hdInf hWInf
  obtain ⟨Mcomm, Ncomm, C, envelope, hMcomm, hNcomm, hC, hfirst, hfull, hatom, hi, he, _⟩ :=
    exists_joinGraphLowError_tail_moments hK₀ hscale (-bδ[p]) hBj hBtj hdj hWj
  obtain ⟨ε, aMoment, Ttemporal, Ctemporal, delayLow, Terror, Derror, _, hε,
      haMoment, hMomentTemporal, hCtemporal, hLogTemporal, hdelayLow, _, _, hDerror, hCweighted, hLow⟩ :=
    exists_weighted_level_temporal_join_error (b := -bδ[p]) hh hh₁ hδ hCb ha₀ hK₀
      v m V₀ hWconst hVprofile hV₀ hB₀ hVbound hB hc hd hW₀.continuous.measurable hV
      hmatch hmatchDeriv (fun s x ↦ backwardHalfDivergenceShift_eq_spatial_apply
        (hB.differentiable (by simp)) s x (-bδ[p]))
      (fun s x ↦ fderiv_backwardHalfDivergenceShift_time hB s (-bδ[p]) x) hmetric hW χin hχin hχinc hχinΩ
      hBj hBtj hdj hWj geom.ψ geom.ρ geom.kernel_plateau geom.outer_real geom.kernel_even geom.kernel_real
      b₀ hMcomm hNcomm U₁ U₂ b₁ b₂
      (fun i ↦ (hm₁ i).1) (fun i ↦ (hm₂ i).1) (fun i ↦ (hm₁ i).2) (fun i ↦ (hm₂ i).2)
      C hC (fun i ↦ hfirst (Sum.inl i)) (fun i ↦ hfirst (Sum.inr i))
      (fun i ↦ hfull (Sum.inl i)) (fun i ↦ hfull (Sum.inr i)) envelope hatom hi he
  rw [hInput] at hLow
  obtain ⟨delay, D, Cpot, hdelay, hD, hCpot, hCcomm, hGraph⟩ :=
    exists_graphJoin_neumann_common_tail hCtemporal Ttemporal geom.ρ geom.kernel_plateau
      geom.kernel_even geom.kernel_real
      hχ hχc delayLow bδ[p] hh hh₁ hδ hCb ha₀ hK₀ hB hd hV₀.measurable hW₀
      hβ hβt hdInf hWInf hBj hBtj hdj hWj Bbase dbase hBbase hdbase hB_out hd_out
      hM hell hβc hgc hβjet hgjet hgdjet hsymm helliptic hM₀ hM₁ hVboundTail hWtail
  rw [hOuter] at hCcomm
  refine ⟨ε, aMoment, Ttemporal, Ctemporal, delay, D, Derror, Cpot, hε, haMoment,
    hMomentTemporal, hCtemporal, fun i ↦ (hdelayLow i).trans (hdelay i),
    hD, hDerror, hCpot, hCcomm, hCweighted, ?_⟩
  intro A t K hs ht hA hgap hKzero hK hcap hbudget hmono hactivation hdelayK
  obtain ⟨aGraph, haGraph, haGraph₀, hGraphLate, hTail⟩ :=
    hGraph A t K ht hA hs hmono hactivation hdelayK
  let a₁ := max aGraph Terror
  have hGraph₁ : aGraph ≤ a₁ := le_max_left _ _
  have hError₁ : Terror ≤ a₁ := le_max_right _ _
  have ha₁ : 0 ≤ a₁ := haGraph₀.trans hGraph₁
  refine ⟨a₁, haGraph.trans hGraph₁, ha₁, hGraphLate.trans_le hGraph₁, ?_⟩
  intro a ha f plus minus W U enc Vpot adjoint S hS hSrefl hSneg wF hPair
    w q g decode Ltest Ztest DtTest
  have haLow : max Terror Ttemporal ≤ a :=
    max_le (hError₁.trans ha) ((le_max_right _ _).trans (haGraph.trans (hGraph₁.trans ha)))
  obtain ⟨u, V, E₁, hg, hv, hgr, hvr, _, _, hVrep, hTest, hE₁, _, _, hMem, hNorm, _⟩ :=
    hLow hs ht hA hgap hKzero hK hcap hbudget hmono
      (fun i ↦ (hdelay i).trans (hactivation i)) hdelayK a haLow S hS hSrefl hSneg hPair
  obtain ⟨Q, G, hGraphEq, hQ, hCorrect⟩ := hTail a (hGraph₁.trans ha)
  have hWF (F : E[a]) : Measurable (wF F) :=
    (measurable_weightedLevelFrequencyWeight ht hs K (100 * δ) h δ C_b).inv.smul
      (Lp.stronglyMeasurable (S F)).measurable
  have hgmeas (F : E[a]) : Measurable (g F) := by
    have hconv := measurable_complexConvolution
      (f := curry (temporalPhysicalCutoffCoefficient geom.χ₁).kernel) (g := curry (wF F))
      (temporalPhysicalCutoffCoefficient geom.χ₁).measurable_kernel (hWF F)
    change Measurable (fun x : ST ↦ complexConvolution (fun y ↦ (𝓕 geom.χ₁ : 𝓢(Space, ℂ)) y)
      (fun y ↦ wF F (x.1, y)) x.2) at hconv
    change Measurable (fun x : ST ↦
      (temporalPhysicalCutoffCoefficient geom.χ₁).applyCutoff (wF F) x)
    simpa only [TemporalFourierCoefficient.applyCutoff, temporalFourierProduct,
      temporalPhysicalCutoffCoefficient, one_mul, zero_mul, zero_add] using hconv
  obtain ⟨comm, J, P, R, hcomm, hdecay, hJ, hP, hJnorm, hPnorm, hsmall,
      hR, hSum, hUnique, hX, hRnorm, hReal, _⟩ :=
    hCorrect g V (fun F ↦ ⟨hgmeas F, (hVrep F).1⟩) hg hv hgr hvr
      (fun F ↦ (hVrep F).2.2.2.2)
  rw [hOuter] at hcomm hJnorm
  have hEq (F : E[a]) : comm F =ᵐ[sourceTailMeasure a] E₁ F :=
    (hcomm F).2.trans (hE₁ F).2.symm
  have hplus : weightedLevelFrequencyWeight hs t K (100 * δ) h δ C_b⁻¹ = plus := rfl
  have hf : sourceFullExponent (sourceActiveLevels _ hs) (smoothStageIncrement A t δ)
      (fun x ↦ (100 * δ) * x) = f :=
    funext (sourceFullExponent_eq_smoothLevelLimit ht hs (100 * δ) δ)
  refine ⟨u, V, comm, E₁, Q, G, J, P, R, hGraphEq, hQ, hVrep, hTest, hcomm,
    fun F ↦ ⟨(hE₁ F).1, hEq F⟩, ?_, hdecay, ?_, hP, hJnorm, hPnorm, hsmall,
    hR, hSum, hUnique, hX, hRnorm, hReal, ?_, ?_⟩
  · intro F
    simpa only [hf, hplus] using And.intro (hMem F) (hNorm F)
  · intro F
    refine (hJ F).trans ?_
    let e : E[a] := graphJoinSourceEquiv a F
    exact (congrArg (fun μ ↦ comm e =ᵐ[μ] E₁ e)
      (backwardSourceMeasure_eq_sourceTailMeasure a)).mpr (hEq e)
  · intro F p F' l r
    have hlog (x : ℝ) (hx : x ∈ Ioi a) : 1 < Real.log (H x)⁻¹ :=
      hLogTemporal x (((le_max_right _ _).trans haLow).trans_lt hx)
    have hInput : (fun x ↦ weightedFourierSourceReciprocal (levelDelayLog h δ) plus x •
        enc F' x) =ᵐ[sourceTailMeasure a] decode F' := by
      simpa only [hf, hplus] using graphJoin_weighted_input_decode_ae (Cb := C_b) (K := K)
        hs ht hh hh₁ hδ (ha₁.trans ha) hlog F'
    obtain ⟨hl, hr, htest⟩ := hPair (enc F') p
    have hr' := hInput.mono fun x hx ↦ congrArg
      (fun y : ℂ ↦ y * conj (weightedLevelTestFourier (p : ST → ℝ) x)) hx
    exact ⟨hl, hr.congr hr', htest.trans (integral_congr_ae
      (hr'.mono fun _ hx ↦ congrArg Complex.re hx))⟩
  · intro F u
    have hfix : u = (graphJoinSourceEquiv a).symm F - (J + P) u := hR _
    have hsub : decode u =ᵐ[μ[a]] decode ((graphJoinSourceEquiv a).symm F) -
        decode ((J + P) u) := by
      conv_lhs => rw [hfix]
      exact sourceDecode_sub_ae _ _
    refine hsub.trans ?_
    let e := graphJoinSourceEquiv a u
    let err := joinGraphLowError geom.ψ geom.ρ h δ (-bδ[p]) B d (curry W₀) β βt dInf WInf
      (g (enc e)) (V (enc e))
    have hrep : comm e =ᵐ[μ[a]] err :=
      (congrArg (fun μ ↦ comm e =ᵐ[μ] err)
        (backwardSourceMeasure_eq_sourceTailMeasure a)).mpr (hcomm e).2
    filter_upwards [Lp.coeFn_add (J u) (P u), hJ u, hP u, hrep] with x hadd hj hp hx
    have hsum : (J + P) u = J u + P u := rfl
    have hdecodeSum : decode ((J + P) u) x = decode (J u) x + decode (P u) x := by
      simp only [hsum, decode, sourceDecode, hadd, Pi.add_apply, smul_add]
    change decode (J u) x = comm e x at hj
    change decode (P u) x = _ at hp
    change decode ((graphJoinSourceEquiv a).symm F) x - decode ((J + P) u) x =
      decode ((graphJoinSourceEquiv a).symm F) x - (err x + _)
    rw [hdecodeSum, hj, hp, hx]

end NLW
