module

public import NLW.Acoustic.GraphJoinSignedCorrection
public import NLW.Scalar.TemporalBranchRepresentative

import NLW.Scalar.JoinWaveSymbols

/-! # Branch estimates for the signed regular graph correction -/

public section

noncomputable section

open Filter FourierTransform Function MeasureTheory Metric Set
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

private theorem integral_smul_congr_on_tail {a : ℝ} {φ : ℝ → ℝ} {f g : ℝ → L²}
    (hφ : tsupport φ ⊆ Ioi a) (he : f =ᵐ[ν[a]] g) :
    (∫ s, φ s • f s) = ∫ s, φ s • g s := by
  have hz (s : ℝ) (hs : s ∉ Ioi a) : φ s = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h ↦ hs (hφ h))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun s hs ↦ show φ s • f s = 0 by rw [hz s hs, zero_smul]),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun s hs ↦ show φ s • g s = 0 by rw [hz s hs, zero_smul])]
  exact integral_congr_ae (he.mono fun s hs ↦ congrArg (φ s • ·) hs)

/-- Transport the low branch's weak time identity to the canonical slices of the
localized field and the order-minus-two velocity. -/
theorem weak_time_identity_jointSpatialSlice {a : ℝ} {g V : ST → ℂ} {q u : ℝ → L²}
    (hq : ∀ᵐ s ∂ν[a], q s =ᵐ[dx] fun ξ ↦ g (s, ξ))
    (hu : ∀ᵐ s ∂ν[a], u s =ᵐ[dx] fun ξ ↦ temporalHnegTwoProfile V (s, ξ))
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
      (∫ s, deriv φ s • backwardBesselLower 2 (q s)) = -(∫ s, φ s • u s))
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφa : tsupport φ ⊆ Ioi a) :
    (∫ s, deriv φ s • backwardBesselLower 2 (jointSpatialSlice g s)) =
      -(∫ s, φ s • jointSpatialSlice (temporalHnegTwoProfile V) s) := by
  have hq' : q =ᵐ[ν[a]] jointSpatialSlice g := hq.mono fun s hs ↦
    Lp.ext (hs.trans (jointSpatialSlice_ae ((Lp.memLp (q s)).ae_eq hs)).symm)
  have hu' : u =ᵐ[ν[a]] jointSpatialSlice (temporalHnegTwoProfile V) := hu.mono fun s hs ↦
    Lp.ext (hs.trans (jointSpatialSlice_ae ((Lp.memLp (u s)).ae_eq hs)).symm)
  have hqLower := hq'.mono fun _ hs ↦ congrArg (backwardBesselLower 2) hs
  rw [← integral_smul_congr_on_tail (tsupport_deriv_subset.trans hφa) hqLower,
    ← integral_smul_congr_on_tail hφa hu']
  exact hweak φ hφ hφc hφa

/-- On a common tail, the temporal adjoint at shift `-b` supplies the low field and
velocity and the backward wave keeps rate `b = graphTrialDensityRate p δ`.
The terminal estimates apply to the same corrected source and closed graph as the
signed Neumann identity. The delays and norm constants are fixed before the schedule. -/
theorem RegularGraphTrial.exists_joinGeometry_signed_correction_with_branch_bounds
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
      (D Derror Cpot Creg : ℝ),
      (∀ i, ε i ∈ Ioc (0 : ℝ) 1) ∧ a₀ ≤ aMoment ∧ aMoment ≤ Ttemporal ∧ 0 ≤ Ctemporal ∧
      (∀ i, b₀ i ≤ delay i) ∧ 0 ≤ D ∧ 0 ≤ Derror ∧ 0 ≤ Cpot ∧ 0 ≤ Creg ∧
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
        let T := fun (j : ℕ) (u : ST → ℂ) (x : ST) ↦
          (U 0 x.1 * (d4 (H x.1) (japaneseBracket x.2) * (japaneseBracket x.2)⁻¹ ^ j)) • u x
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
          (∀ F : E[a], Nonempty (TemporalBranchRepresentative a (g F) (V F))) ∧
          (∀ (F : E[a]) (φ : ℝ → ℝ),
            ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
            (∫ x, deriv φ x • backwardBesselLower 2 (jointSpatialSlice (g F) x)) =
              -(∫ x, φ x • jointSpatialSlice (temporalHnegTwoProfile (V F)) x)) ∧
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
            (∀ F : E[a],
              let u := R ((graphJoinSourceEquiv a).symm F)
              let Z := T 0 (z u)
              let DZ := T 1 (backwardDecode U 1 (G (Q u)).2)
              MemLp Z 2 (sourceTailMeasure a) ∧ MemLp DZ 2 (sourceTailMeasure a) ∧
                lpNorm Z 2 (sourceTailMeasure a) + lpNorm DZ 2 (sourceTailMeasure a) ≤
                  (2 * Creg) * sourceXNorm μ[a] H f plus ((graphJoinSourceEquiv a).symm F)) ∧
            ‖R‖ ≤ 2 ∧
            (∀ F : L[a], joint_hermitian_ae μ[a] F →
              joint_hermitian_ae μ[a] (R F) ∧ joint_hermitian_ae μ[a] (decode (R F))) ∧
            (∀ (F : E[a]) (p : weightedLevelCompactTests (Ioi a ×ˢ Ω)),
              let F' := graphJoinSourceEquiv a (R ((graphJoinSourceEquiv a).symm F))
              let l := fun x ↦ wF (enc F') x * conj (weightedLevelTestFourier (adjoint p) x)
              let r := fun x ↦ decode F' x * conj (weightedLevelTestFourier (p : ST → ℝ) x)
              Integrable l (sourceTailMeasure a) ∧ Integrable r (sourceTailMeasure a) ∧
              (∫ x, (l x).re ∂sourceTailMeasure a) = ∫ x, (r x).re ∂sourceTailMeasure a) ∧
            (∀ F : E[a],
              let u := R ((graphJoinSourceEquiv a).symm F)
              decode u =ᵐ[μ[a]] decode ((graphJoinSourceEquiv a).symm F) -
                (joinGraphLowError geom.ψ geom.ρ h δ (-bδ[p]) B d (curry W₀) β βt dInf WInf
                  (g (enc (graphJoinSourceEquiv a u))) (V (enc (graphJoinSourceEquiv a u))) +
                  Epot u)) ∧
            ∀ F : E[a],
              let u := R ((graphJoinSourceEquiv a).symm F)
              decode (graphJoinSourceEquiv a u) =ᵐ[sourceTailMeasure a]
                fun x ↦ decode F x - E₁ (graphJoinSourceEquiv a u) x -
                  complexConvolution (𝓕 (joinWavePhysicalCoefficient H χ V₀ W₀ x.1))
                    (fun ξ ↦ z u (x.1, ξ)) x.2 := by
  intro geom Ω χ hc
  have hχ : ContDiff ℝ ∞ χ := Complex.reCLM.contDiff.comp geom.ψ.smooth'
  have hχc : HasCompactSupport χ := geom.outer_compact.comp_left Complex.zero_re
  obtain ⟨hχm, hVm, hWm, D₀, D₁, hD₀, hD₁, hcoeff⟩ :=
    exists_joinWavePhysicalPotential_bounds hχ hχc hV₀.measurable hW₀.continuous.measurable
      hM₀ hM₁ hVboundTail hWtail
  obtain ⟨aStar, waveDelay, Creg, _, haStar, _, hWaveDelay, hCreg, _, hWave⟩ :=
    exists_joinWaveSolution_terminal_delays bδ[p] hB hd Bbase dbase hBbase hdbase hK₀ hB_out hd_out
      hM hell hsymm hh hh₁ hδ geom.ρ geom.kernel_plateau geom.kernel_even geom.kernel_real
      a₀ b₀ hχc.isCompact hD₀ hD₁
  obtain ⟨ε, aMoment, Ttemporal, Ctemporal, delay, D, Derror, Cpot, hε, hMoment,
    hMomentTemporal, hCtemporal, hDelay, hD, hDerror, hCpot, hCcomm, hCweighted, hCorrection⟩ :=
    graph.exists_joinGeometry_signed_correction p waveDelay hh hh₁ hδ hCb ha₀ hK₀ hB hd hW₀
      hβ hβt hdInf hWInf hBj hBtj hdj hWj Bbase dbase hBbase hdbase hB_out hd_out
      hM hell hβc hgc hβjet hgjet hgdjet hsymm helliptic hM₀ hM₁ hVboundTail hWtail
      v m hWconst hVprofile hV₀ hB₀ hVbound hV hmatch hmatchDeriv hmetric hW
  refine ⟨ε, aMoment, Ttemporal, Ctemporal, delay, D, Derror, Cpot, Creg,
    hε, hMoment, hMomentTemporal, hCtemporal, fun i ↦ (hWaveDelay i).trans (hDelay i),
    hD, hDerror, hCpot, hCreg, hCcomm, hCweighted, ?_⟩
  intro A t K hs ht hA hgap hKzero hK hcap hbudget hmono hactivation hdelayK
  have hlim : Tendsto A atTop atTop :=
    tendsto_atTop_mono (fun i ↦ sub_le_self _ (Real.sqrt_nonneg (A i))) hs
  obtain ⟨aWave, hWaveStar, _, hTerminal⟩ :=
    hWave A t K C_b ht hA hlim hs hmono (fun i ↦ (hDelay i).trans (hactivation i))
      hCb hdelayK hβc hgc hβjet hgjet hgdjet helliptic
  obtain ⟨aCorr, hCorrStart, hCorrPos, hCorrLate, hTail⟩ :=
    hCorrection hs ht hA hgap hKzero hK hcap hbudget hmono hactivation hdelayK
  refine ⟨max aCorr aWave, hCorrStart.trans (le_max_left _ _),
    hCorrPos.trans (le_max_left _ _), hCorrLate.trans_le (le_max_left _ _), ?_⟩
  intro a ha f plus minus W U T enc Vpot adjoint S hS hSrefl hSneg wF hPair
    w q g decode Ltest Ztest DtTest
  have haCorr : aCorr ≤ a := (le_max_left _ _).trans ha
  have haWave : aWave ≤ a := (le_max_right _ _).trans ha
  obtain ⟨u, V, comm, E₁, Qhigh, Ghigh, J, P, Rcorr, hGraph, hQ, hVrep, hTest,
    hComm, hE₁, hMem, hDecay, hJ, hP, hJnorm, hPnorm, hSmall, hR, hSum, hUnique,
    hX, hRnorm, hReal, hPairCorr, hForce⟩ := hTail a haCorr S hS hSrefl hSneg hPair
  have hcoeffa := hcoeff a (haStar.trans (hWaveStar.trans haWave))
  obtain ⟨Qterminal, Gterminal, hTerminalGraph, hTerminalQ, hBounds⟩ :=
    hTerminal a haWave _ hχm _ _ hVm hWm hcoeffa
  have hQeq : Qterminal = Qhigh :=
    ContinuousLinearMap.ext fun F ↦ Lp.ext ((hTerminalQ F).trans (hQ F).symm)
  have hGeq : (fun y ↦ Gterminal y) = fun y ↦ Ghigh y :=
    Function.graph_injective (hTerminalGraph.symm.trans hGraph)
  have hGmap : Gterminal = Ghigh := ContinuousLinearMap.ext (congrFun hGeq)
  subst Qterminal
  subst Gterminal
  refine ⟨u, V, comm, E₁, Qhigh, Ghigh, J, P, Rcorr, hGraph, hQ, hVrep, ?_, ?_, hTest,
    hComm, hE₁, hMem, hDecay, hJ, hP, hJnorm, hPnorm, hSmall, hR, hSum, hUnique,
    hX, ?_, hRnorm, hReal, hPairCorr, hForce, ?_⟩
  · intro F
    obtain ⟨hVmF, hq, hu, hweak, hg, hV, _⟩ := hVrep F
    exact exists_temporal_branch_representative_of_scheduled hs ht hh hδ.le
      (hCorrPos.trans haCorr) hVmF hg hV hq hu hweak
  · intro F
    obtain ⟨_, hq, hu, hweak, _, _, _⟩ := hVrep F
    exact weak_time_identity_jointSpatialSlice hq hu hweak
  · intro F input Z DZ
    have hreg := (hBounds input).1
    have hnorm := mul_le_mul_of_nonneg_left (hX ((graphJoinSourceEquiv a).symm F)) hCreg
    rw [← mul_assoc, mul_comm Creg 2] at hnorm
    refine (congrArg (fun (μ : Measure ST) ↦ MemLp Z 2 μ ∧ MemLp DZ 2 μ ∧
      lpNorm Z 2 μ + lpNorm DZ 2 μ ≤
        (2 * Creg) * sourceXNorm μ[a] H f plus ((graphJoinSourceEquiv a).symm F))
          (backwardSourceMeasure_eq_sourceTailMeasure a)).mp ⟨?_, ?_, ?_⟩
    · simpa only [Z, T, pow_zero, mul_one] using hreg.1
    · simpa only [DZ, T, pow_one] using hreg.2.1
    · simpa only [Z, DZ, T, pow_zero, mul_one, pow_one] using hreg.2.2.trans hnorm

  · intro F input
    let e := graphJoinSourceEquiv a input
    have hz : Measurable (backwardDecode U 0 (Ghigh (Qhigh input)).1) :=
      (measurable_backwardTotalWeight (fun p _ ↦ measurable_backwardWaveWeight ht hlim p.2)).inv.smul
        (Lp.stronglyMeasurable (Ghigh (Qhigh input)).1).measurable
    have hz₄ := (hBounds input).1.1
    let err := joinGraphLowError geom.ψ geom.ρ h δ (-bδ[p]) B d (curry W₀) β βt dInf WInf
      (g (enc e)) (V (enc e))
    let E := joinWavePotential H (fun x ↦ (χ x : ℂ)) (fun s _ ↦ (V₀ s : ℂ))
      (fun s x ↦ (W₀ (s, x) : ℂ)) (backwardDecode U 0 (Ghigh (Qhigh input)).1)
    have he : err =ᵐ[μ[a]] E₁ e :=
      (congrArg (fun μ ↦ err =ᵐ[μ] E₁ e) (backwardSourceMeasure_eq_sourceTailMeasure a)).mpr
        ((hComm e).2.symm.trans (hE₁ e).2)
    have hdecode : decode input =ᵐ[μ[a]] decode ((graphJoinSourceEquiv a).symm F) - (E₁ e + E) :=
      (hForce F).trans (he.mono fun x hx ↦
        congrArg (fun errx ↦ decode ((graphJoinSourceEquiv a).symm F) x - (errx + E x)) hx)
    have hforcing := graphJoin_corrected_forcing_ae (C := C_b) (K := K) hs hh hδ ht hlim
      (hCorrLate.trans_le haCorr) hχc hD₀ hD₁ hcoeffa F input hz hz₄ hdecode
    simpa only [decode, funext (sourceFullExponent_eq_smoothLevelLimit ht hs (100 * δ) δ)]
      using hforcing

end NLW
