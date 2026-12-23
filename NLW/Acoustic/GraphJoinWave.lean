module

public import NLW.Acoustic.GraphJoinCutoff
public import NLW.Scalar.JoinWaveNeumann

import NLW.Scalar.JoinWaveIteration
import NLW.Scalar.SmoothSchedule

/-! # The complementary wave fields of the regular graph join -/

public section

noncomputable section

open Filter MeasureTheory Set FourierTransform
open scoped ContDiff ENNReal SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "L[" a "]" => Lp ℂ 2 (backwardSourceMeasure a)
local notation "E[" a "]" => Lp ℂ 2 (sourceTailMeasure a)
local notation "Decay" => fun H n a u ↦ scalarTailDecay H japaneseBracket n a volume u

private theorem coeLp_measure_cast_ae {μ ν : Measure ST} (hμ : μ = ν) (F : Lp ℂ 2 μ) :
    ((cast (congrArg (fun μ : Measure ST ↦ ↥(Lp ℂ 2 μ)) hμ) F : Lp ℂ 2 ν) : ST → ℂ) =ᵐ[μ] (F : ST → ℂ) := by
  subst ν
  rfl

private theorem measurable_backwardDecode_lp {a h δ γ : ℝ} {A t : ℕ → ℝ}
    (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop) (loss : ℤ) (u : L[a]) :
    Measurable (backwardDecode (backwardWaveWeight h δ γ A t) loss u) :=
  (measurable_backwardTotalWeight (loss := loss) fun p _ ↦
    measurable_backwardWaveWeight ht hA p.2).inv.smul (Lp.stronglyMeasurable u).measurable

/-- A common late start for the backward inverse, the cutoff symbols, and the
source correction. The error operator supplied by the low branch enters through
its comparison estimate. The complementary field and velocity are both obtained
from the same corrected input to the physical graph inverse. -/
theorem exists_late_graphJoinWave_of_physical_bounds
    {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
    (b : ℝ) (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (Bbase : ℝ → Space) (dbase : Fin 3 → Fin 3 → ℝ → ℝ) {K₀ : Set Space}
    (hBbase : ContDiff ℝ ∞ Bbase) (hdbase : ∀ i j, ContDiff ℝ ∞ (dbase i j))
    (hK : IsCompact K₀) (hB_out : ∀ s x, x ∉ K₀ → B (s, x) = Bbase s)
    (hd_out : ∀ i j s x, x ∉ K₀ → d i j (s, x) = dbase i j s)
    {a₀ M ell : ℝ} (hM : 0 ≤ M) (hell : 0 < ell)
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
    {h δ : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ)
    (ρ : 𝓢(Space, ℂ)) (hρ : (ρ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1)
    (hρeven : Function.Even ρ) (hρreal : ∀ x, (ρ x).im = 0)
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {V₀ : ℝ → ℝ} (hV₀ : Measurable V₀) {W₀ : ST → ℝ} (hW₀ : Measurable W₀)
    {M₀ M₁ Ccomm : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hCcomm : 0 ≤ Ccomm)
    (hV : ∀ s ∈ Ioi a₀, ‖V₀ s‖ ≤ M₀)
    (hW : ∀ s ∈ Ioi a₀, ContDiff ℝ 8 (fun x ↦ W₀ (s, x)) ∧
      ∀ n : ℕ, n ≤ 8 → ∀ x, ‖iteratedFDeriv ℝ n (fun y ↦ W₀ (s, y)) x‖ ≤ M₁)
    {Jβ Jg : ℕ → ℝ} (hJβ : ∀ n, 0 ≤ Jβ n) (hJg : ∀ n, 0 ≤ Jg n)
    (hβgrow : ∀ s ∈ Ioi a₀, ∀ i n x,
      ‖iteratedFDeriv ℝ n (fun y ↦ B (s, y) i - Bbase s i) x‖ ≤
        Jβ n * sourceScheduleScale h δ s ^ (-(n : ℝ) / 2))
    (hggrow : ∀ s ∈ Ioi a₀, ∀ i j n x,
      ‖iteratedFDeriv ℝ n (fun y ↦ d i j (s, y) - dbase i j s) x‖ ≤
        Jg n * sourceScheduleScale h δ s ^ (-(n : ℝ) / 2))
    (ψ : 𝓢(Space, ℂ)) (delay₀ : ℕ → ℝ) :
    ∃ (aStar : ℝ) (delay : ℕ → ℝ) (Creg : ℝ),
      a₀ ≤ aStar ∧ 0 < aStar ∧ (∀ i, delay₀ i ≤ delay i) ∧ 0 ≤ Creg ∧
      ∀ (A t K : ℕ → ℝ) (Cplus : ℝ) (ht : ∀ i, 0 < t i),
        (∀ i, 0 ≤ A i) → ∀ hlim : Tendsto A atTop atTop,
        let starts := fun i ↦ A i - Real.sqrt (A i)
        ∀ hstarts : Tendsto starts atTop atTop,
          Monotone starts → (∀ i, delay i ≤ starts i) → 1 ≤ Cplus →
          (∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ starts i) →
          ∃ a₁ ≥ aStar, ∃ hlate : Real.log h / δ < a₁, ∀ (a : ℝ) (ha : a₁ ≤ a),
          let H := sourceScheduleScale h δ
          let levels := sourceActiveLevels starts hstarts
          let Δ := smoothStageIncrement A t δ
          let f₀ := fun s ↦ 100 * δ * s
          let f := sourceFullExponent levels Δ f₀
          let expo := smoothLevelLimit (100 * δ) (δ / 32) A t
          let plus := sourcePlusWeight levels K Δ f₀ H Cplus
          let U := backwardWaveWeight h δ (100 * δ) A t
          let decode := fun u : L[a] ↦ sourceDecode H expo plus u
          let Ltest := backwardWaveEncodedRealLinear (γ := 100 * δ) b hB hd hh hδ ht hlim
            (hlate.trans_le ha)
          let Ztest := backwardWaveEncodedField (γ := 100 * δ) hh hδ ht hlim (hlate.trans_le ha)
          let DtTest := backwardWaveEncodedTimeDerivative (γ := 100 * δ) hh hδ ht hlim
            (hlate.trans_le ha)
          ∃ (symbols : JoinWaveTailSymbolBounds ρ h δ a)
            (Q : L[a] →L[ℝ] L[a]) (G : L[a] →L[ℝ] (L[a] × L[a])),
            closure (range (fun w : backwardWaveTestSpace ↦ (Ltest w, (Ztest w, DtTest w)))) =
              (fun y ↦ G y).graph ∧
            (∀ u : L[a], Q u =ᵐ[backwardSourceMeasure a]
              backwardEncode U 1 (joinBackwardSource ρ h δ (decode u))) ∧
            ∀ E₁ : L[a] → ST → ℂ,
              (∀ u, AEStronglyMeasurable (E₁ u) (backwardSourceMeasure a)) →
              (∀ u v, E₁ (u + v) =ᵐ[backwardSourceMeasure a] E₁ u + E₁ v) →
              (∀ (r : ℝ) u, E₁ (r • u) =ᵐ[backwardSourceMeasure a] r • E₁ u) →
              (∀ u, MemLp (joinedErrorProfile H expo (E₁ u)) 2 (backwardSourceMeasure a)) →
              (∀ u, lpNorm (joinedErrorProfile H expo (E₁ u)) 2 (backwardSourceMeasure a) ≤
                (Ccomm * Real.log ((H a)⁻¹) ^ (-(3 / 4 : ℝ))) *
                  sourceX0 (backwardSourceMeasure a) H plus (decode u)) →
              (∀ u, joint_hermitian_ae (backwardSourceMeasure a) (decode u) →
                joint_hermitian_ae (backwardSourceMeasure a) (E₁ u)) →
              let cutoff := terminalGraphCutoff_of_joinWaveSymbols ψ hh symbols
              let v := fun s ↦ 𝓕 (joinWavePhysicalCoefficient H χ V₀ W₀ s)
              ∃ R : L[a] →L[ℝ] L[a], ‖R‖ ≤ 4 ∧ ∀ F : E[a],
                let hμ := backwardSourceMeasure_eq_sourceTailMeasure a
                let u : L[a] := cast (congrArg (fun μ : Measure ST ↦ ↥(Lp ℂ 2 μ)) hμ.symm) F
                let correctedSource : E[a] :=
                  cast (congrArg (fun μ : Measure ST ↦ ↥(Lp ℂ 2 μ)) hμ) (R u)
                let z := backwardDecode U 0 (G (Q (R u))).1
                let dz := backwardDecode U 1 (G (Q (R u))).2
                let Z := fun x : ST ↦ (U 0 x.1 * d4 (H x.1) (japaneseBracket x.2)) • z x
                let DZ := fun x : ST ↦ (U 0 x.1 * (d4 (H x.1) (japaneseBracket x.2) *
                  (japaneseBracket x.2)⁻¹)) • dz x
                sourceXNorm (backwardSourceMeasure a) H expo plus (R u) ≤
                  2 * sourceXNorm (backwardSourceMeasure a) H expo plus u ∧
                Measurable z ∧ Measurable dz ∧
                (MemLp Z 2 (sourceTailMeasure a) ∧ MemLp DZ 2 (sourceTailMeasure a) ∧
                  lpNorm Z 2 (sourceTailMeasure a) + lpNorm DZ 2 (sourceTailMeasure a) ≤
                    (2 * Creg) * sourceXNorm (backwardSourceMeasure a) H expo plus u) ∧
                (∀ᵐ x ∂sourceTailMeasure a, sourceDecode H f plus correctedSource x =
                  sourceDecode H f plus F x - E₁ (R u) x -
                    complexConvolution (v x.1) (fun ξ ↦ z (x.1, ξ)) x.2) ∧
                ∀ n : ℕ, 4 ≤ n →
                  Decay H n a (fun x ↦ (1 - cutoff.ps x - cutoff.es x) •
                    sourceDecode H f plus correctedSource x) →
                  Decay H (n + 1) a z ∧ Decay H n a dz := by
  obtain ⟨aStar, delay, Creg, _, ha₀, haStar, hdelay, hCreg, _, hsol⟩ :=
    exists_joinWaveSolution_neumann_of_physical_bounds b hB hd Bbase dbase hBbase hdbase hK
      hB_out hd_out hM hell hβc hgc hβjet hgjet hgdjet hsymm helliptic hh hh₁ hδ ρ hρ
      hρeven hρreal hχ hχc hV₀ hW₀ hM₀ hM₁ hCcomm hV hW delay₀
  obtain ⟨_, _, _, D₀, D₁, hD₀, hD₁, hcoeff⟩ :=
    exists_joinWavePhysicalPotential_bounds hχ hχc hV₀ hW₀ hM₀ hM₁ hV hW
  refine ⟨aStar, delay, Creg, ha₀, haStar, hdelay, hCreg, ?_⟩
  intro A t K Cplus ht hA hlim starts hstarts hmono hstage hCplus hKdel
  obtain ⟨aWave, haWave, hlate, hwave⟩ :=
    hsol A t K Cplus ht hA hlim hstarts hmono hstage hCplus hKdel
  obtain ⟨aCut, haCut, hcut⟩ := exists_joinWaveTailSymbolBounds ρ hρ hh hδ aWave
  refine ⟨aCut, haWave.trans haCut, hlate.trans_le haCut, ?_⟩
  intro a ha H levels Δ f₀ f expo plus U decode Ltest Ztest DtTest
  obtain ⟨symbols⟩ := hcut a ha
  have haWave' := haCut.trans ha
  have haLog := hlate.trans_le haWave'
  have ha₀' := ha₀.trans (haWave.trans haWave')
  obtain ⟨Q, G, hgraph, hQ, hneumann⟩ := hwave a haWave'
  refine ⟨symbols, Q, G, hgraph, hQ, ?_⟩
  intro E₁ hmeas hadd hsmul hmem hbound hreal cutoff v
  obtain ⟨R, heq, _, hR, hfields⟩ := hneumann E₁ hmeas hadd hsmul hmem hbound hreal
  refine ⟨R, hR, ?_⟩
  intro F hμ u correctedSource z dz Z DZ
  obtain ⟨hX, ⟨hZ, hDZ, hnorm⟩, _, _⟩ := hfields u
  have hz : Measurable z := measurable_backwardDecode_lp ht hlim 0 (G (Q (R u))).1
  have hdz : Measurable dz := measurable_backwardDecode_lp ht hlim 1 (G (Q (R u))).2
  have hu : (u : ST → ℂ) =ᵐ[sourceTailMeasure a] (F : ST → ℂ) :=
    coeLp_measure_cast_ae hμ.symm F
  have htransport {g₁ g₂ : ST → ℂ} (he : g₁ =ᵐ[backwardSourceMeasure a] g₂) :
      g₁ =ᵐ[sourceTailMeasure a] g₂ := hμ ▸ he
  have hcorrected : (R u : ST → ℂ) =ᵐ[sourceTailMeasure a] (correctedSource : ST → ℂ) :=
    htransport (coeLp_measure_cast_ae hμ (R u)).symm
  have hconv := joinWavePotential_eq_convolution_of_terminal hh hδ ht hlim haLog hχc
    hD₀ hD₁ (hcoeff a ha₀') hz hZ
  refine ⟨hX, hz, hdz, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [← backwardSourceMeasure_eq_sourceTailMeasure]
    exact hZ
  · rw [← backwardSourceMeasure_eq_sourceTailMeasure]
    exact hDZ
  · rw [← backwardSourceMeasure_eq_sourceTailMeasure]
    exact hnorm
  · have hf : f = expo :=
      funext (sourceFullExponent_eq_smoothLevelLimit ht hstarts (100 * δ) δ)
    rw [hf]
    filter_upwards [htransport (heq u), hu, hcorrected, hconv] with x he hF hF' hp
    change decode (R u) x = (decode u - (E₁ (R u) +
      joinWavePotential H (fun y ↦ (χ y : ℂ)) (fun s _ ↦ (V₀ s : ℂ))
        (fun s y ↦ (W₀ (s, y) : ℂ)) z)) x at he
    change joinWavePotential H (fun y ↦ (χ y : ℂ)) (fun s _ ↦ (V₀ s : ℂ))
      (fun s y ↦ (W₀ (s, y) : ℂ)) z x =
        complexConvolution (v x.1) (fun ξ ↦ z (x.1, ξ)) x.2 at hp
    rw [← hp]
    simpa only [decode, Pi.sub_apply, Pi.add_apply, ← sub_sub, sourceDecode, hF, hF'] using he
  · exact terminalGraphCutoff_backward_gain_of_physical_jets hB hd Bbase dbase hBbase hdbase
      hK hB_out hd_out hh hδ ht hlim ha₀' haLog b hM hell hβc hgc hβjet hgjet hgdjet hsymm
      helliptic hJβ hJg hβgrow hggrow ψ ρ hρeven hρreal symbols plus Q G hgraph hQ hstarts
      correctedSource (R u) hcorrected

end NLW
