module

public import NLW.Scalar.BackwardTailInverse
public import NLW.Scalar.JoinBackwardOutputs
public import NLW.Scalar.TerminalPotentialSmall

import all NLW.Scalar.BackwardSlope
import Mathlib.Tactic.Ring

/-! # Terminal estimates for the complementary join source -/

public section

noncomputable section

open Filter Set MeasureTheory FourierTransform
open scoped ContDiff ENNReal InnerProductSpace SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Tail" => fun a : ℝ ↦ backwardSourceMeasure a
local notation "LpTail" => fun a : ℝ ↦ Lp ℂ 2 (Tail a)

private def joinPairNegative : ↥backwardWavePairs := ⟨(-1, -4), by simp [backwardWavePairs]⟩
private def joinPairThree : ↥backwardWavePairs := ⟨(3, 16), by simp [backwardWavePairs]⟩

/-- The Fourier transform of the localized physical terminal potential times the field. -/
@[expose] def joinWavePotential (H : ℝ → ℝ) (κ : Space → ℂ) (V₀ W₀ : ℝ → Space → ℂ)
    (z : ST → ℂ) (q : ST) : ℂ :=
  𝓕 (fun x ↦ (κ x * ((H q.1 ^ (-2 : ℤ)) • V₀ q.1 x + W₀ q.1 x)) *
    𝓕⁻ (fun ξ ↦ z (q.1, ξ)) x) q.2

/-- A real localized potential preserves the Hermitian symmetry of the field. -/
theorem joinWavePotential_joint_hermitian_ae {a : ℝ} {z : ST → ℂ}
    (hz : joint_hermitian_ae (backwardSourceMeasure a) z)
    {H : ℝ → ℝ} {κ : Space → ℂ} {V₀ W₀ : ℝ → Space → ℂ}
    (hreal : ∀ s x, (κ x * ((H s ^ (-2 : ℤ)) • V₀ s x + W₀ s x)).im = 0)
    (hmeas : Measurable (joinWavePotential H κ V₀ W₀ z)) :
    joint_hermitian_ae (backwardSourceMeasure a) (joinWavePotential H κ V₀ W₀ z) := by
  rw [backwardSourceMeasure_eq_sourceTailMeasure, sourceTailMeasure] at hz ⊢
  have hz' : joint_hermitian_ae ((volume.restrict (Ioi a)).prod volume)
      (Function.uncurry (fun s ξ ↦ z (s, ξ))) := hz
  apply joint_hermitian_ae.of_ae_slice
    (f := fun s ξ ↦ joinWavePotential H κ V₀ W₀ z (s, ξ)) hmeas
  filter_upwards [hz'.ae_slice] with s hs
  let f : Space → ℂ := fun x ↦ (κ x * ((H s ^ (-2 : ℤ)) • V₀ s x + W₀ s x)) *
    𝓕⁻ (fun ξ ↦ z (s, ξ)) x
  have hf : (fun x ↦ ((f x).re : ℂ)) = f := by
    funext x
    apply Complex.conj_eq_iff_re.mp
    dsimp only [f]
    rw [map_mul, Complex.conj_eq_iff_im.mpr (hreal s x), hs.conj_fourierInv]
  change hermitian_ae (𝓕 f)
  rw [← hf]
  exact hermitian_ae_fourier_ofReal (fun x ↦ (f x).re)

/-- Spatial support and eight derivatives for the two localized coefficients. -/
@[expose] def JoinWavePotentialBounds (S : Set Space) (a D₀ D₁ : ℝ)
    (κ : Space → ℂ) (V₀ W₀ : ℝ → Space → ℂ) : Prop :=
  ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioi a),
    (ContDiff ℝ 8 (fun x ↦ κ x * V₀ s x) ∧ tsupport (fun x ↦ κ x * V₀ s x) ⊆ S ∧
      ∀ n : ℕ, n ≤ 8 → ∀ x, ‖iteratedFDeriv ℝ n (fun y ↦ κ y * V₀ s y) x‖ ≤ D₀) ∧
    (ContDiff ℝ 8 (fun x ↦ κ x * W₀ s x) ∧ tsupport (fun x ↦ κ x * W₀ s x) ⊆ S ∧
      ∀ n : ℕ, n ≤ 8 → ∀ x, ‖iteratedFDeriv ℝ n (fun y ↦ κ y * W₀ s y) x‖ ≤ D₁)

/-- From the last two field estimates, the actual localized potential satisfies
the quadratic terminal estimate, for any baseline. -/
theorem exists_joinWavePotential_sourceX_le {S : Set Space} (hS : IsCompact S)
    {D₀ D₁ Cpair : ℝ} (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁) (hCpair : 0 ≤ Cpair) :
    ∃ Cpot : ℝ, 0 ≤ Cpot ∧
      ∀ {h δ γ a : ℝ} {A t : ℕ → ℝ} (_hh : 0 < h) (_hδ : 0 < δ)
        (_ha : Real.log h / δ < a) (_ht : ∀ i, 0 < t i) (_hA : Tendsto A atTop atTop)
        {κ : Space → ℂ} (_hκ : Measurable κ) {V₀ W₀ : ℝ → Space → ℂ}
        (_hV₀ : Measurable (Function.uncurry V₀)) (_hW₀ : Measurable (Function.uncurry W₀))
        (_hcoeff : JoinWavePotentialBounds S a D₀ D₁ κ V₀ W₀)
        {W : ST → ℝ} (_hW : Measurable W),
        let H := sourceScheduleScale h δ
        let expo := smoothLevelLimit γ (δ / 32) A t
        let U := backwardWaveWeight h δ γ A t
        (∀ᵐ q ∂Tail a, 0 ≤ W q ∧ W q ≤ Real.exp (expo q.1)) →
        ∀ (F : ST → ℂ) (y : LpTail a),
          let z := backwardDecode U 0 y
          (∀ p : ↥backwardWavePairs,
            MemLp (fun q ↦ backwardCoordinateWeight U 0 p q • z q) 2 (Tail a) ∧
            lpNorm (fun q ↦ backwardCoordinateWeight U 0 p q • z q) 2 (Tail a) ≤
              Cpair * sourceX (Tail a) H expo W F) →
          let E := joinWavePotential H κ V₀ W₀ z
          Measurable E ∧ MemLp (sourceX0Profile H W E) 2 (Tail a) ∧
            MemLp (sourceHighProfile H expo E) 2 (Tail a) ∧
            sourceX (Tail a) H expo W E ≤ Cpot * H a ^ 2 * sourceX (Tail a) H expo W F := by
  obtain ⟨Cpot, hCpot, hpot⟩ := exists_terminal_potential_sourceX_le hS hD₀ hD₁ hCpair
  refine ⟨Cpot, hCpot, ?_⟩
  intro h δ γ a A t hh hδ ha ht hA κ hκ V₀ W₀ hV₀ hW₀ hcoeff W hW H expo U hWle F y z hb E
  have hU (p : ℤ × ℤ) (_ : p ∈ backwardWavePairs) : Measurable (U p.2) :=
    measurable_backwardWaveWeight ht hA _
  have hz : Measurable z := ((measurable_backwardTotalWeight hU).inv.smul (Lp.stronglyMeasurable y).measurable)
  have hμ := backwardSourceMeasure_eq_sourceTailMeasure a
  have hWle' : ∀ᵐ q ∂sourceTailMeasure a, 0 ≤ W q ∧ W q ≤ Real.exp (expo q.1) := hμ ▸ hWle
  have hb' (p : ↥backwardWavePairs) :
      MemLp (fun q ↦ backwardCoordinateWeight U 0 p q • z q) 2 (sourceTailMeasure a) ∧
        lpNorm (fun q ↦ backwardCoordinateWeight U 0 p q • z q) 2 (sourceTailMeasure a) ≤
          Cpair * sourceX (sourceTailMeasure a) H expo W F := hμ ▸ hb p
  have h₁ := hb' joinPairNegative
  have h₃ := hb' joinPairThree
  have he (j l : ℤ) (q : ST) : backwardCoordinateWeight U 0 (j, l) q • z q =
      U l q.1 • (japaneseBracket q.2 ^ j • z q) := by
    rw [backwardCoordinateWeight, sub_zero, mul_smul]
  have hz' : Measurable (Function.uncurry (fun s ξ ↦ z (s, ξ))) := by
    convert hz using 1
    rfl
  obtain ⟨hE, _, _, _, hE0, hE1, hn⟩ := hpot hh hδ ha.le ht hA hκ hV₀ hW₀ hz' hcoeff hW hWle' F
    (by simpa only [joinPairNegative, he, sourceTailMeasure] using h₁.1)
    (by simpa only [joinPairNegative, he, sourceTailMeasure] using h₁.2)
    (by simpa only [joinPairThree, he, sourceTailMeasure] using h₃.1)
    (by simpa only [joinPairThree, he, sourceTailMeasure] using h₃.2)
  have hEeq : (fun q : ST ↦ 𝓕 (fun x ↦
      κ x * ((sourceScheduleScale h δ q.1 ^ (-2 : ℤ)) • V₀ q.1 x + W₀ q.1 x) *
        𝓕⁻ (fun ξ ↦ z (q.1, ξ)) x) q.2) = E := by
    funext q
    show _ = joinWavePotential H κ V₀ W₀ z q
    rw [joinWavePotential]
  rw [hEeq] at hE hE0 hE1 hn
  have hp : Measurable E ∧ MemLp (sourceX0Profile H W E) 2 (sourceTailMeasure a) ∧
      MemLp (sourceHighProfile H expo E) 2 (sourceTailMeasure a) ∧
      sourceX (sourceTailMeasure a) H expo W E ≤
        Cpot * H a ^ 2 * sourceX (sourceTailMeasure a) H expo W F := by
    simpa only [sourceTailMeasure, H, expo] using And.intro hE (And.intro hE0 (And.intro hE1 hn))
  change Measurable E ∧ MemLp (sourceX0Profile H W E) 2 (backwardSourceMeasure a) ∧
    MemLp (sourceHighProfile H expo E) 2 (backwardSourceMeasure a) ∧
    sourceX (backwardSourceMeasure a) H expo W E ≤
      Cpot * H a ^ 2 * sourceX (backwardSourceMeasure a) H expo W F
  exact hμ.symm ▸ hp

section Physical

variable {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
variable (b : ℝ) (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
variable (Bbase : ℝ → Space) (dbase : Fin 3 → Fin 3 → ℝ → ℝ) {K₀ : Set Space}
variable (hBbase : ContDiff ℝ ∞ Bbase) (hdbase : ∀ i j, ContDiff ℝ ∞ (dbase i j))
variable (hK : IsCompact K₀) (hB_out : ∀ s x, x ∉ K₀ → B (s, x) = Bbase s)
variable (hd_out : ∀ i j s x, x ∉ K₀ → d i j (s, x) = dbase i j s)
variable {M ell : ℝ} (hM : 0 ≤ M) (hell : 0 < ell)
variable (hsymm : ∀ s x i j, d i j (s, x) = d j i (s, x))
variable {h δ : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ)

local notation "γ₁" => (100 * δ)
local notation "H" => sourceScheduleScale h δ
local notation "Cphy" => backwardPhysicalTestConstant K₀ b M ell
local notation "adjointWave" => backwardTestWave B (backwardHalfDivergenceShift B (-b)) d

include hB hd Bbase dbase hBbase hdbase hK hB_out hd_out hM hell hsymm hh hh₁ hδ in
/-- At the prescribed baseline `100 * δ`, the graph of the physical backward wave
operator gives the regular and potential estimates for the complementary join source.
The cutoff for this graph may depend on the schedule. The constants in the estimates
are uniform on the resulting tails, and the decoded pair satisfies both weak equations.
The spatial bracket and the transforms use Mathlib's cycles convention. -/
theorem exists_joinWaveSolution_terminal_delays (χ : 𝓢(Space, ℂ))
    (hχ : (χ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1)
    (hχeven : Function.Even χ) (hχreal : ∀ x, (χ x).im = 0)
    (a₀ : ℝ) (delay₀ : ℕ → ℝ) {S : Set Space} (hS : IsCompact S)
    {D₀ D₁ : ℝ} (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁) :
    ∃ aStar : ℝ, ∃ delay : ℕ → ℝ, ∃ Creg Cpot : ℝ,
      a₀ ≤ aStar ∧ 0 < aStar ∧ (∀ i, delay₀ i ≤ delay i) ∧ 0 ≤ Creg ∧ 0 ≤ Cpot ∧
      ∀ (A t K : ℕ → ℝ) (C : ℝ) (ht : ∀ i, 0 < t i),
        (∀ i, 0 ≤ A i) → ∀ hlim : Tendsto A atTop atTop,
        let starts := fun i ↦ A i - Real.sqrt (A i)
        ∀ hBtail : Tendsto starts atTop atTop,
          Monotone starts → (∀ i, delay i ≤ starts i) →
          1 ≤ C → (∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ starts i) →
          (∀ s ∈ Ioi a₀, ∀ i, ‖Bbase s i‖ ≤ M) →
          (∀ s ∈ Ioi a₀, ∀ i j, ‖dbase i j s‖ ≤ M ∧ ‖deriv (dbase i j) s‖ ≤ M) →
          (∀ s ∈ Ioi a₀, ∀ i n, n ≤ 7 → ∀ x,
            ‖iteratedFDeriv ℝ n (fun y ↦ B (s, y) i - Bbase s i) x‖ ≤ M) →
          (∀ s ∈ Ioi a₀, ∀ i j n, n ≤ 6 → ∀ x,
            ‖iteratedFDeriv ℝ n (fun y ↦ d i j (s, y) - dbase i j s) x‖ ≤ M) →
          (∀ s ∈ Ioi a₀, ∀ i j n, n ≤ 2 → ∀ x,
            ‖iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ (d i j) (s, y) (1, 0) - deriv (dbase i j) s) x‖ ≤ M) →
          (∀ s ∈ Ioi a₀, ∀ x (η : Fin 3 → ℝ),
            ell * (∑ i, η i ^ 2) ≤ ∑ i, ∑ j, d i j (s, x) * (η i * η j)) →
          ∃ aWave ≥ aStar, ∃ hLate : Real.log h / δ < aWave,
          ∀ (a : ℝ) (ha : aWave ≤ a) (κ : Space → ℂ), Measurable κ →
          ∀ V₀ W₀ : ℝ → Space → ℂ, Measurable (Function.uncurry V₀) →
            Measurable (Function.uncurry W₀) → JoinWavePotentialBounds S a D₀ D₁ κ V₀ W₀ →
          let μ := Tail a
          let expo := smoothLevelLimit γ₁ (δ / 32) A t
          let weights := backwardWaveWeight h δ γ₁ A t
          let plus := sourcePlusWeight (sourceActiveLevels starts hBtail) K
            (smoothStageIncrement A t δ) (fun s ↦ γ₁ * s) H C
          let haLog := hLate.trans_le ha
          let Ltest := backwardWaveEncodedRealLinear (γ := γ₁) b hB hd hh hδ ht hlim haLog
          let Ztest := backwardWaveEncodedField (γ := γ₁) hh hδ ht hlim haLog
          let DtTest := backwardWaveEncodedTimeDerivative (γ := γ₁) hh hδ ht hlim haLog
          ∃ (Q : LpTail a →L[ℝ] LpTail a) (G : LpTail a →L[ℝ] (LpTail a × LpTail a)),
            closure (range (fun w : backwardWaveTestSpace ↦ (Ltest w, (Ztest w, DtTest w)))) =
              (fun y ↦ G y).graph ∧
            (∀ u : LpTail a, Q u =ᵐ[μ]
              backwardEncode weights 1 (joinBackwardSource χ h δ (sourceDecode H expo plus u))) ∧
            ∀ u : LpTail a,
              let src := joinBackwardSource χ h δ (sourceDecode H expo plus u)
              let z := backwardDecode weights 0 (G (Q u)).1
              let v := backwardDecode weights 1 (G (Q u)).2
              let nrm := sourceXNorm μ H expo plus u
              let Z := fun q : ST ↦ (weights 0 q.1 * d4 (H q.1) (japaneseBracket q.2)) • z q
              let DZ := fun q : ST ↦ (weights 0 q.1 * (d4 (H q.1) (japaneseBracket q.2) *
                (japaneseBracket q.2)⁻¹)) • v q
              let E := joinWavePotential H κ V₀ W₀ z
              (MemLp Z 2 μ ∧ MemLp DZ 2 μ ∧ lpNorm Z 2 μ + lpNorm DZ 2 μ ≤ Creg * nrm) ∧
              (Measurable E ∧ MemLp (sourceX0Profile H plus E) 2 μ ∧
                MemLp (sourceHighProfile H expo E) 2 μ ∧
                sourceX μ H expo plus E ≤ Cpot * H a ^ 2 * nrm) ∧
              (joint_hermitian_ae μ u → joint_hermitian_ae μ z ∧ joint_hermitian_ae μ v) ∧
              ∀ ψ : ST → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
                tsupport ψ ⊆ Ioi a ×ˢ (univ : Set Space) →
                (∫ q, ⟪backwardWaveSpatialFourier ψ q, v q⟫_ℂ ∂μ) =
                  -(∫ q, ⟪backwardWaveSpatialFourier (backwardWavePhysicalTimeDerivative ψ) q,
                    z q⟫_ℂ ∂μ) ∧
                (∫ q, ⟪backwardWaveSpatialFourier ψ q, src q⟫_ℂ ∂μ) =
                  ∫ q, ⟪backwardWaveSpatialFourier (adjointWave ψ) q, z q⟫_ℂ ∂μ := by
  obtain ⟨aStar, delay, haStar, _, hdel, hout⟩ :=
    exists_joinBackward_output_delays χ hχ (max a₀ 1) delay₀ hh hh₁ hδ
  obtain ⟨D, hD, hout⟩ := hout 0
  let Cpair := (2 * Cphy) * (1 + D)
  have hCphy := (backwardPhysicalTestConstant_pos K₀ b ell hM).le
  have hCpair : 0 ≤ Cpair :=
    mul_nonneg (mul_nonneg zero_le_two hCphy) (add_nonneg zero_le_one (zero_le_one.trans hD))
  obtain ⟨Cpot, hCpot, hpot⟩ := exists_joinWavePotential_sourceX_le hS hD₀ hD₁ hCpair
  have haStarpos : 0 < aStar := zero_lt_one.trans_le ((le_max_right a₀ 1).trans haStar)
  refine ⟨aStar, delay, 2 * Cpair, Cpot, (le_max_left _ _).trans haStar, haStarpos, hdel,
    mul_nonneg zero_le_two hCpair, hCpot, ?_⟩
  intro A t K C ht hA hlim starts hBtail hmono hstage hC hdelay hβc hgc hβjet hgjet hgdjet helliptic
  obtain ⟨aWave, _, hLate, hInv⟩ :=
    exists_late_backwardWaveSolution_of_physical_bounds b hB hd Bbase dbase hBbase hdbase hK
      hB_out hd_out hM hell hβc hgc hβjet hgjet hgdjet hsymm helliptic hh hδ ht hlim
  have hLate' : Real.log h / δ < max aStar aWave := hLate.trans_le (le_max_right _ _)
  refine ⟨max aStar aWave, le_max_left _ _, hLate', ?_⟩
  intro a ha κ hκ V₀ W₀ hV₀ hW₀ hcoeff μ expo weights plus halog Ltest Ztest DtTest
  have htail : ∀ᵐ q ∂μ, aStar < q.1 :=
    (ae_restrict_mem ((measurableSet_Ioi (a := a)).prod (MeasurableSet.univ (α := Space)))).mono
      fun _ hq ↦ ((le_max_left _ _).trans ha).trans_lt hq.1
  obtain ⟨Q, hQae, _, _, hjoin⟩ :=
    hout A t K γ₁ C ht hA hlim hBtail hmono hstage hC hdelay μ htail
  obtain ⟨G, ⟨_, hgraph, _, hG⟩, _⟩ := hInv a ((le_max_right _ _).trans ha)
  have hU (p : ℤ × ℤ) (_hp : p ∈ backwardWavePairs) : Measurable (weights p.2) :=
    measurable_backwardWaveWeight ht hlim _
  have hpos : ∀ᵐ q ∂μ, ∀ p ∈ backwardWavePairs, 0 < weights p.2 q.1 :=
    ae_backwardWaveWeight_pos_backwardSourceMeasure (γ := γ₁) (A := A) (t := t) hh hδ halog
  have hGbound (p : ↥backwardWavePairs) (x : LpTail a) :
      ‖backwardCoordinate hU hpos (loss := 0) p (G x).1‖ +
        ‖backwardCoordinate hU hpos (loss := 1) p (G x).2‖ ≤
      (2 * Cphy) * ‖backwardCoordinate hU hpos (loss := 1) p x‖ := by
    simp only [norm_backwardCoordinate_eq_lpNorm]
    exact ((hG x).1 p).2.2
  refine ⟨Q, G, hgraph, hQae, ?_⟩
  intro u src z v nrm Z DZ E
  have hreal := (hG (Q u)).2.1
  have hweak := (hG (Q u)).2.2
  have hsrc : backwardDecode weights 1 (Q u) =ᵐ[μ] src := by
    filter_upwards [hQae u, backwardDecode_encode_ae hpos (loss := 1) (F := src)] with q h₁ h₂
    change (backwardTotalWeight weights 1 q)⁻¹ • (Q u) q = src q
    rw [h₁]
    exact h₂
  have hbounds := hjoin G (fun _ ↦ 2 * Cphy) (fun _ ↦ mul_nonneg zero_le_two hCphy) hGbound u
  have hreg : MemLp Z 2 μ ∧ MemLp DZ 2 μ ∧ lpNorm Z 2 μ + lpNorm DZ 2 μ ≤ 2 * Cpair * nrm := by
    obtain ⟨hZ, hDZ, hnorm⟩ := hbounds.1
    refine ⟨hZ, hDZ, ?_⟩
    change lpNorm Z 2 μ + lpNorm DZ 2 μ ≤
      ((2 * Cphy) + (2 * Cphy)) * ((1 + D * H aStar ^ (0 : ℕ)) * nrm) at hnorm
    simpa only [pow_zero, mul_one, Cpair, ← add_mul, ← two_mul, mul_assoc] using hnorm
  refine ⟨hreg, ?_, ?_, ?_⟩
  · obtain ⟨hplus, hpplus⟩ := measurable_pos_smooth_schedule_thresholdWeight ht hBtail K γ₁ h δ C⁻¹
    have hple : ∀ᵐ q ∂μ, 0 ≤ plus q ∧ plus q ≤ Real.exp (expo q.1) :=
      htail.mono fun q hq ↦ ⟨(hpplus q).le,
        sourcePlusWeight_smooth_le_exp ht hA hBtail hδ.le q (haStarpos.le.trans hq.le)⟩
    refine hpot hh hδ halog ht hlim hκ hV₀ hW₀ hcoeff hplus hple
      (sourceDecode H expo plus u) (G (Q u)).1 ?_
    intro p
    have hp := hbounds.2 p
    refine ⟨hp.1, ?_⟩
    have hn := hp.2.2
    change lpNorm (fun q ↦ backwardCoordinateWeight weights 0 p q • z q) 2 μ +
      lpNorm (fun q ↦ backwardCoordinateWeight weights 1 p q • v q) 2 μ ≤
        (2 * Cphy) * ((1 + D * H aStar ^ (0 : ℕ)) * nrm) at hn
    change lpNorm (fun q ↦ backwardCoordinateWeight weights 0 p q • z q) 2 μ ≤ Cpair * nrm
    exact (le_add_of_nonneg_right lpNorm_nonneg).trans
      (by simpa only [pow_zero, mul_one, Cpair, mul_assoc] using hn)
  · intro hu
    apply hreal
    have hf : joint_hermitian_ae μ (sourceDecode H expo plus u) := hu.sourceDecode_plusWeight
    have hsrcH := hf.joinBackwardSource hχeven hχreal h δ
    have hcongr {f g : ST → ℂ} (hf' : joint_hermitian_ae μ f) (hfg : f =ᵐ[μ] g) :
        joint_hermitian_ae μ g := by
      change joint_hermitian_ae (backwardSourceMeasure a) f at hf'
      change f =ᵐ[backwardSourceMeasure a] g at hfg
      change joint_hermitian_ae (backwardSourceMeasure a) g
      rw [backwardSourceMeasure_eq_sourceTailMeasure, sourceTailMeasure] at hf' hfg ⊢
      exact hf'.congr hfg
    exact hcongr hsrcH hsrc.symm
  · intro ψ hψ hψc hsupp
    obtain ⟨hDt, hWave⟩ := hweak ψ hψ hψc hsupp
    refine ⟨hDt, ?_⟩
    exact (integral_congr_ae (hsrc.mono fun q hq ↦
      congrArg (fun w ↦ inner ℂ (backwardWaveSpatialFourier ψ q) w) hq)).symm.trans hWave

end Physical

end NLW
