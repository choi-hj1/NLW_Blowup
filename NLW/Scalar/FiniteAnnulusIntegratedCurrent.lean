module

public import NLW.Scalar.LogBandDomainPairing
public import NLW.Scalar.PositiveSchwartzDisplacement
public import NLW.Scalar.TwoMeasuresSymbol

import all NLW.Scalar.AdjointPair
import all NLW.Scalar.CarrierCutoff
import all NLW.Scalar.LevelGapCommutator
import all NLW.Scalar.LogBandCurrentDefect
import all NLW.Scalar.NarrowOrderedBracket
import all NLW.Scalar.NarrowActualWeyl
import all NLW.Scalar.NarrowWindowComposition
import all NLW.Scalar.WeylCommutator
import all NLW.Scalar.LogBandDomainPairing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Current tests on fixed positive annuli

The bounded generator on the wider annulus has a quadratic Weyl remainder
before division by the carrier scale. The estimates use absolute shift
moments and apply to measures with an exterior Fourier atom.
-/

public section

namespace NLW

open MeasureTheory Set
open scoped Matrix InnerProductSpace ContDiff FourierTransform

open scoped Topology

local notation "S" => SchwartzMap Space ℂ

/-- The two local Hill products cancel before taking the inverse carrier scale,
also when the generator is multiplied by a real plateau cutoff. -/
theorem finite_annulus_hill_current_zeroth (k V χ Q : ℝ) :
    (χ • complexScaledHillGenerator k V)ᴴ * (Q • hillCurrentMatrix) +
      (Q • hillCurrentMatrix) * (χ • complexScaledHillGenerator k V) = 0 := by
  rw [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, complexScaledHillGenerator_conjTranspose_mul_current,
    smul_comm Q χ, ← smul_add, ← smul_add, neg_add_cancel, smul_zero, smul_zero]

/-- The divided commutator on a bounded wider annulus has a quadratic
Schwartz Taylor remainder with a linear gain in the carrier scale.
The moment measures can contain atoms. -/
theorem memLp_finite_annulus_commutator_remainder
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {H Q F : ℝ} {q f : Space → Space → ℂ} (hH : 0 < H)
    (hq : SemiclassicalWeylBounds H Q q) (hf : SemiclassicalWeylBounds H F f)
    (hq₁ : WeylAmplitudeBounds q 1) (hf₁ : WeylAmplitudeBounds f 1)
    (hμ : Integrable (weylPairMoment 0 0) μ) (hν : Integrable (weylPairMoment 0 0) ν)
    (hm : Integrable (fun p : Space × Space ↦ (‖p.1‖ + ‖p.2‖) ^ 2) (μ.prod ν))
    (v : S) :
    let e := fun x ↦ (H : ℂ)⁻¹ *
      (weylFourierOp μ q (weylFourierOp ν f v) x -
        weylFourierOp ν f (weylFourierOp μ q v) x -
        weylPairIntegral μ ν (fun p y ↦ weylPairPoissonAmplitude q f p y / Complex.I) v x)
    (∀ x, weylFourierOp μ q (weylFourierOp ν f v) x -
      weylFourierOp ν f (weylFourierOp μ q v) x =
      weylPairIntegral μ ν (fun p y ↦ weylPairPoissonAmplitude q f p y / Complex.I) v x +
        weylCommutatorRemainder μ ν q f v x) ∧
    MemLp e 2 volume ∧ lpNorm e 2 volume ≤
      (H * (Q * F / 4) * ∫ p : Space × Space, (‖p.1‖ + ‖p.2‖) ^ 2 ∂(μ.prod ν)) *
        lpNorm (v : Space → ℂ) 2 volume := by
  intro e
  refine ⟨weyl_fourier_commutator_expansion_schwartz hq₁ hf₁ hμ hν v, ?_⟩
  let d (p : Space × Space) (y : Space) := (H : ℂ)⁻¹ *
    (weylPairCommutatorAmplitude q f p y - weylPairPoissonAmplitude q f p y / Complex.I)
  let B (p : Space × Space) := (H * (Q * F / 4)) * (‖p.1‖ + ‖p.2‖) ^ 2
  have hQ := (norm_nonneg _).trans (hq.norm_le 0 0)
  have hF := (norm_nonneg _).trans (hf.norm_le 0 0)
  have hdm : Measurable (Function.uncurry d) :=
    measurable_const.mul ((measurable_weyl_pair_commutator_amplitude hq.measurable
      hf.measurable).sub (measurable_weyl_pair_poisson_div hq hf))
  have hd (p y) : ‖d p y‖ ≤ B p := by
    dsimp only [d, B]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hH.le]
    refine (mul_le_mul_of_nonneg_left (norm_weyl_pair_commutator_sub_poisson_le hq hf p y)
      (inv_nonneg.mpr hH.le)).trans_eq ?_
    field_simp
  have he (x : Space) : e x = weylPairIntegral μ ν d v x := by
    have hc := weyl_fourier_commutator_eq_pairIntegral (μ := μ) (ν := ν) hq.measurable hf.measurable
      v.continuous.measurable hq.norm_le hf.norm_le (v.norm_le_seminorm ℝ) x
    have h₁ : Integrable (fun p : Space × Space ↦
        weylPairCommutatorAmplitude q f p (x - (1 / 2 : ℝ) • (p.1 + p.2)) *
          v (x - (p.1 + p.2))) (μ.prod ν) :=
      integrable_weyl_pair_of_bound
        (measurable_weyl_pair_commutator_amplitude hq.measurable hf.measurable)
        (integrable_const (2 * Q * F))
        (fun p y ↦ by
          refine (norm_sub_le _ _).trans ?_
          simp only [weylComposeAmplitude, norm_mul]
          exact (add_le_add
            (mul_le_mul (hq.norm_le _ _) (hf.norm_le _ _) (norm_nonneg _) hQ)
            (mul_le_mul (hf.norm_le _ _) (hq.norm_le _ _) (norm_nonneg _) hF)).trans_eq (by ring))
        v.continuous.measurable (v.norm_le_seminorm ℝ) x
    have hsize : Integrable (fun p : Space × Space ↦ ‖p.1‖ + ‖p.2‖) (μ.prod ν) :=
      ((integrable_const (1 : ℝ)).add hm).mono' (by fun_prop) (.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        change ‖p.1‖ + ‖p.2‖ ≤ 1 + (‖p.1‖ + ‖p.2‖) ^ 2
        nlinarith only [sq_nonneg (‖p.1‖ + ‖p.2‖ - 1)])
    have h₂ := integrable_weyl_pair_of_bound (μ := μ) (ν := ν) (measurable_weyl_pair_poisson_div hq hf)
      (hsize.const_mul (Q * F * H)) (norm_weyl_pair_poisson_div_le hq hf hH.le)
      v.continuous.measurable (v.norm_le_seminorm ℝ) x
    change (H : ℂ)⁻¹ * (_ - _ - _) = _
    rw [hc, weylPairIntegral, weylPairIntegral, ← integral_sub h₁ h₂, ← integral_const_mul]
    unfold weylPairIntegral
    apply integral_congr_ae
    exact .of_forall fun p ↦ by simp only [d, sub_mul, mul_assoc]
  have hmid : Measurable (fun z : Space × (Space × Space) ↦
      (z.2, z.1 - (1 / 2 : ℝ) • (z.2.1 + z.2.2))) := by fun_prop
  have hin : Measurable (fun z : Space × (Space × Space) ↦ z.1 - (z.2.1 + z.2.2)) := by
    fun_prop
  let K (x : Space) (p : Space × Space) :=
    d p (x - (1 / 2 : ℝ) • (p.1 + p.2)) * v (x - (p.1 + p.2))
  have hK : Measurable (Function.uncurry K) :=
    (hdm.comp hmid).mul (v.continuous.measurable.comp hin)
  obtain ⟨_, hL, hn⟩ := memLp_integral_of_norm_le_parametric_shift
    (σ := μ.prod ν) (K := K) (B := B) (s := fun p ↦ p.1 + p.2)
    (measurable_fst.add measurable_snd) hK
    (by dsimp only [B]; fun_prop) (hm.const_mul (H * (Q * F / 4)))
    (fun _ ↦ by dsimp only [B]; positivity) v.continuous.measurable
    (v.memLp 2 (by norm_num) volume) (fun x p ↦ by
      dsimp only [K]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hd _ _) (norm_nonneg _))
  rw [show e = weylPairIntegral μ ν d v from funext he]
  refine ⟨hL, hn.trans_eq ?_⟩
  simp only [B, integral_const_mul]

/-- A midpoint in the test annulus is separated from any covector beyond
the plateau of a cutoff on a wider annulus. Both the low and high tails
use the same separation radius. -/
theorem finite_annulus_plateau_separation {a b gap : ℝ} {χ : Space → ℝ}
    (hχ : ∀ v, ‖v‖ ∈ Icc (a - gap) (b + gap) → χ v = 1)
    {z : Space} (hz : ‖z‖ ∈ Icc a b) {v : Space} (hv : χ v ≠ 1) :
    gap ≤ ‖z - v‖ := by
  have ho : ‖v‖ ∉ Icc (a - gap) (b + gap) := fun h ↦ hv (hχ v h)
  rw [mem_Icc, not_and_or] at ho
  rcases ho with hl | hr
  · have h := norm_sub_norm_le z v
    linarith only [not_le.mp hl, hz.1, h]
  · have h := norm_sub_norm_le v z
    rw [norm_sub_rev] at h
    linarith only [not_le.mp hr, hz.2, h]

/-- Discarding the order-one term and bounded reciprocal term outside a
wider positive annulus gives a divided tail of order four in the carrier
scale. The product kernel allows an exterior atom in either shift measure. -/
theorem exists_finite_annulus_divided_generator_tail
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {H a b gap Q A D : ℝ} (hH : 0 < H) (hH₁ : H ≤ 1) (hgap : 0 < gap)
    (hb : 0 ≤ b) (hQ : 0 ≤ Q) (hA : 0 ≤ A) (hD : 0 ≤ D)
    {q f r : Space → Space → ℂ} {χ : Space → ℝ}
    (hqm : Measurable (Function.uncurry q)) (hfm : Measurable (Function.uncurry f))
    (hrm : Measurable (Function.uncurry r)) (hχm : Measurable χ)
    (hχ : ∀ z, χ z ∈ Icc (0 : ℝ) 1)
    (hplateau : ∀ v, ‖v‖ ∈ Icc (a - gap) (b + gap) → χ v = 1)
    (hq : ∀ l x, ‖q l x‖ ≤ Q)
    (hf : ∀ l x, ‖f l x‖ ≤ A * (1 + ‖H • x‖))
    (hr : ∀ l x, ‖r l x‖ ≤ D)
    (hs : ∀ l x, q l x ≠ 0 → ‖H • x‖ ∈ Icc a b)
    (hμ : Integrable (fun l : Space ↦ japaneseBracket l ^ (6 : ℕ)) μ)
    (hν : Integrable (fun l : Space ↦ japaneseBracket l ^ (6 : ℕ)) ν) :
    let L := Lp ℂ 2 (volume : Measure Space)
    let e := fun p : Space × Space ↦ fun y : Space ↦
      weylComposeAmplitude q
        (fun l x ↦ ((1 - χ (H • x) : ℝ) : ℂ) * (f l x + r l x)) p.1 p.2 y
    ∃ R : L →L[ℂ] L,
      (∀ u : L, R u =ᵐ[volume] weylPairIntegral μ ν e u) ∧
      ‖H⁻¹ • (R.adjoint + R)‖ ≤
        (2 * Q * (A + D) * (1 + b) * 3 ^ (6 : ℕ) / gap ^ (5 : ℕ)) * H ^ (4 : ℕ) *
          (∫ l, japaneseBracket l ^ (6 : ℕ) ∂μ) *
          (∫ l, japaneseBracket l ^ (6 : ℕ) ∂ν) := by
  have hsum (l x : Space) : ‖f l x + r l x‖ ≤ (A + D) * (1 + ‖H • x‖) := by
    refine (norm_add_le _ _).trans ((add_le_add (hf l x) (hr l x)).trans ?_)
    rw [add_mul]
    exact add_le_add le_rfl (le_mul_of_one_le_right hD (le_add_of_nonneg_right (norm_nonneg (H • x))))
  exact exists_logBand_divided_order_one_tail hH hH₁ hgap hb hQ (add_nonneg hA hD)
    (U := {x | ‖x‖ ∈ Icc a b}) hqm (hfm.add hrm) hχm hχ hq hsum hs
    (fun _ hz ↦ hz.2) (fun _ hz _ hv ↦ finite_annulus_plateau_separation hplateau hz hv) hμ hν

/-- The discarded product cannot come from two exterior atoms, since two
zero shifts put the generator at the test midpoint inside the plateau. -/
theorem finite_annulus_generator_tail_zero_zero
    {H a b gap : ℝ} (hgap : 0 ≤ gap) {q f : Space → Space → ℂ} {χ : Space → ℝ}
    (hplateau : ∀ v, ‖v‖ ∈ Icc (a - gap) (b + gap) → χ v = 1)
    (hs : ∀ l x, q l x ≠ 0 → ‖H • x‖ ∈ Icc a b)
    (y : Space) :
    weylComposeAmplitude q (fun l x ↦ ((1 - χ (H • x) : ℝ) : ℂ) * f l x) 0 0 y = 0 := by
  simp only [weylComposeAmplitude, smul_zero, add_zero, sub_zero]
  by_cases hq : q 0 y = 0
  · rw [hq, zero_mul]
  · have hz := hs _ _ hq
    rw [hplateau _ ⟨(sub_le_self _ hgap).trans hz.1, hz.2.trans (le_add_of_nonneg_right hgap)⟩]
    simp

section HillProduct

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ
local notation "AnnularPair" => PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (volume : Measure Space))
local notation "Op" => AnnularPair →L[ℂ] AnnularPair

/-- For the current Weyl test and a bounded Hill generator on the wider
annulus, the first ordered Weyl bracket is the entire principal term of the
divided adjoint sum. The zeroth products cancel at the operator level. -/
theorem exists_finite_annulus_hill_current_ordered_defect {K : Set Space} (hK : IsCompact K)
    {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) :
    ∃ C ≥ (0 : ℝ), ∀ {q k χ : Space → Space → ℝ} {V H : ℝ}
      {y₀ : Space} {W A : Op}, y₀ ∉ K → 0 < H →
      (∀ y z, q y z ≠ 0 → χ y z = 1) →
      let s := fun y z ↦ q y z • hillCurrentMatrix
      let g := fun y z ↦ χ y z • complexScaledHillGenerator (k y z) V
      (∀ i j, ContDiff ℝ 12 (fun t : Space × Space ↦ s t.1 t.2 i j)) →
      (∀ i j, ContDiff ℝ 12 (fun t : Space × Space ↦ g t.1 t.2 i j)) →
      (∀ n ≤ 12, ∀ t i j, ‖iteratedFDeriv ℝ n (fun x : Space × Space ↦ s x.1 x.2 i j) t‖ ≤
        L) →
      (∀ n ≤ 12, ∀ t i j, ‖iteratedFDeriv ℝ n (fun x : Space × Space ↦ g x.1 x.2 i j) t‖ ≤
        M) →
      (∀ y ∉ K, ∀ z, s y z = s y₀ z) → (∀ y ∉ K, ∀ z, g y z = g y₀ z) →
      RepresentsNarrowWindowWeyl y₀ H s W → RepresentsNarrowWindowWeyl y₀ H g A →
      let f := fun y z ↦ (1 / (2 * Complex.I)) • narrowWindowOrderedBracket s g y z
      ∃ P : Op, RepresentsNarrowWindowWeyl y₀ H (fun y z ↦ (f y z)ᴴ + f y z) P ∧
        ‖H⁻¹ • (A.adjoint.comp W + W.comp A) - P‖ ≤ C * H := by
  refine ⟨16 * narrowWindowOrderedRemainderConstant K * L * M, by
    positivity [narrowWindowOrderedRemainderConstant_nonneg K], ?_⟩
  intro q k χ V H y₀ W A hy₀ hH _ s g hs hg hsJ hgJ hse hge hW hA f
  have hs₁₀ : NarrowWindowSymbolJets K y₀ L s :=
    ⟨fun i j ↦ (hs i j).of_le (by norm_num), fun n hn ↦ hsJ n (by omega), hse⟩
  have hg₁₀ : NarrowWindowSymbolJets K y₀ M g :=
    ⟨fun i j ↦ (hg i j).of_le (by norm_num), fun n hn ↦ hgJ n (by omega), hge⟩
  obtain ⟨W', A', Z, D, hW', hA', hZ, hD, herr⟩ :=
    exists_narrowWindow_ordered_product_bound hK hy₀ hH hL hM hs hg hsJ hgJ hse hge
  change RepresentsNarrowWindowWeyl y₀ H s W' at hW'
  change RepresentsNarrowWindowWeyl y₀ H g A' at hA'
  rw [← hW.unique hW', ← hA.unique hA'] at herr
  have hself : W.adjoint = W := ContinuousLinearMap.isSelfAdjoint_iff'.mp
    (isSelfAdjoint_narrowWindow_weyl hK hH hs₁₀.contDiff hs₁₀.norm_iteratedFDeriv_le
      hse (fun y z ↦ logBand_hillCurrent_hermitian (q y z)) hW)
  have hZjets := hs₁₀.mul hg₁₀ hL hM
  change RepresentsNarrowWindowWeyl y₀ H (s * g) Z at hZ
  have hZa := hZ.adjoint hK hH (by positivity) hZjets
  have hzero : (fun y z ↦ ((s * g) y z)ᴴ + (s * g) y z) = 0 := by
    funext y z
    change (s y z * g y z)ᴴ + s y z * g y z = 0
    rw [Matrix.conjTranspose_mul, logBand_hillCurrent_hermitian (q y z)]
    exact finite_annulus_hill_current_zeroth (k y z) V (χ y z) (q y z)
  have hZsum : Z.adjoint + Z = 0 := by
    apply RepresentsNarrowWindowWeyl.unique _ (RepresentsNarrowWindowWeyl.zero hK y₀ hH)
    have hp := hZa.add hK hZjets.conjTranspose hZjets hZ
    exact hzero ▸ hp
  let β : ℂ := 1 / (2 * Complex.I)
  let D₀ := β • D
  let E := W.comp A - Z - H • D₀
  have hHd : H • D₀ = ((H : ℂ) / (2 * Complex.I)) • D := by
    change (H : ℂ) • (β • D) = _
    rw [smul_smul, show (H : ℂ) * β = (H : ℂ) / (2 * Complex.I) by
      simp only [β, div_eq_mul_inv, one_mul]]
  have hEn : ‖E‖ ≤ 8 * (narrowWindowOrderedRemainderConstant K * H ^ 2 * L * M) := by
    simpa only [E, hHd] using herr
  let p (i j k : Fin 2) := narrowWindowScalarOrderedBracket
    (fun y z ↦ s y z i j) (fun y z ↦ g y z j k)
  have hp (i j k : Fin 2) := narrowWindowScalarOrderedBracket_data hK
    (q := fun y z ↦ s y z i j) (f := fun y z ↦ g y z j k) hy₀ hL hM
    (hs i j) (hg j k) (fun n hn t ↦ hsJ n hn t i j) (fun n hn t ↦ hgJ n hn t j k)
    (fun y hy z ↦ congrArg (fun X : Mat₂ ↦ X i j) (hse y hy z))
    (fun y hy z ↦ congrArg (fun X : Mat₂ ↦ X j k) (hge y hy z))
  obtain ⟨hdc, hdJ, hde⟩ := matrix_sum_entry_jets (g := p)
    (fun i j k ↦ (hp i j k).1) (fun i j k n hn t ↦ (hp i j k).2.1 n hn t)
    (fun i j k ↦ (hp i j k).2.2)
  let d := narrowWindowOrderedBracket s g
  have hd : NarrowWindowSymbolJets K y₀ _ d := ⟨hdc, hdJ, hde⟩
  have hdz : NarrowWindowSymbolJets K y₀ 0 (0 : Space → Space → Mat₂) :=
    NarrowWindowSymbolJets.zero K y₀
  let B := 0 + ‖-β‖ * (2 * (3 * (2 * ((2 : ℝ) ^ 10 * L * M))))
  have hsym : (fun y z ↦ (0 : Space → Space → Mat₂) y z - (-β) • d y z) = f := by
    funext y z
    change (0 : Mat₂) - (-β) • d y z = β • d y z
    rw [neg_smul, sub_neg_eq_add, zero_add]
  have hD₀j : NarrowWindowSymbolJets K y₀ B f := hsym ▸ hdz.sub_smul hd (-β)
  have hD₀ : RepresentsNarrowWindowWeyl y₀ H f D₀ := by
    have ht := (RepresentsNarrowWindowWeyl.zero hK y₀ hH).sub_smul hK hdz hd hD (-β)
    have hn : (-β : ℂ) • D = -(β • D) := neg_smul β D
    rw [hsym, hn, sub_neg_eq_add, zero_add] at ht
    exact ht
  have hD₀ja := hD₀j.conjTranspose
  have hJ₀ : 0 ≤ B := by dsimp only [B]; positivity
  have hD₀a := hD₀.adjoint hK hH hJ₀ hD₀j
  have hPa := hD₀a.add hK hD₀ja hD₀j hD₀
  refine ⟨D₀.adjoint + D₀, hPa, ?_⟩
  have hreal (T : Op) : (H • T).adjoint = H • T.adjoint := by
    change ((H : ℂ) • T).adjoint = (H : ℂ) • T.adjoint
    rw [map_smulₛₗ]; exact congrArg (fun c : ℂ ↦ c • T.adjoint) (Complex.conj_ofReal H)
  have hE : E.adjoint + E =
      A.adjoint.comp W + W.comp A - H • (D₀.adjoint + D₀) := by
    simp only [E, map_sub, ContinuousLinearMap.adjoint_comp, hself, hreal, smul_add]
    have hZneg := eq_neg_of_add_eq_zero_left hZsum
    rw [hZneg]
    abel
  have heq : H⁻¹ • (A.adjoint.comp W + W.comp A) - (D₀.adjoint + D₀) =
      H⁻¹ • (E.adjoint + E) := by
    rw [hE, smul_sub, smul_smul, inv_mul_cancel₀ hH.ne', one_smul]
  rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hH.le)]
  calc
    _ ≤ H⁻¹ * (2 * ‖E‖) := mul_le_mul_of_nonneg_left (by
      simpa only [ContinuousLinearMap.adjoint.norm_map, two_mul] using norm_add_le E.adjoint E)
      (inv_nonneg.mpr hH.le)
    _ ≤ H⁻¹ * (2 * (8 * (narrowWindowOrderedRemainderConstant K * H ^ 2 * L * M))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEn zero_le_two) (inv_nonneg.mpr hH.le)
    _ = _ := by
      field_simp
      ring

/-- The signed Hill current bracket remains the retained principal term
for the full tested product on the weighted domain of the fixed annulus calculation. An exact discarded
right product contributes its norm and the norm of its adjoint, after
division by the physical scale. -/
theorem exists_finite_annulus_hill_domain_ordered_defect {K : Set Space} (hK : IsCompact K)
    {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) :
    ∃ C ≥ (0 : ℝ), ∀ {q k χ : Space → Space → ℝ} {V H : ℝ} {y₀ : Space}
      {W A E : Op} {G : logBandFourierDomain → AnnularPair},
      y₀ ∉ K → 0 < H → (∀ y z, q y z ≠ 0 → χ y z = 1) →
      let s := fun y z ↦ q y z • hillCurrentMatrix
      let g := fun y z ↦ χ y z • complexScaledHillGenerator (k y z) V
      (∀ i j, ContDiff ℝ 12 (fun t : Space × Space ↦ s t.1 t.2 i j)) →
      (∀ i j, ContDiff ℝ 12 (fun t : Space × Space ↦ g t.1 t.2 i j)) →
      (∀ n ≤ 12, ∀ t i j, ‖iteratedFDeriv ℝ n (fun x : Space × Space ↦ s x.1 x.2 i j) t‖ ≤
        L) →
      (∀ n ≤ 12, ∀ t i j, ‖iteratedFDeriv ℝ n (fun x : Space × Space ↦ g x.1 x.2 i j) t‖ ≤
        M) →
      (∀ y ∉ K, ∀ z, s y z = s y₀ z) → (∀ y ∉ K, ∀ z, g y z = g y₀ z) →
      RepresentsNarrowWindowWeyl y₀ H s W → RepresentsNarrowWindowWeyl y₀ H g A →
      (∀ u : logBandFourierDomain, W (G u - A u) = E u) →
      let f := fun y z ↦ (1 / (2 * Complex.I)) • narrowWindowOrderedBracket s g y z
      ∃ B P : Op,
        (∀ u : logBandFourierDomain, W (H⁻¹ • G u) = B u) ∧
        RepresentsNarrowWindowWeyl y₀ H (fun y z ↦ (f y z)ᴴ + f y z) P ∧
        ‖B.adjoint + B - P‖ ≤ C * H + (2 * H⁻¹) * ‖E‖ := by
  obtain ⟨C, hC, hcomp⟩ := exists_finite_annulus_hill_current_ordered_defect hK hL hM
  refine ⟨C, hC, ?_⟩
  intro q k χ V H y₀ W A E G hy₀ hH hχ s g hs hg hsj hgj hse hge hW hA htail f
  obtain ⟨P, hP, hPn⟩ := hcomp hy₀ hH hχ hs hg hsj hgj hse hge hW hA
  have hs' : NarrowWindowSymbolJets K y₀ (L) s :=
    ⟨fun i j ↦ (hs i j).of_le (by norm_num), fun n hn ↦ hsj n (by omega), hse⟩
  have hWself : W.adjoint = W := (logBand_physical_current_domain hK hH hs' hW).2
  let B : Op := H⁻¹ • (W.comp A + E)
  refine ⟨B, P, ?_, hP, ?_⟩
  · intro u
    have he := htail u
    rw [map_sub] at he
    change W ((H⁻¹ : ℝ) • G u) = H⁻¹ • (W (A u) + E u)
    rw [ContinuousLinearMap.map_smul_of_tower, ← he]
    congr 1
    abel
  · have hscaled (X : Op) : (H⁻¹ • X).adjoint = H⁻¹ • X.adjoint := by
      change (((H⁻¹ : ℝ) : ℂ) • X).adjoint = (((H⁻¹ : ℝ) : ℂ) • X.adjoint)
      rw [map_smulₛₗ]
      exact congrArg (fun c : ℂ ↦ c • X.adjoint) (Complex.conj_ofReal _)
    have hsum : B.adjoint + B - P =
        (H⁻¹ • (A.adjoint.comp W + W.comp A) - P) + H⁻¹ • (E.adjoint + E) := by
      simp only [B, hscaled, map_add, ContinuousLinearMap.adjoint_comp, hWself, smul_add]
      abel
    rw [hsum]
    apply (norm_add_le _ _).trans (add_le_add hPn _)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hH.le)]
    calc
      _ ≤ H⁻¹ * (2 * ‖E‖) := mul_le_mul_of_nonneg_left
        (by simpa only [ContinuousLinearMap.adjoint.norm_map, two_mul] using norm_add_le E.adjoint E)
        (inv_nonneg.mpr hH.le)
      _ = _ := by ring

/-- The order-zero matrix in the positive-frequency evolution contributes
the current multiplied by the drift rate. Its ordered product errors have
one power of the carrier scale on a fixed annulus. -/
theorem exists_finite_annulus_lower_current_defect {K : Set Space} (hK : IsCompact K)
    {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) :
    ∃ C ≥ (0 : ℝ), ∀ {q r c χ : Space → Space → ℝ} {H : ℝ} {y₀ : Space} {W A : Op},
      0 < H → (∀ y z, q y z ≠ 0 → χ y z = 1) →
      let s := fun y z ↦ q y z • hillCurrentMatrix
      let g := fun y z ↦ χ y z • positiveHillDriftMatrix (r y z) (c y z)
      NarrowWindowSymbolJets K y₀ L s →
      NarrowWindowSymbolJets K y₀ M g →
      RepresentsNarrowWindowWeyl y₀ H s W → RepresentsNarrowWindowWeyl y₀ H g A →
      ∃ P : Op,
        RepresentsNarrowWindowWeyl y₀ H
          (fun y z ↦ ((r y z - 2 * c y z) * q y z) • hillCurrentMatrix) P ∧
        ‖A.adjoint.comp W + W.comp A - P‖ ≤ C * H := by
  refine ⟨16 * narrowWindowProductConstant K * L * M, by
    positivity [narrowWindowProductConstant_nonneg K], ?_⟩
  intro q r c χ H y₀ W A hH hχ s g hs hg hW hA
  have hZjet := hs.mul hg hL hM
  obtain ⟨Z, hZ⟩ := exists_narrowWindow_representative hK hH (by positivity)
    hZjet.contDiff hZjet.norm_iteratedFDeriv_le hZjet.eq_exterior
  have hE := norm_narrowWindow_matrix_product_le hK hH hL hM hs.contDiff hg.contDiff
    hs.norm_iteratedFDeriv_le hg.norm_iteratedFDeriv_le hs.eq_exterior hg.eq_exterior
    hW hA hZ
  have hself : W.adjoint = W := ContinuousLinearMap.isSelfAdjoint_iff'.mp
    (isSelfAdjoint_narrowWindow_weyl hK hH hs.contDiff hs.norm_iteratedFDeriv_le hs.eq_exterior
      (fun y z ↦ logBand_hillCurrent_hermitian (q y z)) hW)
  change RepresentsNarrowWindowWeyl y₀ H (s * g) Z at hZ
  have hZa := hZ.adjoint hK hH (by positivity) hZjet
  have hP := hZa.add hK hZjet.conjTranspose hZjet hZ
  have hsym : (fun y z ↦ ((s * g) y z)ᴴ + (s * g) y z) =
      fun y z ↦ ((r y z - 2 * c y z) * q y z) • hillCurrentMatrix := by
    funext y z
    change (s y z * g y z)ᴴ + s y z * g y z = _
    rw [Matrix.conjTranspose_mul, logBand_hillCurrent_hermitian (q y z)]
    by_cases hq₀ : q y z = 0
    · simp only [s, hq₀, mul_zero, zero_smul, Matrix.zero_mul, add_zero]
    · have hgg : g y z = positiveHillDriftMatrix (r y z) (c y z) := by
        simp only [g, hχ y z hq₀, one_smul]
      rw [hgg]
      simp only [s, Matrix.mul_smul, Matrix.smul_mul, ← smul_add,
        positiveHillDriftMatrix_current, smul_smul, mul_comm (q y z)]
  refine ⟨Z.adjoint + Z, hsym ▸ hP, ?_⟩
  let R := W.comp A - Z
  have heq : A.adjoint.comp W + W.comp A - (Z.adjoint + Z) = R.adjoint + R := by
    simp only [R, map_sub, ContinuousLinearMap.adjoint_comp, hself]
    abel
  rw [heq]
  calc
    _ ≤ 2 * ‖R‖ := by
      simpa only [ContinuousLinearMap.adjoint.norm_map, two_mul] using norm_add_le R.adjoint R
    _ ≤ _ := (mul_le_mul_of_nonneg_left hE zero_le_two).trans_eq (by ring)

/-- Freezing the two time phases in the Cartesian Weyl bracket gives the
spatial Hamilton bracket of the torus phase space. -/
theorem torus_ray_bracket_eq_frozen_basis_sum
    {k Q : TorusRayPhase Space → ℝ} {phase : TorusPhase} {y z : Space}
    (hk : DifferentiableAt ℝ k (phase, y, z)) (hq : DifferentiableAt ℝ Q (phase, y, z)) :
    let q := fun v : Space × Space ↦ Q (phase, v)
    let f := fun v : Space × Space ↦ k (phase, v)
    let e := EuclideanSpace.basisFun (Fin 3) ℝ
    (∑ j, (fderiv ℝ f (y, z) (0, e j) * fderiv ℝ q (y, z) (e j, 0) -
      fderiv ℝ f (y, z) (e j, 0) * fderiv ℝ q (y, z) (0, e j))) =
      torusRayBracket k Q (phase, y, z) := by
  intro q f e
  have h (g : TorusRayPhase Space → ℝ) (hg : DifferentiableAt ℝ g (phase, y, z))
      (v : Space × Space) :
      fderiv ℝ (fun p : Space × Space ↦ g (phase, p)) (y, z) v =
        fderiv ℝ g (phase, y, z) (0, v) := by
    have hl := hasFDerivAt_prodMk_right (𝕜 := ℝ) phase (y, z)
    exact congrArg (fun L : Space × Space →L[ℝ] ℝ ↦ L v)
      (hg.hasFDerivAt.comp (y, z) hl).fderiv
  have hinner (x v : Space) :
      (∑ j, ⟪v, e j⟫_ℝ * ⟪x, e j⟫_ℝ) = ⟪x, v⟫_ℝ := by
    rw [← e.sum_inner_mul_inner x v]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm (e j) v, mul_comm]
  simp only [q, f, h _ hk, h _ hq, ← torus_ray_inner_baseGrad, ← torus_ray_inner_fiberGrad,
    Finset.sum_sub_distrib, torusRayBracket, hinner]

/-- On the fixed annulus the first Hill correction is the negative current
frequency symbol weighted by the actual torus Hamilton derivative. -/
theorem finite_annulus_hill_ordered_bracket
    {k Q : TorusRayPhase Space → ℝ} {phase : TorusPhase} {y z : Space} {V : ℝ}
    {χ : Space → ℝ} {U : Set Space} {gap : ℝ} (hgap : 0 < gap)
    (hk : DifferentiableAt ℝ k (phase, y, z)) (hq : DifferentiableAt ℝ Q (phase, y, z))
    (hk₀ : k (phase, y, z) ≠ 0)
    (hs : ∀ x v, Q (phase, x, v) ≠ 0 → v ∈ U)
    (hsep : ∀ v ∈ U, ∀ w, χ w ≠ 1 → gap ≤ ‖v - w‖) :
    let s := fun x v ↦ Q (phase, x, v) • hillCurrentMatrix
    let g := fun x v ↦ χ v • complexScaledHillGenerator (k (phase, x, v)) V
    let first := (1 / (2 * Complex.I)) • narrowWindowOrderedBracket s g y z
    firstᴴ + first = -(torusRayBracket k Q (phase, y, z) •
      hillCurrentFrequencySymbol (k (phase, y, z)) V) := by
  intro s g first
  let q (x v : Space) := Q (phase, x, v)
  let f (x v : Space) := k (phase, x, v)
  have hl := hasFDerivAt_prodMk_right (𝕜 := ℝ) phase (y, z)
  have hq' : DifferentiableAt ℝ (Function.uncurry q) (y, z) :=
    (hq.hasFDerivAt.comp (y, z) hl).differentiableAt
  have hf' : DifferentiableAt ℝ (Function.uncurry f) (y, z) :=
    (hk.hasFDerivAt.comp (y, z) hl).differentiableAt
  have he := logBand_current_ordered_bracket_eq (χ := fun _ v ↦ χ v) (V := V) hq' hf' hk₀
    (logBand_annular_plateau_or_zero hgap hs hsep y z)
  rw [← torus_ray_bracket_eq_frozen_basis_sum hk hq]
  exact he

/-- A physical Weyl current on a fixed annulus acts on the forcing localized
to a wider Fourier plateau up to a fourth-order separated tail. The
estimate uses the physical Weyl representation with its exterior atom. -/
theorem exists_finite_annulus_forcing_tail {K : Set Space} (hK : IsCompact K) :
    ∃ C ≥ (0 : ℝ), ∀ {q : Space → Space → ℝ} {χ : Space → ℝ} {y₀ : Space}
      {H J a b gap : ℝ} {W L : Op},
      0 < H → 0 ≤ J → 0 < gap →
      Measurable χ → (∀ z, χ z ∈ Icc (0 : ℝ) 1) →
      (∀ y z, q y z ≠ 0 → ‖z‖ ∈ Icc a b) →
      (∀ v, ‖v‖ ∈ Icc (a - gap) (b + gap) → χ v = 1) →
      let s := fun y z ↦ q y z • hillCurrentMatrix
      NarrowWindowSymbolJets K y₀ J s →
      RepresentsNarrowWindowWeyl y₀ H s W →
      (∀ u i, (𝓕 ((L u) i) : Lp ℂ 2 (volume : Measure Space)) =ᵐ[volume]
        fun x ↦ (χ ((2 * Real.pi * H) • x) : ℂ) * (𝓕 (u i) : Lp ℂ 2 (volume : Measure Space)) x) →
      ‖W - W.comp L‖ ≤ C * J * (H / gap) ^ (4 : ℕ) := by
  obtain ⟨C, hC, htail⟩ := exists_logBand_physical_forcing_tail hK
  refine ⟨C, hC, ?_⟩
  intro q χ y₀ H J a b gap W L hH hJ hgap hχm hχ hs hp s hj hW hL
  exact htail (U := {z | ‖z‖ ∈ Icc a b}) hH hJ hgap hχm hχ hs
    (fun _ hz _ hv ↦ finite_annulus_plateau_separation hp hz hv) hj hW hL

end HillProduct

/-- The first row of the actual compact physical test paired with the upper
row of `J Op(Q)` on a Schwartz velocity slice. The carrier derivative and
its cutoff and metric errors are evaluated on the original Fourier row. -/
theorem integral_positive_displacement_annular_current_of_compact_test
    {μ ρ ν σ : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    {a : ℝ} {d q : ℝ → Space → Space → ℂ} {r qt : Space → Space → ℂ}
    {χ : ℝ → ℝ} {h δ l b : ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχb : ∀ t, χ t ∈ Set.Icc (0 : ℝ) 1)
    (hz : ∀ t, t ≤ l → χ t = 0) (ho : ∀ t, b ≤ t → χ t = 1)
    {p : ScalarCoordinates 3 → ℂ} (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p)
    (hd : WeylAmplitudeBounds (d a) 1) (hr : WeylAmplitudeBounds r 0)
    (hq : WeylAmplitudeBounds (q a) 1)
    (hμ : Integrable (weylPairMoment 0 0) μ) (hρ : Integrable (weylPairMoment 0 0) ρ) (hν : Integrable (weylPairMoment 0 0) ν)
    (ht : let w := fun t x ↦ compactPhysicalAngularFourierSlice hp hpc t x
      let v := fun t x ↦ (carrierP χ (carrierScale h δ t) x : ℂ) * w t x
       ∀ x, HasDerivAt (fun t ↦ weylFourierOp ν (q t) (v t) x)
      (weylFourierOp ν qt (v a) x +
        weylFourierOp ν (q a) (fun ξ ↦ deriv (fun t ↦ v t ξ) a) x) a)
    (hrRec : ∀ η y, weylShiftSymbol ρ r y η = metricLogRateSymbol μ ν (d a) (q a) qt y η)
    (hqNonzero : ∀ η y, weylShiftSymbol ν (q a) y η ≠ 0)
    (hqm : Measurable (Function.uncurry qt)) {C : ℝ}
    (hC : ∀ z x, ‖qt z x‖ ≤ C * japaneseBracket x)
    (Q : Space → Space → ℂ) (g : S) :
    let w := fun t x ↦ compactPhysicalAngularFourierSlice hp hpc t x
    let Z := fun t ↦ positiveFrequencyState ν (q t) χ (carrierScale h δ t) (w t)
      (weylFourierDrift μ d w t)
    let v := fun t x ↦ (carrierP χ (carrierScale h δ t) x : ℂ) * w t x
    let test := fun x ↦ star (hillCurrentMatrix 0 1 * weylFourierOp σ Q g x)
    (∫ x, weylFourierDrift μ d (fun t ↦ (Z t).1) a x * test x) =
      ∫ x, (weylFourierOp ν (q a) (Z a).2 x + weylFourierOp ρ r (Z a).1 x +
        (weylFourierOp ν (q a)
          (positiveCutoffDrift μ (carrierScale h δ a) δ χ (d a) (w a)) x +
        metricDriftFactorRemainder μ ρ ν (d a) r (q a) (v a) x)) * test x := by
  intro w Z v test
  have he := ae_positiveFrequencyState_displacement_drift_of_compact_test
    hχ hχb hz ho hp hpc hd hr hq hμ hρ hν ht hrRec hqNonzero hqm hC
  apply integral_congr_ae
  filter_upwards [he] with x hx
  exact congrArg (fun u : ℂ ↦ u * test x) hx

/-- For a smooth compact physical row, the velocity equation tested against
compact tests has exactly the residual of the shifted second-order operator.
The kinetic and potential terms have been moved back to the displacement. -/
theorem integral_positive_velocity_row_of_compact_displacement
    {n : ℕ} {B : Fin n → ScalarCoordinates n → ℝ}
    {g : Fin n → Fin n → ScalarCoordinates n → ℝ}
    {V : ScalarCoordinates n → ℝ} {c : ℝ} {w p : ScalarCoordinates n → ℂ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hsym : ∀ i j, g i j = g j i) (hV : Continuous V)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p) :
    let v := scalarTransport B w
    let f := scalarShiftedOperator B g V c w
    (∫ x, scalarTransport B v x * star (p x)) =
      (∫ x, f x * star (p x)) -
      (∫ x, (scalarDivergenceOperator g w + V • w) x * star (p x)) -
      (2 * (c : ℂ)) * (∫ x, v x * star (p x)) -
      (c : ℂ) ^ 2 * (∫ x, w x * star (p x)) := by
  intro v f
  let L := (((ContinuousLinearMap.mul ℝ ℂ).flip.comp
    (Complex.conjCLE : ℂ →L[ℝ] ℂ)).flip)
  have hv := isTest_transport hB ⟨hw, hwc⟩
  have hdisp {u : ScalarCoordinates n → ℂ} (hu : ContDiff ℝ ∞ u)
      (huc : HasCompactSupport u) :
      Continuous (scalarDivergenceOperator g u + V • u) ∧
        HasCompactSupport (scalarDivergenceOperator g u + V • u) := by
    have hd := isTest_divergence hg ⟨hu, huc⟩
    exact ⟨hd.1.continuous.add (hV.smul hu.continuous), hd.2.add huc.smul_left⟩
  have hweak := positive_velocity_weak_of_adjoint (v := v) (f := f) hB
    hw.continuous.locallyIntegrable hv.1.continuous.locallyIntegrable
    (fun q hq hqc ↦ integral_scalarTransport_pair_eq_neg L hB hw hwc hq hqc)
    (fun q hq hqc ↦ (integral_scalarShiftedOperator_mul_conj_eq V hV hB hg hsym
      hw hwc hq hqc c).symm) p hp hpc (hdisp hp hpc).1 (hdisp hp hpc).2
  have hskew : (∫ x, scalarTransport B v x * star (p x)) =
      -(∫ x, v x * star (scalarTransport B p x)) :=
    integral_scalarTransport_pair_eq_neg L hB hv.1 hv.2 hp hpc
  have hmetric : (∫ x, scalarDivergenceOperator g w x * star (p x)) =
      ∫ x, w x * star (scalarDivergenceOperator g p x) :=
    integral_scalarDivergenceOperator_pair_eq L hg hsym hw hwc hp hpc
  have hM {u q : ScalarCoordinates n → ℂ} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
      (hq : ContDiff ℝ ∞ q) :
      Integrable (fun x ↦ (scalarDivergenceOperator g u x) * star (q x)) ∧
        Integrable (fun x ↦ (V x • u x) * star (q x)) := by
    have hd := isTest_divergence hg ⟨hu, huc⟩
    have hVuc : HasCompactSupport (V • u) := huc.smul_left
    exact ⟨Continuous.integrable_of_hasCompactSupport
      (hd.1.continuous.mul (Complex.continuous_conj.comp hq.continuous)) hd.2.mul_right,
      Continuous.integrable_of_hasCompactSupport
        ((hV.smul hu.continuous).mul (Complex.continuous_conj.comp hq.continuous))
        hVuc.mul_right⟩
  have hM' : (∫ x, (scalarDivergenceOperator g w + V • w) x * star (p x)) =
      ∫ x, w x * star ((scalarDivergenceOperator g p + V • p) x) := by
    have hi₁ : Integrable (fun x ↦ w x * star (scalarDivergenceOperator g p x)) :=
      (hw.continuous.mul (Complex.continuous_conj.comp
        (isTest_divergence hg ⟨hp, hpc⟩).1.continuous)).integrable_of_hasCompactSupport hwc.mul_right
    have hi₂ : Integrable (fun x ↦ w x * star (V x • p x)) :=
      (hw.continuous.mul (Complex.continuous_conj.comp
        (hV.smul hp.continuous))).integrable_of_hasCompactSupport hwc.mul_right
    simp only [Pi.add_apply, Pi.smul_apply', star_add, add_mul, mul_add]
    rw [integral_add (hM hw hwc hp).1 (hM hw hwc hp).2,
      integral_add hi₁ hi₂, hmetric]
    congr 1
    apply integral_congr_ae
    exact .of_forall fun x ↦ by
      simp only [Complex.real_smul, Complex.star_def, map_mul, Complex.conj_ofReal]
      ring
  rw [hskew, hM']
  exact hweak

/-- At a fixed unscaled covector, the actual derivative of a slow test is
the phase derivative with the radial correction from the carrier scale.
Adding the Hamilton bracket of the physical drift gives the torus slow term. -/
theorem deriv_finite_annulus_test_add_bracket
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Q m : TorusRayPhase E → ℝ} {phase : ℝ → TorusPhase}
    {speed : ℝ × ℝ} {h δ t : ℝ} {y ξ : E}
    (hphase : HasDerivAt phase (torusAngularVelocity speed (phase t)) t)
    (hQ : DifferentiableAt ℝ Q (phase t, y, carrierScale h δ t • ξ)) :
    deriv (fun a ↦ Q (phase a, y, carrierScale h δ a • ξ)) t +
      torusRayBracket m Q (phase t, y, carrierScale h δ t • ξ) =
        torusRaySlowDeriv m Q speed δ (phase t, y, carrierScale h δ t • ξ) := by
  have hh := (hasDerivAt_carrierScale h δ t).smul_const ξ
  have hcurve := hphase.prodMk ((hasDerivAt_const t y).prodMk hh)
  have hderiv := (hQ.hasFDerivAt.comp_hasDerivAt t hcurve).deriv
  change deriv (fun a ↦ Q (phase a, y, carrierScale h δ a • ξ)) t = _ at hderiv
  rw [hderiv]
  rw [torusRaySlowDeriv, torusRayTimeDeriv]
  have he : ((torusAngularVelocity speed (phase t), 0, (-δ * carrierScale h δ t) • ξ)
      : TorusRayPhase E) =
      (torusAngularVelocity speed (phase t), 0, 0) -
        δ • (0, 0, carrierScale h δ t • ξ) := by
    simp only [Prod.smul_mk, smul_zero, Prod.mk_sub_mk, sub_zero, zero_sub, smul_smul, neg_mul, neg_smul]
  rw [he, map_sub, map_smul, smul_eq_mul]
  ring

section TimeIntegral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

local notation "Op" => E →L[ℂ] E

omit [CompleteSpace E] in
/-- An order-`h` operator error in a time-dependent current costs order `h`
times the integrated squared energy. The time measure may be restricted to
the support of the test. -/
theorem norm_integral_annular_current_error_le {τ : Measure ℝ}
    {Z : ℝ → E} {R : ℝ → Op} {C h M : ℝ}
    (hZ : MemLp Z 2 τ) (hE : (∫ t, ‖Z t‖ ^ 2 ∂τ) ≤ M)
    (hRm : AEStronglyMeasurable (fun t ↦ R t (Z t)) τ)
    (hC : 0 ≤ C) (hh : 0 ≤ h) (hR : ∀ᵐ t ∂τ, ‖R t‖ ≤ C * h) :
    ‖∫ t, ⟪Z t, R t (Z t)⟫_ℂ ∂τ‖ ≤ C * h * M := by
  have hCh := mul_nonneg hC hh
  have hdom : ∀ᵐ t ∂τ, ‖⟪Z t, R t (Z t)⟫_ℂ‖ ≤ C * h * ‖Z t‖ ^ 2 := by
    filter_upwards [hR] with t ht
    calc
      _ ≤ ‖Z t‖ * ‖R t (Z t)‖ := norm_inner_le_norm _ _
      _ ≤ ‖Z t‖ * (C * h * ‖Z t‖) :=
        mul_le_mul_of_nonneg_left (((R t).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right ht (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by ring
  have hi := hZ.norm.integrable_sq.const_mul (C * h)
  have hj := hi.mono'
    (continuous_inner.comp_aestronglyMeasurable (hZ.aestronglyMeasurable.prodMk hRm)) hdom
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae hj.norm hi hdom).trans ?_)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hE hCh

/-- Integrated error identity for a self-adjoint current on the domain of the
physical generator. The exact error is the derivative and the two generator
products minus the proposed principal operator. The forcing is paired with
the current test before taking its real part. -/
theorem integral_annular_current_with_exact_error
    {a b : ℝ} (hab : a ≤ b) {Z F : ℝ → E} {G : ℝ → E →ₗ.[ℂ] E}
    {W D B P : ℝ → Op} (hdom : ∀ t, Z t ∈ (G t).domain)
    (hZ : ∀ t ∈ uIcc a b, HasDerivAt Z (G t ⟨Z t, hdom t⟩ + F t) t)
    (hW : ∀ t ∈ uIcc a b, HasDerivAt W (D t) t)
    (hself : ∀ t, (W t).adjoint = W t)
    (hB : ∀ t ∈ uIcc a b, W t (G t ⟨Z t, hdom t⟩) = B t (Z t))
    (ha : W a = 0) (hb : W b = 0)
    (hZ₂ : MemLp Z 2 (volume.restrict (Ioc a b)))
    (hO : MemLp (fun t ↦ (D t + B t + (B t).adjoint) (Z t)) 2 (volume.restrict (Ioc a b)))
    (hP : MemLp (fun t ↦ P t (Z t)) 2 (volume.restrict (Ioc a b)))
    (hWF : MemLp (fun t ↦ W t (F t)) 2 (volume.restrict (Ioc a b))) :
    let R := fun t ↦ D t + B t + (B t).adjoint - P t
    (∫ t in a..b, ⟪Z t, P t (Z t)⟫_ℂ) +
        2 * ((∫ t in a..b, ⟪Z t, W t (F t)⟫_ℂ).re : ℂ) =
      -(∫ t in a..b, ⟪Z t, R t (Z t)⟫_ℂ) := by
  intro R
  have hpair := integral_logBand_current_on_domain hab hdom hZ hW hself hB
    (by rw [ha]; simp) (by rw [hb]; simp) hZ₂ hO hWF
  have hR : MemLp (fun t ↦ R t (Z t)) 2 (volume.restrict (Ioc a b)) := hO.sub hP
  have hiP := logBand_integrable_inner hab hZ₂ hP
  have hiR := logBand_integrable_inner hab hZ₂ hR
  have he (t : ℝ) : (D t + B t + (B t).adjoint) (Z t) = P t (Z t) + R t (Z t) := by
    have h : P t + (D t + B t + (B t).adjoint - P t) = D t + B t + (B t).adjoint := by
      abel
    simpa only [R, add_apply] using (congrArg (fun A : Op ↦ A (Z t)) h).symm
  simp_rw [he, inner_add_right] at hpair
  rw [intervalIntegral.integral_add hiP hiR] at hpair
  generalize (∫ t in a..b, ⟪Z t, W t (F t)⟫_ℂ) = w at hpair ⊢
  rw [show (2 : ℂ) * (w.re : ℂ) = w + (starRingEnd ℂ) w from by
    apply Complex.ext
    · simp [two_mul]
    · simp [Complex.mul_im]]
  rw [eq_neg_iff_add_eq_zero] at hpair ⊢
  convert hpair using 1
  abel

/-- A tested evolution with a uniform order-`h` operator error has an
integrated defect bounded linearly by the squared energy. The forcing
pairing remains in the identity with its real coefficient. -/
theorem norm_integral_annular_current_with_exact_error_le
    {a b C h M : ℝ} (hab : a ≤ b) (hC : 0 ≤ C) (hh : 0 ≤ h)
    {Z F : ℝ → E} {G : ℝ → E →ₗ.[ℂ] E}
    {W D B P : ℝ → Op} (hdom : ∀ t, Z t ∈ (G t).domain)
    (hZ : ∀ t ∈ uIcc a b, HasDerivAt Z (G t ⟨Z t, hdom t⟩ + F t) t)
    (hW : ∀ t ∈ uIcc a b, HasDerivAt W (D t) t)
    (hself : ∀ t, (W t).adjoint = W t)
    (hB : ∀ t ∈ uIcc a b, W t (G t ⟨Z t, hdom t⟩) = B t (Z t))
    (ha : W a = 0) (hb : W b = 0)
    (hZ₂ : MemLp Z 2 (volume.restrict (Ioc a b)))
    (hE : (∫ t in Ioc a b, ‖Z t‖ ^ 2) ≤ M)
    (hO : MemLp (fun t ↦ (D t + B t + (B t).adjoint) (Z t)) 2 (volume.restrict (Ioc a b)))
    (hP : MemLp (fun t ↦ P t (Z t)) 2 (volume.restrict (Ioc a b)))
    (hWF : MemLp (fun t ↦ W t (F t)) 2 (volume.restrict (Ioc a b)))
    (hdef : ∀ᵐ t ∂volume.restrict (Ioc a b), ‖D t + B t + (B t).adjoint - P t‖ ≤ C * h) :
    ‖(∫ t in a..b, ⟪Z t, P t (Z t)⟫_ℂ) +
        2 * ((∫ t in a..b, ⟪Z t, W t (F t)⟫_ℂ).re : ℂ)‖ ≤ C * h * M := by
  rw [integral_annular_current_with_exact_error hab hdom hZ hW hself hB ha hb hZ₂ hO hP hWF,
    norm_neg, intervalIntegral.integral_of_le hab]
  exact norm_integral_annular_current_error_le hZ₂ hE (hO.sub hP).aestronglyMeasurable hC hh hdef

omit [CompleteSpace E] in
/-- The integrated forcing tail is controlled by the exact difference
between the current on the full forcing and on the localized forcing. -/
theorem norm_integral_annular_forcing_tail_le {τ : Measure ℝ} {Z F : ℝ → E}
    {W L : ℝ → Op} {ε : ℝ} (hε : 0 ≤ ε)
    (hZ : MemLp Z 2 τ) (hF : MemLp F 2 τ)
    (hWF : MemLp (fun t ↦ W t (F t)) 2 τ)
    (hWLF : MemLp (fun t ↦ W t (L t (F t))) 2 τ)
    (hR : ∀ᵐ t ∂τ, ‖W t - (W t).comp (L t)‖ ≤ ε) :
    ‖∫ t, ⟪Z t, W t (F t)⟫_ℂ - ⟪Z t, W t (L t (F t))⟫_ℂ ∂τ‖ ≤
      ε * ((∫ t, ‖Z t‖ ^ 2 ∂τ) + (∫ t, ‖F t‖ ^ 2 ∂τ)) / 2 := by
  have hm (t : ℝ) : ⟪Z t, W t (F t)⟫_ℂ - ⟪Z t, W t (L t (F t))⟫_ℂ =
      ⟪Z t, (W t - (W t).comp (L t)) (F t)⟫_ℂ := by
    rw [sub_apply, ContinuousLinearMap.comp_apply, inner_sub_right]
  have hin : AEStronglyMeasurable
      (fun t ↦ ⟪Z t, W t (F t)⟫_ℂ - ⟪Z t, W t (L t (F t))⟫_ℂ) τ :=
    (continuous_inner.comp_aestronglyMeasurable (hZ.aestronglyMeasurable.prodMk
      hWF.aestronglyMeasurable)).sub
      (continuous_inner.comp_aestronglyMeasurable (hZ.aestronglyMeasurable.prodMk
        hWLF.aestronglyMeasurable))
  have hd : ∀ᵐ t ∂τ,
      ‖⟪Z t, W t (F t)⟫_ℂ - ⟪Z t, W t (L t (F t))⟫_ℂ‖ ≤
        (ε / 2) * (‖Z t‖ ^ 2 + ‖F t‖ ^ 2) := by
    filter_upwards [hR] with t ht
    rw [hm]
    calc
      _ ≤ ‖Z t‖ * (ε * ‖F t‖) := (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right ht (norm_nonneg _))) (norm_nonneg _))
      _ ≤ _ := by
        nlinarith only [mul_nonneg hε (sq_nonneg (‖Z t‖ - ‖F t‖))]
  have hz := hZ.norm.integrable_sq
  have hf := hF.norm.integrable_sq
  have hi := (hz.add hf).const_mul (ε / 2)
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae (hi.mono' hin hd).norm hi hd).trans_eq ?_)
  rw [integral_const_mul]
  change ε / 2 * (∫ t, ‖Z t‖ ^ 2 + ‖F t‖ ^ 2 ∂τ) = _
  rw [integral_add hz hf]
  ring

/-- Replacing the forcing by its wider localization in the integrated
current balance costs the forcing tail norm times the two squared energies. -/
theorem norm_integral_annular_current_with_localized_forcing_le
    {a b C h M ε : ℝ} (hab : a ≤ b) (hC : 0 ≤ C) (hh : 0 ≤ h) (hε : 0 ≤ ε)
    {Z F : ℝ → E} {G : ℝ → E →ₗ.[ℂ] E}
    {W D B P L : ℝ → Op} (hdom : ∀ t, Z t ∈ (G t).domain)
    (hZ : ∀ t ∈ uIcc a b, HasDerivAt Z (G t ⟨Z t, hdom t⟩ + F t) t)
    (hW : ∀ t ∈ uIcc a b, HasDerivAt W (D t) t)
    (hself : ∀ t, (W t).adjoint = W t)
    (hB : ∀ t ∈ uIcc a b, W t (G t ⟨Z t, hdom t⟩) = B t (Z t))
    (ha : W a = 0) (hb : W b = 0)
    (hZ₂ : MemLp Z 2 (volume.restrict (Ioc a b)))
    (hF₂ : MemLp F 2 (volume.restrict (Ioc a b)))
    (hE : (∫ t in Ioc a b, ‖Z t‖ ^ 2) ≤ M)
    (hO : MemLp (fun t ↦ (D t + B t + (B t).adjoint) (Z t)) 2 (volume.restrict (Ioc a b)))
    (hP : MemLp (fun t ↦ P t (Z t)) 2 (volume.restrict (Ioc a b)))
    (hWF : MemLp (fun t ↦ W t (F t)) 2 (volume.restrict (Ioc a b)))
    (hWLF : MemLp (fun t ↦ W t (L t (F t))) 2 (volume.restrict (Ioc a b)))
    (hdef : ∀ᵐ t ∂volume.restrict (Ioc a b), ‖D t + B t + (B t).adjoint - P t‖ ≤ C * h)
    (htail : ∀ᵐ t ∂volume.restrict (Ioc a b), ‖W t - (W t).comp (L t)‖ ≤ ε) :
    ‖(∫ t in a..b, ⟪Z t, P t (Z t)⟫_ℂ) +
        2 * ((∫ t in a..b, ⟪Z t, W t (L t (F t))⟫_ℂ).re : ℂ)‖ ≤
      C * h * M + ε * (M + ∫ t in Ioc a b, ‖F t‖ ^ 2) := by
  let p := ∫ t in a..b, ⟪Z t, P t (Z t)⟫_ℂ
  let f := ∫ t in a..b, ⟪Z t, W t (F t)⟫_ℂ
  let g := ∫ t in a..b, ⟪Z t, W t (L t (F t))⟫_ℂ
  change ‖p + 2 * (g.re : ℂ)‖ ≤ _
  have hp : ‖p + 2 * (f.re : ℂ)‖ ≤ C * h * M :=
    norm_integral_annular_current_with_exact_error_le hab hC hh hdom hZ hW hself hB
      ha hb hZ₂ hE hO hP hWF hdef
  have hi := logBand_integrable_inner hab hZ₂ hWF
  have hj := logBand_integrable_inner hab hZ₂ hWLF
  have hfg : ‖f - g‖ ≤ ε * ((∫ t in Ioc a b, ‖Z t‖ ^ 2) +
      ∫ t in Ioc a b, ‖F t‖ ^ 2) / 2 := by
    dsimp only [f, g]
    rw [← intervalIntegral.integral_sub hi hj, intervalIntegral.integral_of_le hab]
    exact norm_integral_annular_forcing_tail_le hε hZ₂ hF₂ hWF hWLF htail
  have hd : ‖(2 : ℂ) * ((f - g).re : ℂ)‖ ≤ ε * (M + ∫ t in Ioc a b, ‖F t‖ ^ 2) := by
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ 2 * ‖f - g‖ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) zero_le_two
      _ ≤ _ := by
        have hn := mul_le_mul_of_nonneg_left
          (add_le_add hE (le_refl (∫ t in Ioc a b, ‖F t‖ ^ 2))) hε
        linarith only [hfg, hn]
  rw [show p + 2 * (g.re : ℂ) =
      (p + 2 * (f.re : ℂ)) - 2 * ((f - g).re : ℂ) by
    rw [Complex.sub_re, Complex.ofReal_sub]
    ring]
  exact (norm_sub_le _ _).trans (add_le_add hp hd)

end TimeIntegral

end NLW
