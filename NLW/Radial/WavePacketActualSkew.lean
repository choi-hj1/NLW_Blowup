module

public import NLW.Radial.WavePacketActualFlux

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The commutator of a chart test with a field of first order

Lemma 5.5, the bound of the commutators `[Y, S₀]` (`S₀` is `𝒬` in the lemma). Let `u'` and `v'` be
the images of `u` and `v` under a real field of first order with bounded coefficients, up to terms
of order zero, on the support of the cutoff of the chart. Then the pairing `⟪v', A u⟫ + ⟪v, A u'⟫`
is bounded by the norms of `u` and `v`. This is the bound of the commutator of the test with the
field, without derivatives of `A u`.
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff InnerProductSpace SchwartzMap Topology

namespace NLW

local notation "S" => 𝓢(Space, ℂ)
local notation "CM" => SchwartzMap.smulLeftCLM ℂ
local notation "e" => shellWaveEmbedding
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²
local notation "b[" j "]" => EuclideanSpace.basisFun (Fin 3) ℝ j

variable {N : ℕ} {Λ σ CA κ R d : ℝ} {a : AngularIndex N → {l : ℤ // l ≠ 0} → Space → ℂ}
  {c : Space → ℝ} {A D' : C(OuterTorus, Op)}

private theorem momentum_ae (j : Fin 3) {g : Space → ℂ} (hg : g.HasTemperateGrowth) (u : S) :
    ∀ᵐ y, (Complex.I • e (CM g (wavePacketMomentum j u)) : L²) y =
      g y * fderiv ℝ u y (b[j]) := by
  filter_upwards [Lp.coeFn_smul Complex.I (e (CM g (wavePacketMomentum j u))),
    coeFn_shellWaveEmbedding (CM g (wavePacketMomentum j u))] with y h₁ h₂
  rw [h₁, Pi.smul_apply, h₂, SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul, smul_eq_mul,
    show wavePacketMomentum j u y = -Complex.I * fderiv ℝ u y (b[j]) from
      wavePacket_momentum_apply _ _ _]
  linear_combination (-g y * fderiv ℝ u y (b[j])) * Complex.I_mul_I

private theorem coeFn_sum {ι : Type*} (s : Finset ι) (f : ι → L²) :
    ∀ᵐ y, (∑ i ∈ s, f i : L²) y = ∑ i ∈ s, f i y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℂ 2 volume
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (f i) (∑ i ∈ s, f i), ih] with y h₁ h₂
    rw [h₁, Pi.add_apply, h₂]

/-- A function which agrees with a field of first order up to a term of order zero. -/
private theorem exists_remainder {α : Fin 3 → Space → ℂ} (hα : ∀ j, (α j).HasTemperateGrowth)
    {C₀ : ℝ} (hC : 0 ≤ C₀) {K : Set Space} (hK : MeasurableSet K) (u : S) (u' : L²)
    (hu : ∀ᵐ y, y ∈ K → ‖u' y - ∑ j, α j y * fderiv ℝ u y (b[j])‖ ≤ C₀ * ‖u y‖) :
    ∃ r : L², ‖r‖ ≤ C₀ * ‖e u‖ ∧ ∀ᵐ y, y ∈ K →
      u' y = ((∑ j, Complex.I • e (CM (α j) (wavePacketMomentum j u)) : L²) + r) y := by
  let W : L² := ∑ j, Complex.I • e (CM (α j) (wavePacketMomentum j u))
  let r : L² := (((Lp.memLp (u' - W)).indicator hK.nullMeasurableSet).toLp _)
  have hr : r =ᵐ[volume] K.indicator (u' - W : L²) := MemLp.coeFn_toLp _
  have hW : ∀ᵐ y, W y = ∑ j, α j y * fderiv ℝ u y (b[j]) := by
    filter_upwards [coeFn_sum Finset.univ fun j =>
      Complex.I • e (CM (α j) (wavePacketMomentum j u)),
      ae_all_iff.2 fun j => momentum_ae j (hα j) u] with y h₁ h₂
    rw [h₁]
    exact Finset.sum_congr rfl fun j _ => h₂ j
  refine ⟨r, Lp.norm_le_mul_norm_of_ae_le_mul ?_, ?_⟩
  · filter_upwards [hr, hW, hu, Lp.coeFn_sub u' W, coeFn_shellWaveEmbedding u] with y h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₅]
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy, h₄, Pi.sub_apply, h₂]
      exact h₃ hy
    · rw [indicator_of_notMem hy, norm_zero]
      positivity
  · filter_upwards [hr, Lp.coeFn_sub u' W, Lp.coeFn_add W r] with y h₁ h₂ h₃ hy
    rw [h₃, Pi.add_apply, h₁, indicator_of_mem hy, h₂, Pi.sub_apply, add_sub_cancel]

/-- One term of the field: the form of the commutator of `A` with `g D`. -/
private theorem norm_term_le (h : IsWavePacketTest N Λ σ a R d c CA κ A D')
    (hr : IsWavePacketRegular CA A) (θ : OuterTorus) (j : Fin 3) {g : Space → ℂ}
    (hg : g.HasTemperateGrowth) (hgr : ∀ y, conj (g y) = g y) {C₀ : ℝ}
    (hgj : ∀ i ≤ 10, ∀ y, ‖iteratedFDeriv ℝ i g y‖ ≤ C₀) (u v : S) :
    ‖⟪e v, A θ (e (CM g (wavePacketMomentum j u)))⟫_ℂ -
      ⟪e (CM g (wavePacketMomentum j v)), A θ (e u)⟫_ℂ‖ ≤ 3 * CA * C₀ * (‖e v‖ * ‖e u‖) := by
  have hC : 0 ≤ C₀ := (norm_nonneg _).trans (hgj 0 (by norm_num) 0)
  have hCA : 0 ≤ CA := (norm_nonneg _).trans (h.norm_le θ)
  have hg₀ (x : Space) : ‖g x‖ ≤ C₀ := by
    simpa only [norm_iteratedFDeriv_zero] using hgj 0 (by norm_num) x
  have h₁ := hr.coefficient θ j hg hgr hg₀ hC (fun i _ hi x => hgj i hi x) u v
  have h₂ := hr.momentum θ j u (CM g v)
  have hmul : ‖e (CM g v)‖ ≤ C₀ * ‖e v‖ := by
    have h := waveGainOn_smulLeftCLM_of_iteratedFDeriv_le 0 hg (fun i hi y => hgj i (by omega) y)
      0 (by norm_num) (by norm_num) v
    rw [add_zero, wavePacket_seminorm_zero, wavePacket_seminorm_zero, pow_zero, one_mul] at h
    exact h
  have hcomm : ‖e (wavePacketMomentum j (CM g v)) - e (CM g (wavePacketMomentum j v))‖ ≤
      C₀ * ‖e v‖ := by
    have h := waveGainOn_momentum_mul_commutator 0 (b[j]) hg
      (fun i hi y => hgj (i + 1) (by omega) y) 0 (by norm_num) (by norm_num) v
    rw [add_zero, wavePacket_seminorm_zero, wavePacket_seminorm_zero, pow_zero, one_mul,
      (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one j, one_mul] at h
    rw [← map_sub]
    exact h
  have h₃ : ‖⟪e (wavePacketMomentum j (CM g v)) - e (CM g (wavePacketMomentum j v)),
      A θ (e u)⟫_ℂ‖ ≤ C₀ * ‖e v‖ * (CA * ‖e u‖) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul hcomm
      ((A θ).le_of_opNorm_le (h.norm_le θ) _) (norm_nonneg _) (by positivity))
  have h₄ : CA * (‖e (CM g v)‖ * ‖e u‖) ≤ CA * (C₀ * ‖e v‖ * ‖e u‖) := by gcongr
  rw [inner_sub_left] at h₃
  have he (x₁ x₂ x₃ x₄ : ℂ) : x₁ - x₄ = (x₁ - x₂) + (x₂ - x₃) + (x₃ - x₄) := by ring
  rw [he _ ⟪e (CM g v), A θ (e (wavePacketMomentum j u))⟫_ℂ
    ⟪e (wavePacketMomentum j (CM g v)), A θ (e u)⟫_ℂ]
  refine (norm_add₃_le).trans ((add_le_add (add_le_add h₁ (h₂.trans h₄)) h₃).trans_eq ?_)
  ring

/-- Lemma 5.5, the bound of the commutators `[Y, S₀]`. The coefficients `α` are real with
derivatives of order at most ten bounded by `C₀`, and `u'`, `v'` agree with `∑ α_j ∂_j u`, `∑ α_j
∂_j v` up to `C₀ |u|`, `C₀ |v|` on the support of the cutoff. -/
theorem IsWavePacketTest.norm_skew_le (h : IsWavePacketTest N Λ σ a R d c CA κ A D')
    (hr : IsWavePacketRegular CA A) (θ : OuterTorus) {α : Fin 3 → Space → ℂ}
    (hα : ∀ j, (α j).HasTemperateGrowth) (hαr : ∀ j y, conj (α j y) = α j y) {C₀ : ℝ}
    (hαj : ∀ j, ∀ i ≤ 10, ∀ y, ‖iteratedFDeriv ℝ i (α j) y‖ ≤ C₀) {u v : S} {u' v' : L²}
    (hu : ∀ᵐ y, y ∈ tsupport c → ‖u' y - ∑ j, α j y * fderiv ℝ u y (b[j])‖ ≤ C₀ * ‖u y‖)
    (hv : ∀ᵐ y, y ∈ tsupport c → ‖v' y - ∑ j, α j y * fderiv ℝ v y (b[j])‖ ≤ C₀ * ‖v y‖) :
    ‖⟪v', A θ (e u)⟫_ℂ + ⟪e v, A θ u'⟫_ℂ‖ ≤ 11 * CA * C₀ * (‖e v‖ * ‖e u‖) := by
  have hC : 0 ≤ C₀ := (norm_nonneg _).trans (hαj 0 0 (by norm_num) 0)
  have hCA : 0 ≤ CA := (norm_nonneg _).trans (h.norm_le θ)
  have hK : MeasurableSet (tsupport c) := (isClosed_tsupport c).measurableSet
  obtain ⟨r, hrn, hre⟩ := exists_remainder hα hC hK u u' hu
  obtain ⟨s, hsn, hse⟩ := exists_remainder hα hC hK v v' hv
  let U (j : Fin 3) : L² := e (CM (α j) (wavePacketMomentum j u))
  let V (j : Fin 3) : L² := e (CM (α j) (wavePacketMomentum j v))
  have hself {w : L²} : ∀ᵐ y, y ∈ tsupport c → w y = w y := Eventually.of_forall fun _ _ => rfl
  rw [h.inner_congr θ hself hse, h.inner_congr θ hre hself]
  have hsum : ⟪(∑ j, Complex.I • V j) + s, A θ (e u)⟫_ℂ +
      ⟪e v, A θ ((∑ j, Complex.I • U j) + r)⟫_ℂ =
      (∑ j, Complex.I * (⟪e v, A θ (U j)⟫_ℂ - ⟪V j, A θ (e u)⟫_ℂ)) +
        (⟪s, A θ (e u)⟫_ℂ + ⟪e v, A θ r⟫_ℂ) := by
    simp only [inner_add_left, map_add, inner_add_right, sum_inner, map_sum, inner_sum,
      inner_smul_left, map_smul, inner_smul_right, Complex.conj_I, mul_sub,
      Finset.sum_sub_distrib, neg_mul, Finset.sum_neg_distrib]
    ring
  change ‖⟪(∑ j, Complex.I • V j) + s, A θ (e u)⟫_ℂ +
      ⟪e v, A θ ((∑ j, Complex.I • U j) + r)⟫_ℂ‖ ≤ _
  rw [hsum]
  have h₁ : ‖∑ j, Complex.I * (⟪e v, A θ (U j)⟫_ℂ - ⟪V j, A θ (e u)⟫_ℂ)‖ ≤
      3 * (3 * CA * C₀ * (‖e v‖ * ‖e u‖)) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _
      (3 * CA * C₀ * (‖e v‖ * ‖e u‖)) fun j _ => ?_).trans_eq ?_)
    · rw [norm_mul, Complex.norm_I, one_mul]
      exact norm_term_le h hr θ j (hα j) (hαr j) (hαj j) u v
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
  have h₂ : ‖⟪s, A θ (e u)⟫_ℂ‖ ≤ C₀ * ‖e v‖ * (CA * ‖e u‖) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul hsn ((A θ).le_of_opNorm_le (h.norm_le θ) _)
      (norm_nonneg _) (by positivity))
  have h₃ : ‖⟪e v, A θ r⟫_ℂ‖ ≤ ‖e v‖ * (CA * (C₀ * ‖e u‖)) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (((A θ).le_of_opNorm_le (h.norm_le θ) _).trans (mul_le_mul_of_nonneg_left hrn hCA))
      (norm_nonneg _))
  refine (norm_add_le _ _).trans ((add_le_add h₁ ((norm_add_le _ _).trans
    (add_le_add h₂ h₃))).trans_eq ?_)
  ring

end NLW
