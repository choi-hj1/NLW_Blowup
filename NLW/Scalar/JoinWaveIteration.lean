module

public import NLW.Scalar.JoinWaveGain
public import NLW.Scalar.JoinWavePhysicalPotential
public import NLW.Scalar.TerminalJoinedIteration
public import NLW.Scalar.JoinErrorReal

import NLW.Scalar.BackwardCoefficientMoment
import NLW.Scalar.TerminalCoefficient
import NLW.Scalar.JoinedErrorWeights
import Mathlib.Tactic.Positivity

/-! # Physical inputs to the joined terminal Sobolev iteration -/

public section

open Filter MeasureTheory Set FourierTransform
open scoped ContDiff ENNReal SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "τ" => (fun a : ℝ ↦ volume.restrict (Ioi a))
local notation "Lp[" a "]" => Lp ℂ 2 (backwardSourceMeasure a)
local notation "λ₀" => japaneseBracket

/-- Compact spatial jets of a localized potential give the growing absolute
Fourier moments needed by the terminal iteration. -/
theorem joinWavePotential_fourier_moments_of_jets
    {a h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) (ha : Real.log h / δ < a)
    {k : ℝ → Space → ℂ} {K : Set Space} (hK : IsCompact K)
    (hk : ∀ᵐ s ∂(τ a), ContDiff ℝ ∞ (k s) ∧ tsupport (k s) ⊆ K)
    {J L : ℕ → ℝ} (hJ : ∀ j, 0 ≤ J j) (hL : ∀ j, 0 ≤ L j)
    (hjet : ∀ j : ℕ, ∀ᵐ s ∂(τ a), ∀ x,
      ‖iteratedFDeriv ℝ j (k s) x‖ ≤ J j * sourceScheduleScale h δ s ^ (-L j)) :
    ∀ n : ℕ, ∃ L' C : ℝ, 0 ≤ L' ∧ 0 ≤ C ∧ ∀ᵐ s ∂(τ a),
      Integrable (fun η ↦ λ₀ η ^ n * ‖𝓕 (k s) η‖) ∧
      (∫ η, λ₀ η ^ n * ‖𝓕 (k s) η‖) ≤ C * sourceScheduleScale h δ s ^ (-L') := by
  intro n
  let D := max (L 0) (L (n + 2))
  let M := J 0 + J (n + 2)
  let C := backwardPhysicalMomentConstant n K
  have hD : 0 ≤ D := (hL 0).trans (le_max_left _ _)
  have hM : 0 ≤ M := add_nonneg (hJ 0) (hJ (n + 2))
  have hC : 0 ≤ C := by
    unfold C backwardPhysicalMomentConstant
    have := fourierL1Constant_nonneg
    positivity
  refine ⟨D, C * M, hD, mul_nonneg hC hM, ?_⟩
  filter_upwards [hk, hjet 0, hjet (n + 2), ae_restrict_mem measurableSet_Ioi] with s hs hzero hhigh ht
  let H := sourceScheduleScale h δ s
  have hH : 0 < H := mul_pos hh (Real.exp_pos _)
  have hH₁ : H ≤ 1 := sourceScheduleScale_le_one_of_tail hh hδ ha s ht
  have hw (j : ℕ) (hjd : L j ≤ D) (hjM : J j ≤ M) :
      J j * H ^ (-L j) ≤ M * H ^ (-D) :=
    mul_le_mul hjM (Real.rpow_le_rpow_of_exponent_ge hH hH₁ (neg_le_neg hjd))
      (Real.rpow_nonneg hH.le _) hM
  have hz (x : Space) : ‖k s x‖ ≤ M * H ^ (-D) := by
    simpa only [norm_iteratedFDeriv_zero] using (hzero x).trans
      (hw 0 (le_max_left _ _) (le_add_of_nonneg_right (hJ _)))
  have hj (x : Space) : ‖iteratedFDeriv ℝ (n + 2) (k s) x‖ ≤ M * H ^ (-D) :=
    (hhigh x).trans (hw _ (le_max_right _ _) (le_add_of_nonneg_left (hJ _)))
  obtain ⟨hi, hb⟩ := integrable_japaneseBracket_pow_norm_fourier_of_tsupport_subset
    n hs.1 hK hs.2 (mul_nonneg hM (Real.rpow_nonneg hH.le _)) hz hj
  exact ⟨hi, hb.trans_eq (mul_assoc C M _).symm⟩

/-- For a real even cutoff the actual complex complementary source is exactly
the real multiplier used in the terminal iteration. -/
theorem joinBackwardSource_eq_real_complement
    (χ : 𝓢(Space, ℂ)) (hχeven : Function.Even χ) (hχreal : ∀ x, (χ x).im = 0)
    (h δ : ℝ) (F : ST → ℂ) :
    joinBackwardSource χ h δ F = fun q ↦
      (1 - joinSymbol h δ q - (joinError χ h δ q.1 q.2).re) • F q := by
  funext q
  rw [joinBackwardSource, ← ofReal_re_joinError hχeven hχreal]
  simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_re, Complex.real_smul]

/-- The physical multiplication error has the convolution profile required by
the terminal iteration. The original terminal field estimate supplies the
slice integrability used to identify the physical transform. -/
theorem joinWavePotential_eq_convolution_of_terminal
    {h δ γ a : ℝ} {A t : ℕ → ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (ha : Real.log h / δ < a)
    {κ : Space → ℝ} (hκc : HasCompactSupport κ)
    {V₀ : ℝ → ℝ} {W₀ : ST → ℝ} {D₀ D₁ : ℝ} (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁)
    (hcoeff : JoinWavePotentialBounds (tsupport κ) a D₀ D₁ (fun x ↦ (κ x : ℂ))
      (fun s _ ↦ (V₀ s : ℂ)) (fun s x ↦ (W₀ (s, x) : ℂ)))
    {z : ST → ℂ} (hz : Measurable z)
    (hz₄ : MemLp (fun q : ST ↦ (backwardWaveWeight h δ γ A t 0 q.1 *
      d4 (sourceScheduleScale h δ q.1) (λ₀ q.2)) • z q) 2 (backwardSourceMeasure a)) :
    let H := sourceScheduleScale h δ
    let k := joinWavePhysicalCoefficient H κ V₀ W₀
    let E := joinWavePotential H (fun x ↦ (κ x : ℂ)) (fun s _ ↦ (V₀ s : ℂ))
      (fun s x ↦ (W₀ (s, x) : ℂ)) z
    E =ᵐ[sourceTailMeasure a] fun q ↦ complexConvolution (𝓕 (k q.1)) (fun ξ ↦ z (q.1, ξ)) q.2 := by
  intro H k E
  let U := backwardWaveWeight h δ γ A t 0
  have hH : Measurable H :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).measurable
  have hU : Measurable U := measurable_backwardWaveWeight ht hA _
  have hHpos (s : ℝ) : 0 < H s := mul_pos hh (Real.exp_pos _)
  have hHsmall : ∀ᵐ s ∂τ a, 0 < H s ∧ H s ≤ 1 :=
    (ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦
      ⟨hHpos s, sourceScheduleScale_le_one_of_tail hh hδ ha s hs⟩
  have hUpos : ∀ᵐ s ∂τ a, 0 < U s :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ hs ↦
      backwardWaveWeight_pos hh hδ (ha.trans hs)
  obtain ⟨_, _, hslice⟩ := exists_joinWavePhysicalPotential_fourier hκc hD₀ hD₁ hcoeff
    (hU.mul (hH.pow_const (20 : ℕ))) hHsmall
    (hUpos.mono fun s hs ↦ mul_pos hs (pow_pos (hHpos s) _)) hz
    (memLp_joinWavePhysicalPotential_order_three_of_d4 hH hU hz hz₄)
  rw [sourceTailMeasure]
  have hfst : QuasiMeasurePreserving Prod.fst ((τ a).prod (volume : Measure Space)) (τ a) :=
    Measure.quasiMeasurePreserving_fst
  filter_upwards [hfst.ae hslice] with q hq
  exact hq.2.2.2.2.2.1 q.2

/-- Apply the terminal fixed-point Sobolev iteration to the physical joined
solution. The backward graph supplies the gain at each order, and the
localized physical potential supplies the convolution and its moments. The
outer localization cutoff `ψ` is independent of the join kernel cutoff `χ`. -/
theorem joinWaveSolution_sobolev_of_nonproduct_fixedPoint
    {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
    (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (Bbase : ℝ → Space) (dbase : Fin 3 → Fin 3 → ℝ → ℝ)
    (hBbase : ContDiff ℝ ∞ Bbase) (hdbase : ∀ i j, ContDiff ℝ ∞ (dbase i j))
    {K : Set Space} (hK : IsCompact K)
    (hB_out : ∀ s x, x ∉ K → B (s, x) = Bbase s)
    (hd_out : ∀ i j s x, x ∉ K → d i j (s, x) = dbase i j s)
    {h δ a₀ a M ell : ℝ} {A t : ℕ → ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (ha₀ : a₀ ≤ a) (ha : Real.log h / δ < a) (b : ℝ)
    (hM : 0 ≤ M) (hell : 0 < ell)
    (hβc : ∀ t ∈ Ioi a₀, ∀ i, ‖Bbase t i‖ ≤ M)
    (hgc : ∀ t ∈ Ioi a₀, ∀ i j, ‖dbase i j t‖ ≤ M ∧ ‖deriv (dbase i j) t‖ ≤ M)
    (hβjet : ∀ t ∈ Ioi a₀, ∀ i n, n ≤ 7 → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y ↦ B (t, y) i - Bbase t i) x‖ ≤ M)
    (hgjet : ∀ t ∈ Ioi a₀, ∀ i j n, n ≤ 6 → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y ↦ d i j (t, y) - dbase i j t) x‖ ≤ M)
    (hgdjet : ∀ t ∈ Ioi a₀, ∀ i j n, n ≤ 2 → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ (d i j) (t, y) (1, 0) - deriv (dbase i j) t) x‖ ≤ M)
    (hsymm : ∀ s x i j, d i j (s, x) = d j i (s, x))
    (helliptic : ∀ t ∈ Ioi a₀, ∀ x (z : Fin 3 → ℝ),
      ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j, d i j (t, x) * (z i * z j))
    {Jβ Jg : ℕ → ℝ} (hJβ : ∀ n, 0 ≤ Jβ n) (hJg : ∀ n, 0 ≤ Jg n)
    (hβgrow : ∀ t ∈ Ioi a₀, ∀ i n x,
      ‖iteratedFDeriv ℝ n (fun y ↦ B (t, y) i - Bbase t i) x‖ ≤
        Jβ n * sourceScheduleScale h δ t ^ (-(n : ℝ) / 2))
    (hggrow : ∀ t ∈ Ioi a₀, ∀ i j n x,
      ‖iteratedFDeriv ℝ n (fun y ↦ d i j (t, y) - dbase i j t) x‖ ≤
        Jg n * sourceScheduleScale h δ t ^ (-(n : ℝ) / 2))
    (χ ψ : 𝓢(Space, ℂ)) (plus : ST → ℝ)
    (Q : Lp[a] →L[ℝ] Lp[a]) (G : Lp[a] →L[ℝ] (Lp[a] × Lp[a]))
    (hgraph : closure (range (fun w : backwardWaveTestSpace ↦
      (backwardWaveEncodedRealLinear (γ := 100 * δ) b hB hd hh hδ ht hA ha w,
        (backwardWaveEncodedField (γ := 100 * δ) hh hδ ht hA ha w,
          backwardWaveEncodedTimeDerivative (γ := 100 * δ) hh hδ ht hA ha w)))) =
      (fun y ↦ G y).graph)
    (hQae : ∀ u : Lp[a], Q u =ᵐ[backwardSourceMeasure a]
      backwardEncode (backwardWaveWeight h δ (100 * δ) A t) 1
        (joinBackwardSource χ h δ (sourceDecode (sourceScheduleScale h δ)
          (smoothLevelLimit (100 * δ) (δ / 32) A t) plus u)))
    (hh₁ : h ≤ 1) (haNonneg : 0 ≤ a)
    (hχeven : Function.Even χ) (hχreal : ∀ x, (χ x).im = 0)
    (u : Lp[a])
    {κ : Space → ℝ} (hκc : HasCompactSupport κ) (hκ : Measurable κ)
    {V₀ : ℝ → ℝ} {W₀ : ST → ℝ} (hV₀ : Measurable V₀) (hW₀ : Measurable W₀)
    {D₀ D₁ : ℝ} (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁)
    (hcoeff : JoinWavePotentialBounds (tsupport κ) a D₀ D₁ (fun x ↦ (κ x : ℂ))
      (fun s _ ↦ (V₀ s : ℂ)) (fun s x ↦ (W₀ (s, x) : ℂ)))
    {Jpot Lpot : ℕ → ℝ} (hJpot : ∀ j, 0 ≤ Jpot j) (hLpot : ∀ j, 0 ≤ Lpot j)
    (hpotSmooth : ∀ᵐ s ∂τ a,
      ContDiff ℝ ∞ (joinWavePhysicalCoefficient (sourceScheduleScale h δ) κ V₀ W₀ s))
    (hpotJet : ∀ j : ℕ, ∀ᵐ s ∂τ a, ∀ x,
      ‖iteratedFDeriv ℝ j (joinWavePhysicalCoefficient (sourceScheduleScale h δ) κ V₀ W₀ s) x‖ ≤
        Jpot j * sourceScheduleScale h δ s ^ (-Lpot j))
    {p : ℕ}
    (hsmall : (↑(p + 1) : ℝ) * sourceScheduleScale h δ a ^ 2 ≤ 1)
    {F F' : Lp ℂ 2 (sourceTailMeasure a)}
    {R : ST → ℂ} {c : ℕ → ℝ → Space → ℂ}
    {q : Lp ℂ 2 (sourceTailMeasure a) → ℝ → Space → ℂ}
    (hEq : ∀ᵐ x ∂sourceTailMeasure a, sourceDecode (sourceScheduleScale h δ) (smoothLevelLimit (100 * δ) (δ / 32) A t) plus F x =
      R x - ∑ l ∈ Finset.Icc 2 p, nonproductProfile (sourceScheduleScale h δ) (c l) q
        (fun _ : Fin l ↦ F) x)
    (hplus : Measurable plus)
    (hpos : ∀ᵐ x ∂sourceTailMeasure a,
      0 < sourceScheduleScale h δ x.1 ∧ sourceScheduleScale h δ x.1 < 1 ∧ 0 < plus x)
    (hweight : ∀ᵐ x ∂sourceTailMeasure a,
      1 ≤ sourceTimeWeight (sourceScheduleScale h δ) x.1 * plus x)
    (hR : Measurable R)
    (hc : ∀ l ∈ Finset.Icc 2 p, Measurable (Function.uncurry (c l)))
    {CR : ℕ → ℝ} {Cc : ℕ → ℕ → ℝ}
    (hCR : ∀ j, 0 ≤ CR j) (hCc : ∀ l ∈ Finset.Icc 2 p, ∀ j, 0 ≤ Cc l j)
    (hRderiv : ∀ j : ℕ, ∀ᵐ s ∂τ a,
      MemLp (fun ξ ↦ λ₀ ξ ^ j • R (s, ξ)) 2 volume ∧
      lpNorm (fun ξ ↦ λ₀ ξ ^ j • R (s, ξ)) 2 volume ≤
        CR j * sourceScheduleScale h δ s ^ (-2 - (j : ℝ) / 2))
    (hcderiv : ∀ l ∈ Finset.Icc 2 p, ∀ j : ℕ, ∀ᵐ s ∂τ a,
      MemLp (fun ξ ↦ λ₀ ξ ^ j • c l s ξ) 2 volume ∧
      lpNorm (fun ξ ↦ λ₀ ξ ^ j • c l s ξ) 2 volume ≤
        Cc l j * sourceScheduleScale h δ s ^ (-2 - (j : ℝ) / 2))
    (hci : ∀ l ∈ Finset.Icc 2 p, ∀ᵐ s ∂τ a, Integrable (c l s))
    (hq : Measurable (Function.uncurry (q F))) (hqi : ∀ᵐ s ∂τ a, Integrable (q F s))
    {dc dq : ℝ} (hdc : 0 ≤ dc) (hdq : 0 ≤ dq)
    (hcm : ∀ l ∈ Finset.Icc 2 p,
      MemLp (fun a ↦ sourceScheduleScale h δ a ^ dc * lpNorm (c l a) 1 volume) ∞ (τ a))
    (hqm : MemLp (fun a ↦ sourceScheduleScale h δ a ^ dq * lpNorm (q F a) 1 volume) ∞ (τ a))
    {dps des : ST → ℝ} (hdps : Measurable dps) (hdes : Measurable des)
    {B₁ : ℝ}
    (hB₁ : ∀ᵐ x ∂sourceTailMeasure a, ‖1 - joinSymbol h δ x - (joinError χ h δ x.1 x.2).re‖ ≤ B₁)
    (hsupp : ∀ x : ST, x.1 ∈ Ioi a → λ₀ x.2 < (sourceScheduleScale h δ x.1 ^ 4)⁻¹ → 1 - joinSymbol h δ x = 0)
    (herror : ∀ N j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂sourceTailMeasure a,
      ‖(joinError χ h δ x.1 x.2).re‖ ≤ C * sourceScheduleScale h δ x.1 ^ (N : ℝ) * (λ₀ x.2 ^ j)⁻¹)
    (hP : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ST, x.1 ∈ Ioi a →
      ‖joinSymbol h δ x + (joinError χ h δ x.1 x.2).re‖ ≤ C * sourceScheduleScale h δ x.1 ^ (-(5 * (j : ℝ))) * (λ₀ x.2 ^ j)⁻¹)
    (hdP : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ST, x.1 ∈ Ioi a →
      ‖dps x + des x‖ ≤ C * sourceScheduleScale h δ x.1 ^ (-(5 * (j : ℝ))) *
        (λ₀ x.2 ^ j)⁻¹)
    {w dw comm : ST → ℂ}
    (hw : Measurable w) (hdw : Measurable dw)
    (hw₂ : MemLp w 2 (sourceTailMeasure a))
    (hwHigh : scalarTailDecay (sourceScheduleScale h δ) λ₀ 0 a volume
      ({x : ST | (sourceScheduleScale h δ x.1 ^ 2)⁻¹ / 2 ≤ λ₀ x.2}.indicator w))
    (hdwNeg : ∀ J : Set ℝ, J ⊆ Ioi a → IsCompact J →
      MemLp (fun x : ST ↦ (λ₀ x.2)⁻¹ • dw x) 2 ((volume.restrict J).prod volume))
    (hF' : (u : ST → ℂ) =ᵐ[sourceTailMeasure a] (F' : ST → ℂ))
    (hterminal :
      let z := backwardDecode (backwardWaveWeight h δ (100 * δ) A t) 0 (G (Q u)).1
      let dz := backwardDecode (backwardWaveWeight h δ (100 * δ) A t) 1 (G (Q u)).2
      MemLp (fun x ↦ (backwardWaveWeight h δ (100 * δ) A t 0 x.1 *
        d4 (sourceScheduleScale h δ x.1) (λ₀ x.2)) • z x) 2 (backwardSourceMeasure a) ∧
      MemLp (fun x ↦ (backwardWaveWeight h δ (100 * δ) A t 0 x.1 *
        (d4 (sourceScheduleScale h δ x.1) (λ₀ x.2) * (λ₀ x.2)⁻¹)) • dz x)
        2 (backwardSourceMeasure a))
    (hcomm : ∀ n : ℕ, 4 ≤ n → scalarTailDecay (sourceScheduleScale h δ) λ₀ n a volume comm)
    (hcorrected : ∀ᵐ x ∂sourceTailMeasure a,
      sourceDecode (sourceScheduleScale h δ) (smoothLevelLimit (100 * δ) (δ / 32) A t) plus F' x =
        sourceDecode (sourceScheduleScale h δ) (smoothLevelLimit (100 * δ) (δ / 32) A t) plus F x -
        comm x - joinWavePotential (sourceScheduleScale h δ) (fun y ↦ (κ y : ℂ))
          (fun s _ ↦ (V₀ s : ℂ)) (fun s y ↦ (W₀ (s, y) : ℂ))
          (backwardDecode (backwardWaveWeight h δ (100 * δ) A t) 0 (G (Q u)).1) x)
    {q' : ℝ → Space → ℂ}
    (hqrep : ∀ᵐ x ∂sourceTailMeasure a, q F x.1 x.2 =
      scalarLocalizedMultiplier ψ (fun y ↦ joinSymbol h δ y + (joinError χ h δ y.1 y.2).re) w x.1 x.2 +
        scalarSpatialCutoffFourier ψ (backwardDecode (backwardWaveWeight h δ (100 * δ) A t) 0 (G (Q u)).1) x.1 x.2)
    (hq'rep : ∀ᵐ x ∂sourceTailMeasure a, q' x.1 x.2 =
      (scalarLocalizedMultiplier ψ (fun y ↦ joinSymbol h δ y + (joinError χ h δ y.1 y.2).re) dw x.1 x.2 +
        scalarLocalizedMultiplier ψ (fun y ↦ dps y + des y) w x.1 x.2) +
        scalarSpatialCutoffFourier ψ (backwardDecode (backwardWaveWeight h δ (100 * δ) A t) 1 (G (Q u)).2) x.1 x.2) :
    (∀ (n : ℕ) (J : Set ℝ), J ⊆ Ioi a → IsCompact J →
      MemLp (fun x : ST ↦ λ₀ x.2 ^ n • q F x.1 x.2) 2 ((volume.restrict J).prod volume)) ∧
    (∀ (n : ℕ) (J : Set ℝ), J ⊆ Ioi a → IsCompact J →
      MemLp (fun x : ST ↦ λ₀ x.2 ^ n • q' x.1 x.2) 2 ((volume.restrict J).prod volume)) := by
  let H := sourceScheduleScale h δ
  let U := backwardWaveWeight h δ (100 * δ) A t
  let expo := smoothLevelLimit (100 * δ) (δ / 32) A t
  let z := backwardDecode U 0 (G (Q u)).1
  let dz := backwardDecode U 1 (G (Q u)).2
  let k := joinWavePhysicalCoefficient H κ V₀ W₀
  let v (s : ℝ) := 𝓕 (k s)
  have hU (e : ℤ × ℤ) (_ : e ∈ backwardWavePairs) : Measurable (U e.2) :=
    measurable_backwardWaveWeight ht hA _
  have hz : Measurable z :=
    (measurable_backwardTotalWeight hU).inv.smul (Lp.stronglyMeasurable (G (Q u)).1).measurable
  have hdz : Measurable dz :=
    (measurable_backwardTotalWeight hU).inv.smul (Lp.stronglyMeasurable (G (Q u)).2).measurable
  have hH : Measurable H :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).measurable
  have hk : Measurable (Function.uncurry k) := by
    unfold k joinWavePhysicalCoefficient
    exact Complex.continuous_ofReal.measurable.comp ((hκ.comp measurable_snd).mul
      ((((hH.comp measurable_fst).pow_const (-2 : ℤ)).mul (hV₀.comp measurable_fst)).add hW₀))
  have hv : Measurable (Function.uncurry v) := measurable_fourier_spatial_slices hk
  have hsuppPot (s : ℝ) : tsupport (k s) ⊆ tsupport κ := by
    exact (tsupport_comp_subset (g := Complex.ofRealCLM) rfl
      (fun x ↦ κ x * (H s ^ (-2 : ℤ) * V₀ s + W₀ (s, x)))).trans tsupport_mul_subset_left
  have hvMoment := joinWavePotential_fourier_moments_of_jets hh hδ ha hκc
    (hpotSmooth.mono fun s hs ↦ ⟨hs, hsuppPot s⟩) hJpot hLpot hpotJet
  have hpot := joinWavePotential_eq_convolution_of_terminal hh hδ ht hA ha hκc hD₀ hD₁ hcoeff
    hz hterminal.1
  have hc' : ∀ᵐ x ∂sourceTailMeasure a,
      sourceDecode H expo plus F' x = sourceDecode H expo plus F x - comm x -
        complexConvolution (v x.1) (fun ξ ↦ z (x.1, ξ)) x.2 := by
    filter_upwards [hcorrected, hpot] with x hx hp
    rwa [← hp]
  have hgain := joinWaveSolution_tailDecay_gain hB hd Bbase dbase hBbase hdbase hK hB_out hd_out
    hh hδ ht hA ha₀ ha b hM hell hβc hgc hβjet hgjet hgdjet hsymm helliptic hJβ hJg hβgrow hggrow
    χ plus Q G hgraph hQae
  let ps (x : ST) := if x.1 ∈ Ioi a then joinSymbol h δ x else 1
  let es (x : ST) := if x.1 ∈ Ioi a then (joinError χ h δ x.1 x.2).re else -1
  let dp (x : ST) := if x.1 ∈ Ioi a then dps x else 0
  let de (x : ST) := if x.1 ∈ Ioi a then des x else 0
  have hset : MeasurableSet {x : ST | x.1 ∈ Ioi a} := measurableSet_Ioi.preimage measurable_fst
  have htail : ∀ᵐ x ∂sourceTailMeasure a, x.1 ∈ Ioi a := by
    rw [sourceTailMeasure]
    exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  have hps : Measurable ps := (measurable_joinSymbol h δ).ite hset measurable_const
  have hes : Measurable es :=
    (Complex.continuous_re.measurable.comp (measurable_joinError χ h δ)).ite hset measurable_const
  have hdp : Measurable dp := hdps.ite hset measurable_const
  have hde : Measurable de := hdes.ite hset measurable_const
  have hB₀ (x : ST) : ‖1 - ps x‖ ≤ 1 := by
    by_cases hx : x.1 ∈ Ioi a
    · have hp : joinSymbol h δ x ∈ Icc (0 : ℝ) 1 := joinCutoff_mem_Icc _
      simpa only [ps, ite_eq_left hx, Real.norm_of_nonneg (sub_nonneg.mpr hp.2)] using
        (sub_le_self (1 : ℝ) hp.1)
    · simp only [ps, ite_eq_right hx, sub_self, norm_zero, zero_le_one]
  have hB₁' : ∀ᵐ x ∂sourceTailMeasure a, ‖1 - ps x - es x‖ ≤ B₁ := by
    filter_upwards [hB₁, htail] with x hx hx'
    simpa only [ps, es, ite_eq_left hx'] using hx
  have hsupp' (x : ST) (hx : λ₀ x.2 < (H x.1 ^ 4)⁻¹) : 1 - ps x = 0 := by
    by_cases ht : x.1 ∈ Ioi a
    · simpa only [ps, ite_eq_left ht] using hsupp x ht hx
    · simp only [ps, ite_eq_right ht, sub_self]
  have herror' (N j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂sourceTailMeasure a,
      ‖es x‖ ≤ C * H x.1 ^ (N : ℝ) * (λ₀ x.2 ^ j)⁻¹ := by
    obtain ⟨C, hC, he⟩ := herror N j
    refine ⟨C, hC, ?_⟩
    filter_upwards [he, htail] with x hx hx'
    simpa only [es, ite_eq_left hx'] using hx
  have hP' (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
      ‖ps x + es x‖ ≤ C * H x.1 ^ (-(5 * (j : ℝ))) * (λ₀ x.2 ^ j)⁻¹ := by
    obtain ⟨C, hC, hb⟩ := hP j
    refine ⟨C, hC, fun x ↦ ?_⟩
    by_cases hx : x.1 ∈ Ioi a
    · simpa only [ps, es, ite_eq_left hx] using hb x hx
    · simp only [ps, es, ite_eq_right hx, add_neg_cancel, norm_zero]
      exact mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (mul_pos hh (Real.exp_pos _)).le _))
        (inv_nonneg.mpr (pow_nonneg (japaneseBracket_pos _).le _))
  have hdP' (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
      ‖dp x + de x‖ ≤ C * H x.1 ^ (-(5 * (j : ℝ))) * (λ₀ x.2 ^ j)⁻¹ := by
    obtain ⟨C, hC, hb⟩ := hdP j
    refine ⟨C, hC, fun x ↦ ?_⟩
    by_cases hx : x.1 ∈ Ioi a
    · simpa only [dp, de, ite_eq_left hx] using hb x hx
    · simp only [dp, de, ite_eq_right hx, add_zero, norm_zero]
      exact mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (mul_pos hh (Real.exp_pos _)).le _))
        (inv_nonneg.mpr (pow_nonneg (japaneseBracket_pos _).le _))
  have hloc (f : ST → ℂ) (s : ℝ) (hs : s ∈ Ioi a) (ξ : Space) :
      scalarLocalizedMultiplier ψ (fun x ↦ ps x + es x) f s ξ =
        scalarLocalizedMultiplier ψ (fun x ↦ joinSymbol h δ x + (joinError χ h δ x.1 x.2).re) f s ξ := by
    simp only [scalarLocalizedMultiplier, scalarSpatialCutoffFourier, ps, es, ite_eq_left hs]
  have hdloc (f : ST → ℂ) (s : ℝ) (hs : s ∈ Ioi a) (ξ : Space) :
      scalarLocalizedMultiplier ψ (fun x ↦ dp x + de x) f s ξ =
        scalarLocalizedMultiplier ψ (fun x ↦ dps x + des x) f s ξ := by
    simp only [scalarLocalizedMultiplier, scalarSpatialCutoffFourier, dp, de, ite_eq_left hs]
  have hqrep' : ∀ᵐ x ∂sourceTailMeasure a, q F x.1 x.2 =
      scalarLocalizedMultiplier ψ (fun y ↦ ps y + es y) w x.1 x.2 +
        scalarSpatialCutoffFourier ψ z x.1 x.2 := by
    filter_upwards [hqrep, htail] with x hx hx'
    rwa [hloc w x.1 hx']
  have hq'rep' : ∀ᵐ x ∂sourceTailMeasure a, q' x.1 x.2 =
      (scalarLocalizedMultiplier ψ (fun y ↦ ps y + es y) dw x.1 x.2 +
        scalarLocalizedMultiplier ψ (fun y ↦ dp y + de y) w x.1 x.2) +
        scalarSpatialCutoffFourier ψ dz x.1 x.2 := by
    filter_upwards [hq'rep, htail] with x hx hx'
    rwa [hloc dw x.1 hx', hdloc w x.1 hx']
  have hgain' (n : ℕ) (_ : 4 ≤ n)
      (hn : scalarTailDecay H λ₀ n a volume (fun x ↦
        (1 - ps x - es x) • sourceDecode H expo plus F' x)) :
      scalarTailDecay H λ₀ (n + 1) a volume z ∧ scalarTailDecay H λ₀ n a volume dz := by
    apply hgain n u
    rw [joinBackwardSource_eq_real_complement χ hχeven hχreal]
    apply hn.congr
    filter_upwards [hF', htail] with x hx hx'
    simp only [sourceDecode, H, expo, hx, ps, es, ite_eq_left hx']
  have hz₄ : MemLp (fun x : ST ↦ (U 0 x.1 * d4 (H x.1) (λ₀ x.2)) • z x) 2
      (sourceTailMeasure a) := by
    simpa only [← backwardSourceMeasure_eq_sourceTailMeasure] using hterminal.1
  have hdz₃ : MemLp (fun x : ST ↦ (U 0 x.1 * (d4 (H x.1) (λ₀ x.2) * (λ₀ x.2)⁻¹)) • dz x) 2
      (sourceTailMeasure a) := by
    simpa only [← backwardSourceMeasure_eq_sourceTailMeasure] using hterminal.2
  have hlog := (log_inv_sourceScheduleScale_pos_iff hh hδ).mpr ha
  exact scalar_terminal_graph_sobolev_of_nonproduct_fixedPoint hh hh₁ hδ haNonneg ht hA hlog
    hsmall hEq (contDiff_smoothLevelLimit (100 * δ) (δ / 32) ht hA).continuous.measurable
    hplus hpos hweight hR hc hCR hCc hRderiv hcderiv hci hq hqi hdc hdq hcm hqm
    hps hes hdp hde hB₀ hB₁' hsupp' herror' hP' hdP' ψ hw hdw hz hdz hv hw₂ hwHigh hdwNeg hz₄ hdz₃
    hvMoment hcomm hc' hgain' hqrep' hq'rep'

end NLW
