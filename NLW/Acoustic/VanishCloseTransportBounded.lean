module

public import NLW.Acoustic.VanishCloseTransportBand
public import NLW.Acoustic.VanishCloseTransportProduct
public import NLW.Scalar.WeylLimitPositivity

import all NLW.Acoustic.GraphJoinSignedDiagonalBalance
import all NLW.Acoustic.LogFacePlateauRows
import all NLW.Acoustic.VanishCloseTransportBand
import all NLW.Acoustic.VanishCloseTransportCommutator
import all NLW.Acoustic.VanishCloseTransportProduct
import all NLW.Scalar.HighSignedReconstruction
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform bounds for tests with a small loss

Lemma B.8 and (B.22): the operators of the narrow tests are uniformly bounded although their jets
lose a small power of the scale. For a real symbol with `|f| ≤ A` put `b = 2 A - √(4 A ^ 2 - f ^
2)`, so that `f ^ 2 + b ^ 2 = 4 A b`. The product rule for both squares gives an eventual `L²` bound
for the operator of `f n` applied to `u n`, along a fixed sequence of states leaving every bounded
set of frequencies. The bound depends on the sequence; no limiting bound `2 A` is exported.

* `exists_symbol_operator_bound`: the bound along such states.
* `tendsto_symbol_pairing_of_tendsto_zero`: pairings with states tending to zero.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ComplexConjugate Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "PT" => ℝ × Space × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "νs" => highSignedShiftMeasure
local notation "Slice" => ℝ → Space → Space → ℂ

/-- The amplitude of a real multiple of a symbol. -/
private theorem symbolAmplitude_const_mul (c : ℝ) (f : PT → ℝ) (t : ℝ) (z ξ : Space) :
    GraphJoinFailureSequence.symbolAmplitude (fun p ↦ ((c * f p : ℝ) : ℂ)) t z ξ =
      (c : ℂ) * GraphJoinFailureSequence.symbolAmplitude (fun p ↦ (f p : ℂ)) t z ξ := by
  simp only [GraphJoinFailureSequence.symbolAmplitude, highSignedShiftAmplitude,
    signedAtomShiftAmplitude, windowSpatialFourier]
  split_ifs
  · simp
  · have hf : (fun y ↦ ((c * f (t, y, ξ) : ℝ) : ℂ)) = (c : ℂ) • fun y ↦ (f (t, y, ξ) : ℂ) :=
      funext fun y ↦ Complex.ofReal_mul _ _
    rw [hf]
    simp only [Real.fourier_eq, Pi.smul_apply, smul_comm (Real.fourierChar _) (c : ℂ),
      integral_smul]
    rw [smul_comm, smul_eq_mul]

private theorem midpoint_pairing_symbol_const_mul (c : ℝ) (f : PT → ℝ) (u v : FT → ℂ) :
    graphJoinMidpointPairing νs
        (GraphJoinFailureSequence.symbolAmplitude (fun p ↦ ((c * f p : ℝ) : ℂ))) u v =
      (c : ℂ) * graphJoinMidpointPairing νs
        (GraphJoinFailureSequence.symbolAmplitude (fun p ↦ (f p : ℂ))) u v := by
  unfold graphJoinMidpointPairing
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  simp only [highPhysicalMidpointKernel, symbolAmplitude_const_mul]
  ring

/-- A smooth function of compact support completing a square on `[-A, A]`. -/
private theorem exists_square_completion {A : ℝ} (hA : 0 < A) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ φ 0 = 0 ∧
      ∀ x, |x| ≤ A → φ x * φ x + x * x = 4 * A * φ x := by
  let θ : ContDiffBump (0 : ℝ) := ⟨A, 3 / 2 * A, hA, by linarith only [hA]⟩
  have hle (x : ℝ) : x ^ 2 * θ x ≤ 9 / 4 * A ^ 2 := by
    by_cases h : |x| < 3 / 2 * A
    · have h₂ : x ^ 2 ≤ (3 / 2 * A) ^ 2 := by
        rw [← sq_abs x]
        exact pow_le_pow_left₀ (abs_nonneg _) h.le 2
      exact (mul_le_of_le_one_right (sq_nonneg _) θ.le_one).trans (h₂.trans_eq (by ring))
    · have hz : θ x = 0 := θ.zero_of_le_dist (by
        rw [dist_zero_right, Real.norm_eq_abs]
        exact not_lt.mp h)
      rw [hz, mul_zero]
      positivity
  have hpos (x : ℝ) : 0 < 4 * A ^ 2 - x ^ 2 * θ x := by
    linarith only [hle x, pow_pos hA 2]
  let φ (x : ℝ) := 2 * A - √(4 * A ^ 2 - x ^ 2 * θ x)
  have h4 : √(4 * A ^ 2) = 2 * A := by
    rw [show 4 * A ^ 2 = (2 * A) ^ 2 by ring]
    exact Real.sqrt_sq (by linarith only [hA])
  refine ⟨φ, contDiff_const.sub ((contDiff_const.sub ((contDiff_id.pow 2).mul θ.contDiff)).sqrt
    fun x ↦ (hpos x).ne'), ?_, ?_, fun x hx ↦ ?_⟩
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (3 / 2 * A)) fun x hx ↦ ?_
    have hz : θ x = 0 := θ.zero_of_le_dist (not_le.mp hx).le
    simp only [φ, hz, mul_zero, sub_zero, h4, sub_self]
  · simp only [φ, zero_pow (two_ne_zero), zero_mul, sub_zero, h4, sub_self]
  · have h₁ : θ x = 1 := θ.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
      exact hx)
    have hs := Real.mul_self_sqrt (hpos x).le
    simp only [φ, h₁, mul_one] at hs ⊢
    linear_combination hs

/-- The dilated jets of a smooth compactly supported function of a symbol of order `s` are
uniformly of order `14 s`. -/
private theorem exists_comp_dilated_jet_le {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) {f : ℕ → PT → ℝ} (hf : ∀ n, ContDiff ℝ ∞ (f n))
    {s C : ℝ} (hs : 0 ≤ s) (hC : 0 ≤ C)
    (hj : ∀ n t m, m ≤ 14 → ∀ y ξ, ‖iteratedFDeriv ℝ m
      (fun x : Space × Space ↦ f n (t, x.1, J ξ • x.2)) (y, (J ξ)⁻¹ • ξ)‖ ≤ C * J ξ ^ s) :
    ∃ C' ≥ (0 : ℝ), ∀ n t m, m ≤ 14 → ∀ y ξ, ‖iteratedFDeriv ℝ m
      (fun x : Space × Space ↦ φ (f n (t, x.1, J ξ • x.2))) (y, (J ξ)⁻¹ • ξ)‖ ≤
        C' * J ξ ^ (14 * s) := by
  have hB (i : ℕ) : ∃ B, ∀ x, ‖iteratedFDeriv ℝ i φ x‖ ≤ B :=
    (hφc.iteratedFDeriv i).exists_bound_of_continuous (hφ.continuous_iteratedFDeriv (by simp))
  choose B hB using hB
  have hB₀ (i : ℕ) : 0 ≤ B i := (norm_nonneg _).trans (hB i 0)
  let S := ∑ i ∈ Finset.range 15, B i
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hB₀ i
  refine ⟨(Nat.factorial 14 : ℝ) * S * (1 + C) ^ 14,by positivity, fun n t m hm y ξ ↦ ?_⟩
  have hx := one_le_japaneseBracket ξ
  have hx₀ := japaneseBracket_pos ξ
  have hp : 1 ≤ J ξ ^ s := Real.one_le_rpow hx hs
  let D := (1 + C) * J ξ ^ s
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le (by linarith only [hC]) hp
  have hfs : ContDiff ℝ ∞ (fun x : Space × Space ↦ f n (t, x.1, J ξ • x.2)) :=
    (hf n).comp (contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_snd.const_smul _)))
  have h := norm_iteratedFDeriv_comp_le (n := m) (N := ∞) hφ hfs (by simp) (y, (J ξ)⁻¹ • ξ)
    (C := S) (D := D)
    (fun i hi ↦ (hB i _).trans (Finset.single_le_sum (f := B) (fun i _ ↦ hB₀ i)
      (Finset.mem_range.2 (by omega))))
    (fun i hi hi' ↦ (hj n t i (hi'.trans hm) y ξ).trans
      ((mul_le_mul_of_nonneg_right (by linarith only : C ≤ 1 + C) (zero_le_one.trans hp)).trans
        (le_self_pow₀ hD (by omega))))
  refine h.trans ?_
  have h₁ : (Nat.factorial m : ℝ) ≤ Nat.factorial 14 :=Nat.cast_le.2 (Nat.factorial_le hm)
  have h₂ : D ^ m ≤ (1 + C) ^ 14 * J ξ ^ (14 * s) := by
    refine (pow_le_pow_right₀ hD hm).trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast (J ξ ^ s), ← Real.rpow_mul hx₀.le]
    congr 2
    push_cast
    ring
  exact (mul_le_mul (mul_le_mul_of_nonneg_right h₁ hS) h₂ (by positivity)
    (by positivity)).trans_eq (by ring)

/-- The midpoint pairing with an integrable kernel is the `L²` pairing with the operator. -/
private theorem midpoint_pairing_eq_apply {q : Slice} {u v : FT → ℂ}
    (hi : Integrable (highPhysicalMidpointKernel id q u v) (Measure.prod νs MFT)) :
    graphJoinMidpointPairing νs q u v =
      ∫ p, graphJoinPhysicalApplyRow q u p * conj (v p) ∂MFT := by
  unfold graphJoinMidpointPairing
  rw [integral_prod_symm _ hi]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  simp only [highPhysicalMidpointKernel, id_eq, integral_mul_const]
  rfl

/-- At each scale the operator of a compact smooth symbol is bounded on `L²`. -/
private theorem compact_symbol_apply_memLp {f : PT → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) {u : FT → ℂ} (hum : Measurable u) (hu : MemLp u 2 MFT) :
    let q : Slice := fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦ (f (t, y, ξ) : ℂ))
    Measurable (graphJoinPhysicalApplyRow q u) ∧ MemLp (graphJoinPhysicalApplyRow q u) 2 MFT ∧
      ∀ v : FT → ℂ, Measurable v → MemLp v 2 MFT →
        Integrable (highPhysicalMidpointKernel id q u v) (Measure.prod νs MFT) ∧
          Integrable (highPhysicalMidpointKernel id q v u) (Measure.prod νs MFT) := by
  intro q
  obtain ⟨hqm, M, hM, hqb⟩ := GraphJoinFailureSequence.exists_envelope_of_compact_symbol
    (Complex.ofRealCLM.contDiff.comp hf) (hfc.comp_left Complex.ofReal_zero)
  have h := memLp_timeWeylShiftIntegral (τ := volume) (ν := νs) (A := M) (u := u) 0 0
    (q := fun p : PT ↦ q p.1 p.2.1 p.2.2) hqm hum
    (.of_forall fun t ↦ .of_forall fun z ξ ↦ by
      rw [Real.rpow_zero, mul_one]
      exact hqb t z ξ)
    (by simpa only [sub_zero, abs_zero, add_zero, Real.rpow_zero, mul_one] using hM)
    (integral_nonneg fun z ↦ by
      rw [sub_zero, abs_zero, add_zero, Real.rpow_zero, mul_one]
      exact (norm_nonneg _).trans (hqb 0 z 0)) le_rfl
    (by simpa only [spatialFourierWeight_zero] using hu)
  have h₁ := h.1
  simp only [sub_zero, spatialFourierWeight_zero] at h₁
  refine ⟨measurable_timeWeylShiftIntegral (ν := νs) (q := fun p : PT ↦ q p.1 p.2.1 p.2.2) hqm hum,
    h₁, fun v hvm hv ↦ ⟨?_, ?_⟩⟩
  · exact integrable_high_separated_shift_kernel measurable_id hqm hM hqb hum hvm hu hv
  · exact integrable_high_separated_shift_kernel measurable_id hqm hM hqb hvm hum hv hu

private theorem symbol_hermitian (φ : PT → ℝ) (t : ℝ) (z ξ : Space) :
    conj (highSignedShiftAmplitude 0 (fun y ξ ↦ (φ (t, y, ξ) : ℂ)) (-z) ξ) =
      highSignedShiftAmplitude 0 (fun y ξ ↦ (φ (t, y, ξ) : ℂ)) z ξ := by
  have h := graph_join_real_symbol_hermitian (fun _ ↦ 0) (fun y ξ ↦ φ (t, y, ξ)) z ξ
  rwa [show (fun _ : Space ↦ ((0 : ℝ) : ℂ)) = 0 from funext fun _ ↦ Complex.ofReal_zero] at h

section Uniform

variable {f : ℕ → PT → ℝ} {u : ℕ → FT → ℂ}
  {K : Set Space} (hK : IsCompact K) {y₀ : Space} (hy₀ : y₀ ∉ K)
  (hf : ∀ n, ContDiff ℝ ∞ (f n)) (hfc : ∀ n, HasCompactSupport (f n))
  (hfK : ∀ n t y ξ, y ∉ K → f n (t, y, ξ) = 0)
  {s C : ℝ} (hs : 0 ≤ s) (hC : 0 ≤ C)
  (hj : ∀ n t m, m ≤ 14 → ∀ y ξ, ‖iteratedFDeriv ℝ m
    (fun x : Space × Space ↦ f n (t, x.1, J ξ • x.2)) (y, (J ξ)⁻¹ • ξ)‖ ≤ C * J ξ ^ s)
  (hum : ∀ n, Measurable (u n)) (hu : free_of_bounded_frequencies MFT u)

include hK hy₀ hf hfc hfK hs hC hj hum hu

/-- The squared operator norm on the states is the pairing with the squared symbol, up to an error
tending to zero. -/
private theorem tendsto_norm_sq_sub_pairing_sq (hs₂ : s + s < 1) :
    Tendsto (fun n ↦
      lpNorm (graphJoinPhysicalApplyRow (fun t ↦ highSignedShiftAmplitude 0
        (fun y ξ ↦ (f n (t, y, ξ) : ℂ))) (u n)) 2 MFT ^ 2 -
      (graphJoinMidpointPairing νs (fun t ↦ highSignedShiftAmplitude 0
        (fun y ξ ↦ ((f n (t, y, ξ) * f n (t, y, ξ) : ℝ) : ℂ))) (u n) (u n)).re) atTop (𝓝 0) := by
  obtain ⟨A, -, hA⟩ := exists_compact_symbol_amplitude_bounds hK hy₀ hf hfK hC hj
  choose W hW using hA
  have hQ (n : ℕ) := transport_compact_amplitude (Complex.ofRealCLM.contDiff.comp (hf n))
    ((hfc n).comp_left Complex.ofReal_zero)
  have h := (Complex.continuous_re.tendsto 0).comp (tendsto_symbol_product hK hy₀ hf hf hfc hfK hs hs
    hs₂ hC hj W (fun n t ↦ ⟨(hW n t).1.le, (hW n t).2.1.le, (hW n t).2.2.le⟩) (fun n ↦ (hQ n).1)
    (fun n t y ξ ↦ (hQ n).2.2 t y ξ) hum hu hum hu.1 hu.2.1)
  rw [Complex.zero_re] at h
  refine h.congr fun n ↦ ?_
  let q : Slice := fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦ (f n (t, y, ξ) : ℂ))
  let T := graphJoinPhysicalApplyRow q (u n)
  obtain ⟨hTm, hT, hI⟩ := compact_symbol_apply_memLp (hf n) (hfc n) (hum n) (hu.1 n)
  obtain ⟨i₁, i₂⟩ := hI T hTm hT
  have hsw := congrArg Complex.re (integral_high_physical_midpoint_conj_swap
    high_signed_shift_measure_map_neg (fun t z ξ ↦ symbol_hermitian (f n) t z ξ) i₁ i₂)
  rw [Complex.conj_re] at hsw
  have he : (graphJoinMidpointPairing νs q T (u n)).re = lpNorm T 2 MFT ^ 2 := by
    rw [← re_integral_mul_conj_self_eq_lpNorm_sq hT, ← midpoint_pairing_eq_apply i₁]
    exact hsw.symm
  change (graphJoinMidpointPairing νs q T (u n) - _).re = _
  rw [Complex.sub_re, he]

/-- (B.22): for real symbols bounded by `A` with uniform dilated jets of an order `s < 1 / 28`, the
operators are uniformly bounded along states leaving every bounded set of frequencies. -/
theorem exists_symbol_operator_bound (hs₁ : 28 * s < 1) {A : ℝ} (hfA : ∀ n p, |f n p| ≤ A) :
    ∃ B : ℝ, ∀ᶠ n in atTop, lpNorm (graphJoinPhysicalApplyRow (fun t ↦ highSignedShiftAmplitude 0
      (fun y ξ ↦ (f n (t, y, ξ) : ℂ))) (u n)) 2 MFT ≤ B := by
  let A' := A + 1
  have hA₀ : 0 ≤ A := (abs_nonneg _).trans (hfA 0 0)
  have hA' : 0 < A' := by linarith only [hA₀]
  obtain ⟨φ, hφ, hφc, hφ₀, hφs⟩ := exists_square_completion hA'
  obtain ⟨C', hC', hj'⟩ := exists_comp_dilated_jet_le hφ hφc hf hs hC hj
  obtain ⟨B, hB⟩ := hu.2.1
  have hB₀ : 0 ≤ B := lpNorm_nonneg.trans (hB 0)
  let b (n : ℕ) (p : PT) : ℝ := φ (f n p)
  have hb (n : ℕ) : ContDiff ℝ ∞ (b n) := hφ.comp (hf n)
  have hbc (n : ℕ) : HasCompactSupport (b n) := (hfc n).comp_left hφ₀
  have h₁ := tendsto_norm_sq_sub_pairing_sq hK hy₀ hf hfc hfK hs hC hj hum hu
    (by linarith only [hs, hs₁])
  have h₂ := tendsto_norm_sq_sub_pairing_sq hK hy₀ hb hbc
    (fun n t y ξ hy ↦ (congrArg φ (hfK n t y ξ hy)).trans hφ₀) (s := 14 * s)
    (by linarith only [hs]) hC' hj' hum hu (by linarith only [hs₁])
  have h₃ := h₁.add h₂
  rw [add_zero] at h₃
  refine ⟨√(1 + 4 * A' ^ 2 * B ^ 2), ?_⟩
  filter_upwards [h₃.eventually (gt_mem_nhds zero_lt_one)] with n hn
  apply Real.le_sqrt_of_sq_le
  let I (g : PT → ℝ) := graphJoinMidpointPairing νs
    (GraphJoinFailureSequence.symbolAmplitude (fun p ↦ (g p : ℂ))) (u n) (u n)
  let T := graphJoinPhysicalApplyRow (fun t ↦ highSignedShiftAmplitude 0
    (fun y ξ ↦ (f n (t, y, ξ) : ℂ))) (u n)
  let S := graphJoinPhysicalApplyRow (fun t ↦ highSignedShiftAmplitude 0
    (fun y ξ ↦ (b n (t, y, ξ) : ℂ))) (u n)
  obtain ⟨hSm, hS, hSI⟩ := compact_symbol_apply_memLp (hb n) (hbc n) (hum n) (hu.1 n)
  have hff : ContDiff ℝ ∞ (fun p ↦ f n p * f n p) := (hf n).mul (hf n)
  have hbb : ContDiff ℝ ∞ (fun p ↦ b n p * b n p) := (hb n).mul (hb n)
  have hffc : HasCompactSupport (fun p ↦ f n p * f n p) := (hfc n).mul_left (f := f n)
  have hbbc : HasCompactSupport (fun p ↦ b n p * b n p) := (hbc n).mul_left (f := b n)
  have hadd : I (fun p ↦ b n p * b n p) + I (fun p ↦ f n p * f n p) = (4 * A' : ℝ) * I (b n) := by
    rw [← midpoint_pairing_symbol_const_mul (4 * A') (b n)]
    have he : (fun p ↦ ((4 * A' * b n p : ℝ) : ℂ)) =
        (fun p ↦ ((b n p * b n p : ℝ) : ℂ)) + fun p ↦ ((f n p * f n p : ℝ) : ℂ) := by
      funext p
      rw [Pi.add_apply, ← Complex.ofReal_add, hφs (f n p) ((hfA n p).trans (by
        linarith only [show A' = A + 1 from rfl]))]
    have hsa := GraphJoinFailureSequence.symbolAmplitude_add
      (f₁ := fun p ↦ ((b n p * b n p : ℝ) : ℂ)) (f₂ := fun p ↦ ((f n p * f n p : ℝ) : ℂ))
      (Complex.ofRealCLM.contDiff.comp hbb) (hbbc.comp_left Complex.ofReal_zero)
      (Complex.ofRealCLM.contDiff.comp hff) (hffc.comp_left Complex.ofReal_zero)
    rw [he, hsa]
    unfold I graphJoinMidpointPairing
    refine (integral_add ((compact_symbol_apply_memLp hbb hbbc (hum n) (hu.1 n)).2.2 _ (hum n)
      (hu.1 n)).1 ((compact_symbol_apply_memLp hff hffc (hum n) (hu.1 n)).2.2 _ (hum n)
      (hu.1 n)).1).symm.trans ?_
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    simp only [highPhysicalMidpointKernel, Pi.add_apply]
    rw [add_mul, add_mul]
    rfl
  have hre := congrArg Complex.re hadd
  rw [Complex.add_re, Complex.re_ofReal_mul] at hre
  have hIb : I (b n) = ∫ p, S p * conj (u n p) ∂MFT :=
    midpoint_pairing_eq_apply (hSI _ (hum n) (hu.1 n)).1
  have hcs := (le_abs_self _).trans (abs_re_integral_mul_conj_le hS (hu.1 n))
  rw [← hIb] at hcs
  change lpNorm T 2 MFT ^ 2 - (I (fun p ↦ f n p * f n p)).re +
    (lpNorm S 2 MFT ^ 2 - (I (fun p ↦ b n p * b n p)).re) < 1 at hn
  change lpNorm T 2 MFT ^ 2 ≤ _
  have hU := pow_le_pow_left₀ lpNorm_nonneg (hB n) 2
  have hU' := mul_le_mul_of_nonneg_left hU (by positivity : 0 ≤ 4 * A' ^ 2)
  have hcs' := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 4 * A')
  have hsq := sq_nonneg (lpNorm S 2 MFT - 2 * A' * lpNorm (u n) 2 MFT)
  linarith only [hn, hre, hU', hcs', hsq]

/-- Pairings of the uniformly bounded tests with states tending to zero in `L²` tend to zero. -/
theorem tendsto_symbol_pairing_of_tendsto_zero (hs₁ : 28 * s < 1) {A : ℝ} (hfA : ∀ n p, |f n p| ≤ A)
    {v : ℕ → FT → ℂ} (hvm : ∀ n, Measurable (v n)) (hv : ∀ n, MemLp (v n) 2 MFT)
    (hv₀ : Tendsto (fun n ↦ lpNorm (v n) 2 MFT) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (graphJoinMidpointPairing νs (fun t ↦ highSignedShiftAmplitude 0
      (fun y ξ ↦ (f n (t, y, ξ) : ℂ))) (v n) (u n)).re) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := exists_symbol_operator_bound hK hy₀ hf hfc hfK hs hC hj hum hu hs₁ hfA
  have hz : Tendsto (fun n ↦ B * lpNorm (v n) 2 MFT) atTop (𝓝 0) := by
    simpa only [mul_zero] using hv₀.const_mul B
  refine squeeze_zero_norm' ?_ hz
  filter_upwards [hB] with n hn
  obtain ⟨hTm, hT, hI⟩ := compact_symbol_apply_memLp (hf n) (hfc n) (hum n) (hu.1 n)
  obtain ⟨i₁, i₂⟩ := hI (v n) (hvm n) (hv n)
  have hsw := congrArg Complex.re (integral_high_physical_midpoint_conj_swap
    high_signed_shift_measure_map_neg (fun t z ξ ↦ symbol_hermitian (f n) t z ξ) i₁ i₂)
  rw [Complex.conj_re] at hsw
  have he : (graphJoinMidpointPairing νs (fun t ↦ highSignedShiftAmplitude 0
      (fun y ξ ↦ (f n (t, y, ξ) : ℂ))) (v n) (u n)).re =
        (graphJoinMidpointPairing νs (fun t ↦ highSignedShiftAmplitude 0
          (fun y ξ ↦ (f n (t, y, ξ) : ℂ))) (u n) (v n)).re := by
    exact hsw.symm
  rw [he, midpoint_pairing_eq_apply i₁, Real.norm_eq_abs]
  exact (abs_re_integral_mul_conj_le hT (hv n)).trans (mul_le_mul_of_nonneg_right hn lpNorm_nonneg)

end Uniform
end NLW
