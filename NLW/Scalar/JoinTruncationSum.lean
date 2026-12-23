module

public import NLW.Scalar.JoinMainSum
public import NLW.Scalar.JoinTruncationBracket
public import NLW.Scalar.JoinTruncationTerms
public import NLW.Scalar.JoinTruncationTransport

import NLW.Scalar.JoinOrderGain
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Comparison estimates for the joining truncation commutator

The two time derivatives, first-order transport, and two spatial brackets
share one comparison profile and one system of activation delays.
-/

public section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "I₁" => Option (Fin 3)
local notation "I₂" => Option (Fin 3 ⊕ (Fin 3 × Fin 3))
local notation "lam" => japaneseBracket
local notation "H[" h "," δ "]" => sourceScheduleScale h δ

/-- The five Fourier terms of the commutator with the truncation error, with
the coefficient indices and cycles normalization of `joinMainCommutator`.
Here `ρ` cuts off the physical convolution kernel. -/
@[expose] noncomputable def joinTruncationCommutator (ρ : 𝓢(Space, ℂ)) (h δ : ℝ)
    (c₁ : I₁ → ST → ℂ) (c₂ : I₂ → ST → ℂ) (b₁ : I₁ → ℝ → ℝ)
    (w wDt : ST → ℂ) : ST → ℂ :=
  let e : ST → ℂ := fun x ↦ joinError ρ h δ x.1 x.2
  let eDt : ST → ℂ := fun x ↦ deriv (fun a ↦ joinError ρ h δ a x.2) x.1
  let eDtt : ST → ℂ := fun x ↦ iteratedDeriv 2 (fun a ↦ joinError ρ h δ a x.2) x.1
  ((fun x ↦ 2 * eDt x * wDt x) + (fun x ↦ eDtt x * w x)) +
    (∑ i, joinTruncationTransport eDt (b₁ i) (c₁ i) (joinTransportSymbol i) w) +
    ((∑ i, joinTruncationBracket e (c₁ i) (fun x ↦ joinT1Symbol i x.2) wDt) +
      ∑ i, joinTruncationBracket e (c₂ i) (fun x ↦ joinT2Symbol i x.2) w)

private theorem join_t1_symbol_eq (i : I₁) : joinT1Symbol i = joinTransportSymbol i := rfl

private theorem measurable_norm_join_t2_symbol (i : I₂) :
    Measurable (joinT2Symbol i) ∧ ∀ ξ, ‖joinT2Symbol i ξ‖ ≤ lam ξ ^ (2 : ℕ) := by
  rcases i with _ | (i | ⟨i, j⟩)
  · exact ⟨measurable_const, fun ξ ↦ by
      simpa only [joinT2Symbol, Option.elim_none, norm_one] using
        (one_le_pow₀ (one_le_japaneseBracket ξ) : 1 ≤ lam ξ ^ (2 : ℕ))⟩
  · change Measurable (joinT1Symbol (some i)) ∧
      ∀ ξ, ‖joinT1Symbol (some i) ξ‖ ≤ lam ξ ^ (2 : ℕ)
    simp only [join_t1_symbol_eq]
    exact ⟨measurable_joinTransportSymbol _, fun ξ ↦
      (norm_joinTransportSymbol_le _ ξ).trans (le_self_pow₀ (one_le_japaneseBracket ξ) (by decide : (2 : ℕ) ≠ 0))⟩
  · simp only [joinT2Symbol, Option.elim_some, Sum.elim_inr, join_t1_symbol_eq]
    refine ⟨(measurable_joinTransportSymbol _).mul (measurable_joinTransportSymbol _), fun ξ ↦ ?_⟩
    rw [norm_mul, pow_two]
    exact mul_le_mul (norm_joinTransportSymbol_le _ _) (norm_joinTransportSymbol_le _ _)
      (norm_nonneg _) (japaneseBracket_pos _).le

private theorem lower_join_moment {c : Space → ℂ} (hc : Measurable c)
    {m n : ℕ} (hmn : m ≤ n) (hn : Integrable (fun z ↦ lam z ^ n * ‖c z‖)) :
    Integrable (fun z ↦ lam z ^ m * ‖c z‖) ∧
      (∫ z, lam z ^ m * ‖c z‖) ≤ ∫ z, lam z ^ n * ‖c z‖ := by
  have hle (z : Space) : lam z ^ m * ‖c z‖ ≤ lam z ^ n * ‖c z‖ :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_japaneseBracket z) hmn) (norm_nonneg _)
  have hm : Integrable (fun z ↦ lam z ^ m * ‖c z‖) :=
    hn.mono' ((lipschitzWith_japaneseBracket.continuous.measurable.pow_const m).mul
      hc.norm).aestronglyMeasurable (.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (japaneseBracket_pos z).le _) (norm_nonneg _))]
        exact hle z)
  exact ⟨hm, integral_mono hm hn hle⟩

private theorem join_profile_add_bound {μ : Measure ST} {H f : ℝ → ℝ}
    {u v : ST → ℂ} {b c : ℝ}
    (hu : MemLp (joinedErrorProfile H f u) 2 μ ∧ lpNorm (joinedErrorProfile H f u) 2 μ ≤ b)
    (hv : MemLp (joinedErrorProfile H f v) 2 μ ∧ lpNorm (joinedErrorProfile H f v) 2 μ ≤ c) :
    MemLp (joinedErrorProfile H f (u + v)) 2 μ ∧
      lpNorm (joinedErrorProfile H f (u + v)) 2 μ ≤ b + c := by
  have heq : joinedErrorProfile H f (u + v) =
      joinedErrorProfile H f u + joinedErrorProfile H f v := by
    funext x
    simp only [joinedErrorProfile, Pi.add_apply, smul_add]
  rw [heq]
  exact ⟨hu.1.add hv.1, (lpNorm_add_le hu.1 (by norm_num)).trans (add_le_add hu.2 hv.2)⟩

/-- Uniform late-start bounds for the entire truncation commutator at any
prescribed scale order. The coefficient bounds are on the normalized cycles
densities and allow a common reciprocal-scale loss of order `q`. The two
input profiles are the baseline order-zero and scale-weighted order-minus-one
profiles, respectively. -/
theorem exists_join_truncation_comparison_bounds (ρ : 𝓢(Space, ℂ))
    (hρ : (ρ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1)
    (a₀ : ℝ) (b₀ : ℕ → ℝ) {h δ : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) :
    ∃ (aₛ : ℝ) (b : ℕ → ℝ), a₀ ≤ aₛ ∧ (∀ j, b₀ j ≤ b j) ∧
      ∀ q R : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ {A t : ℕ → ℝ} {γ : ℝ}, (∀ j, 0 < t j) → (∀ j, 0 ≤ A j) →
          let B := fun j ↦ A j - Real.sqrt (A j)
          Tendsto B atTop atTop → Monotone B → (∀ j, b j ≤ B j) →
          ∀ {aStar : ℝ} {ν : Measure ℝ} [SFinite ν], aₛ ≤ aStar → (∀ᵐ a ∂ν, aStar ≤ a) →
          ∀ {c₁ : I₁ → ST → ℂ} {c₂ : I₂ → ST → ℂ} {b₁ : I₁ → ℝ → ℝ} {w wDt : ST → ℂ},
            (∀ i, Measurable (c₁ i)) → (∀ i, Measurable (c₂ i)) → (∀ i, Measurable (b₁ i)) →
            Measurable w → Measurable wDt →
            ∀ {M : ℝ}, 0 ≤ M →
            let H := H[h, δ]
            let f := smoothLevelLimit γ (δ / 32) A t
            let μ := ν.prod (volume : Measure Space)
            let V := fun x : ST ↦ Real.exp (γ * x.1) • w x
            let VDt := fun x : ST ↦ (Real.exp (γ * x.1) * (H x.1 * (lam x.2)⁻¹)) • wDt x
            let J := joinedErrorProfile H f (joinTruncationCommutator ρ h δ c₁ c₂ b₁ w wDt)
            (∀ i, ∀ᵐ a ∂ν, ‖b₁ i a‖ ≤ M * (H a ^ q)⁻¹) →
            (∀ i, ∀ᵐ a ∂ν, Integrable (fun z ↦ lam z ^ (5 : ℕ) * ‖c₁ i (a, z)‖) ∧
              (∫ z, lam z ^ (5 : ℕ) * ‖c₁ i (a, z)‖) ≤ M * (H a ^ q)⁻¹) →
            (∀ i, ∀ᵐ a ∂ν, Integrable (fun z ↦ lam z ^ (5 : ℕ) * ‖c₂ i (a, z)‖) ∧
              (∫ z, lam z ^ (5 : ℕ) * ‖c₂ i (a, z)‖) ≤ M * (H a ^ q)⁻¹) →
            MemLp V 2 μ → MemLp VDt 2 μ →
            MemLp J 2 μ ∧ lpNorm J 2 μ ≤
              (C * (1 + M) * H aStar ^ R) * (lpNorm V 2 μ + lpNorm VDt 2 μ) := by
  obtain ⟨a₁, b₁, ha₁, hb₁, htime⟩ := exists_join_truncation_time_term_bounds ρ hρ a₀ b₀ hh hh₁ hδ
  obtain ⟨a₂, b₂, ha₂, hb₂, htransport⟩ :=
    exists_join_truncation_transport_sum_bounds ρ hρ a₁ b₁ hh hh₁ hδ
  obtain ⟨a₃, b₃, ha₃, hb₃, hbracket⟩ :=
    exists_join_truncation_bracket_sum_bounds ρ hρ a₂ b₂ hh hh₁ hδ
  refine ⟨a₃, b₃, ha₁.trans (ha₂.trans ha₃), fun i ↦ (hb₁ i).trans ((hb₂ i).trans (hb₃ i)), ?_⟩
  intro q R
  obtain ⟨D, hD, htime⟩ := htime R
  obtain ⟨Ct, hCt, htransport⟩ := htransport q R
  obtain ⟨C₁, hC₁, hbracket₁⟩ := hbracket 1 1 1 q R
  obtain ⟨C₂, hC₂, hbracket₂⟩ := hbracket 2 0 0 q R
  refine ⟨D + (Fintype.card I₁ : ℝ) * (17 * Ct + C₁) + (Fintype.card I₂ : ℝ) * C₂,
    by positivity, ?_⟩
  intro A t γ ht hA B hB hmono hb aStar ν _ ha haν c₁ c₂ bconst w wDt hc₁ hc₂ hbc hw hwDt
    M hM H f μ V VDt J hconst hm₁ hm₂ hV hVDt
  have haμ : ∀ᵐ x ∂μ, aStar ≤ x.1 := by
    apply (ae_prod_iff_ae_ae (measurableSet_le measurable_const measurable_fst)).2
    exact haν.mono fun a h ↦ .of_forall fun _ ↦ h
  have hpow : 0 ≤ H aStar ^ R := by
    exact pow_nonneg (mul_nonneg hh.le (Real.exp_pos _).le) _
  have hT := (htime ht hA hB hmono (fun j ↦ (hb₂ j).trans ((hb₃ j).trans (hb j)))
    (ha₂.trans (ha₃.trans ha)) haμ hV hVDt).2.2
  have hTransport := htransport ht hA hB hmono (fun j ↦ (hb₃ j).trans (hb j))
    (ha₃.trans ha) haν (Finset.univ : Finset I₁) id (bconst := bconst) (c := c₁) hw
    (M₀ := fun _ ↦ M) (M₁ := fun _ ↦ M) (fun i _ ↦
      ⟨hbc i, hc₁ i, hM, hM, (hconst i).mp ((hm₁ i).mono fun a ⟨hi, hbound⟩ hci ↦ by
        obtain ⟨hi₄, h₄⟩ := lower_join_moment ((hc₁ i).comp measurable_prodMk_left)
          (by decide : 4 ≤ 5) hi
        exact ⟨hci, hi₄, h₄.trans hbound⟩)⟩) hV
  have hU₁ : MemLp (fun x : ST ↦ (Real.exp (γ * x.1) * H x.1 ^ (1 : ℕ)) •
      (lam x.2 ^ (-(1 : ℤ)) • wDt x)) 2 μ := by
    simpa only [zpow_neg, zpow_one, pow_one, smul_smul, mul_assoc] using hVDt
  have hU₂ : MemLp (fun x : ST ↦ (Real.exp (γ * x.1) * H x.1 ^ (0 : ℕ)) •
      (lam x.2 ^ (-(0 : ℤ)) • w x)) 2 μ := by
    simpa only [neg_zero, zpow_zero, pow_zero, one_smul, mul_one] using hV
  have hS₁ := hbracket₁ ht hA hB hmono hb ha haν (Finset.univ : Finset I₁)
    (c := c₁) (r := fun i x ↦ joinT1Symbol i x.2) hwDt (D := fun _ ↦ 1) (M := fun _ ↦ M)
    (fun i _ ↦ ⟨hc₁ i, (join_t1_symbol_eq i ▸ measurable_joinTransportSymbol i).comp measurable_snd,
      zero_le_one, hM, fun _ η ↦ by
        simpa only [join_t1_symbol_eq, one_mul, pow_one] using norm_joinTransportSymbol_le i η,
      hm₁ i⟩) hU₁
  have hS₂ := hbracket₂ ht hA hB hmono hb ha haν (Finset.univ : Finset I₂)
    (c := c₂) (r := fun i x ↦ joinT2Symbol i x.2) hw (D := fun _ ↦ 1) (M := fun _ ↦ M)
    (fun i _ ↦ ⟨hc₂ i, (measurable_norm_join_t2_symbol i).1.comp measurable_snd,
      zero_le_one, hM, fun _ η ↦ by simpa only [one_mul] using (measurable_norm_join_t2_symbol i).2 η,
      hm₂ i⟩) hU₂
  simp only [id_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hTransport
  simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.cast_one, zpow_neg, zpow_one, pow_one, smul_smul, mul_assoc] at hS₁
  simp only [Nat.cast_zero, neg_zero, zpow_zero, pow_zero, one_smul, mul_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hS₂
  have hsum := join_profile_add_bound (join_profile_add_bound hT hTransport)
    (join_profile_add_bound hS₁ hS₂)
  refine ⟨hsum.1, hsum.2.trans ?_⟩
  let N := lpNorm V 2 μ + lpNorm VDt 2 μ
  have hN : 0 ≤ N := add_nonneg lpNorm_nonneg lpNorm_nonneg
  have hVle : lpNorm V 2 μ ≤ N := le_add_of_nonneg_right lpNorm_nonneg
  have hVDtle : lpNorm VDt 2 μ ≤ N := le_add_of_nonneg_left lpNorm_nonneg
  have hMle : M ≤ 1 + M := le_add_of_nonneg_left zero_le_one
  have hOne : 1 ≤ 1 + M := le_add_of_nonneg_right hM
  calc
    _ ≤ (D * H aStar ^ R) * N +
        ((Fintype.card I₁ : ℝ) * (Ct * (M + 16 * M) * H aStar ^ R)) * N +
        (((Fintype.card I₁ : ℝ) * (C₁ * M * H aStar ^ R)) * N +
         ((Fintype.card I₂ : ℝ) * (C₂ * M * H aStar ^ R)) * N) := by
      apply add_le_add
      · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hVle (by positivity))
      · apply add_le_add
        · convert mul_le_mul_of_nonneg_left hVDtle (show 0 ≤
              (Fintype.card I₁ : ℝ) * (C₁ * M * H aStar ^ R) by positivity) using 1
          ring
        · exact mul_le_mul_of_nonneg_left hVle (by positivity)
    _ = (D + ((Fintype.card I₁ : ℝ) * (17 * Ct + C₁) + (Fintype.card I₂ : ℝ) * C₂) * M) *
        H aStar ^ R * N := by ring
    _ ≤ _ := by
      gcongr
      calc
        _ = D * 1 + ((Fintype.card I₁ : ℝ) * (17 * Ct + C₁) + (Fintype.card I₂ : ℝ) * C₂) * M := by ring
        _ ≤ D * (1 + M) +
            ((Fintype.card I₁ : ℝ) * (17 * Ct + C₁) + (Fintype.card I₂ : ℝ) * C₂) * (1 + M) := by
          gcongr
        _ = _ := by ring

/-- Every positive integer power of the small scale is bounded by the
comparison rate once the logarithm of the reciprocal scale reaches one. -/
theorem join_scale_pow_le_log_rate {H : ℝ} (hH : 0 < H) (hH₁ : H ≤ 1)
    (hL : 1 ≤ Real.log H⁻¹) {R : ℕ} (hR : 1 ≤ R) :
    H ^ R ≤ Real.log H⁻¹ ^ (-(3 / 4) : ℝ) := by
  have hlog : Real.log H⁻¹ ≤ H⁻¹ :=
    (Real.log_le_sub_one_of_pos (inv_pos.mpr hH)).trans (sub_le_self _ zero_le_one)
  have hpow : Real.log H⁻¹ ^ (3 / 4 : ℝ) ≤ H⁻¹ :=
    (Real.rpow_le_self_of_one_le hL (by norm_num)).trans hlog
  have hpos : 0 < Real.log H⁻¹ := zero_lt_one.trans_le hL
  rw [Real.rpow_neg hpos.le]
  calc
    H ^ R ≤ H ^ (1 : ℕ) := pow_le_pow_of_le_one hH.le hH₁ hR
    _ = (H⁻¹)⁻¹ := by rw [pow_one, inv_inv]
    _ ≤ _ := (inv_le_inv₀ (inv_pos.mpr hH) (Real.rpow_pos_of_pos hpos _)).2 hpow

private theorem join_input_norm_bound {μ : Measure ST} {U V : ST → ℂ} {c : ℝ}
    (hc : 0 ≤ c) (hU : Measurable U) (hV : MemLp V 2 μ)
    (hle : ∀ᵐ x ∂μ, ‖U x‖ ≤ c * ‖V x‖) :
    MemLp U 2 μ ∧ lpNorm U 2 μ ≤ c * lpNorm V 2 μ := by
  have hmajor := hV.const_smul c
  have hcmp : ∀ᵐ x ∂μ, ‖U x‖ ≤ ‖(c • V) x‖ :=
    hle.mono fun x hx ↦ by
      simpa only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc] using hx
  refine ⟨hmajor.of_le hU.aestronglyMeasurable hcmp, ?_⟩
  calc
    _ ≤ lpNorm (c • V) 2 μ := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      exact ENNReal.toReal_mono hmajor.eLpNorm_ne_top (eLpNorm_mono_ae hU.aestronglyMeasurable hcmp)
    _ = _ := by rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hc]

private theorem norm_join_constant_le_envelope {ν : Measure ℝ} {B : Space → ℝ}
    {c : I₁ → ST → ℂ} {b : I₁ → ℝ → ℝ}
    (hcoeff : ∀ᵐ a ∂ν, ∀ᵐ z ∂joinMainShiftMeasure,
      ‖joinMainShiftCoefficient c (fun i a ↦ (b i a : ℂ)) none (a, z)‖ + (1 + lam z / 2) *
        ‖joinMainTransportLinear (joinMainShiftCoefficient c (fun i a ↦ (b i a : ℂ))) (a, z)‖ ≤ B z)
    (i : I₁) : ∀ᵐ a ∂ν, ‖b i a‖ ≤ B 0 := by
  have hdirac : Measure.dirac (0 : Space) ≤ joinMainShiftMeasure := by
    rw [joinMainShiftMeasure]
    exact Measure.le_add_left le_rfl
  filter_upwards [hcoeff] with a ha
  let L := joinMainTransportLinear (joinMainShiftCoefficient c (fun j a ↦ (b j a : ℂ))) (a, 0)
  have h0 : ‖(b none a : ℂ)‖ + (1 + lam (0 : Space) / 2) * ‖L‖ ≤ B 0 := by
    have hdiracAE : ∀ᵐ z ∂Measure.dirac (0 : Space),
        ‖joinMainShiftCoefficient c (fun i a ↦ (b i a : ℂ)) none (a, z)‖ + (1 + lam z / 2) *
          ‖joinMainTransportLinear (joinMainShiftCoefficient c (fun i a ↦ (b i a : ℂ))) (a, z)‖ ≤ B z :=
      ae_mono hdirac ha
    rw [ae_dirac_eq] at hdiracAE
    have hz := eventually_pure.mp hdiracAE
    have hc0 : joinMainShiftCoefficient c (fun i a ↦ (b i a : ℂ)) none (a, 0) =
        (b none a : ℂ) := by simp [joinMainShiftCoefficient]
    change ‖joinMainShiftCoefficient c (fun i a ↦ (b i a : ℂ)) none (a, 0)‖ +
      (1 + lam (0 : Space) / 2) * ‖L‖ ≤ B 0 at hz
    rwa [hc0] at hz
  have hfac : 1 ≤ 1 + lam (0 : Space) / 2 :=
    le_add_of_nonneg_right (div_nonneg (japaneseBracket_pos _).le zero_le_two)
  have hL : ‖L‖ ≤ (1 + lam (0 : Space) / 2) * ‖L‖ := le_mul_of_one_le_left (norm_nonneg _) hfac
  cases i with
  | none =>
    rw [← Complex.norm_real]
    exact (le_add_of_nonneg_right ((norm_nonneg _).trans hL)).trans h0
  | some i =>
    classical
    let v : Space := PiLp.single 2 i 1
    have hv : L v = (b (some i) a : ℂ) * Complex.I := by
      unfold L
      rw [joinMainTransportLinear_apply, Finset.sum_eq_single i]
      · simp [joinMainShiftCoefficient, joinT1Symbol, v, PiLp.single_apply, mul_comm]
      · intro j _ hji
        simp [joinT1Symbol, v, PiLp.single_apply, hji]
      · simp
    have hb : ‖b (some i) a‖ ≤ ‖L‖ := by
      simpa only [hv, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, v,
        PiLp.norm_single, norm_one] using L.le_opNorm v
    exact (hb.trans (hL.trans (le_add_of_nonneg_left (norm_nonneg _)))).trans h0

/-- The main and kernel-truncation commutators obey one logarithmic comparison
estimate on all sufficiently late starts. Both parts use the same normalized
coefficient arrays and scheduled input profiles. The two schedule
requirements govern delay of activation and smallness at the active count. -/
theorem exists_join_main_and_truncation_comparison_bound {h δ s M N a₀ : ℝ} (ρ : 𝓢(Space, ℂ))
    (hρ : (ρ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1)
    (b₀ : ℕ → ℝ)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (hs : 0 < s) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (c₁ : I₁ → ST → ℂ) (c₂ : I₂ → ST → ℂ) (b₁ : I₁ → ℝ → ℝ)
    (hc₁ : ∀ i, Measurable (c₁ i)) (hc₂ : ∀ i, Measurable (c₂ i))
    (hb₁ : ∀ i, Measurable (b₁ i))
    (C : ℕ → ℝ) (hC : ∀ n, 0 ≤ C n)
    (hm₁ : ∀ i, ∀ᵐ a ∂volume.restrict (Ioi a₀),
      Integrable (fun z ↦ ‖z‖ * ‖c₁ i (a, z)‖) ∧ (∫ z, ‖z‖ * ‖c₁ i (a, z)‖) ≤ M)
    (hm₂ : ∀ i, ∀ᵐ a ∂volume.restrict (Ioi a₀),
      Integrable (fun z ↦ ‖z‖ * ‖c₂ i (a, z)‖) ∧ (∫ z, ‖z‖ * ‖c₂ i (a, z)‖) ≤ M)
    (hfull₁ : ∀ i n, ∀ᵐ a ∂volume.restrict (Ioi a₀),
      Integrable (fun z ↦ lam z ^ n * ‖c₁ i (a, z)‖) ∧
      (∫ z, lam z ^ n * ‖c₁ i (a, z)‖) ≤ C n * H[h, δ] a ^ (-(((n + 5 : ℕ) : ℝ) / 2)))
    (hfull₂ : ∀ i n, ∀ᵐ a ∂volume.restrict (Ioi a₀),
      Integrable (fun z ↦ lam z ^ n * ‖c₂ i (a, z)‖) ∧
      (∫ z, lam z ^ n * ‖c₂ i (a, z)‖) ≤ C n * H[h, δ] a ^ (-(((n + 5 : ℕ) : ℝ) / 2)))
    (B : Space → ℝ)
    (hcoeff : ∀ᵐ a ∂volume.restrict (Ioi a₀), ∀ᵐ z ∂joinMainShiftMeasure,
      ‖joinMainShiftCoefficient c₁ (fun i a ↦ (b₁ i a : ℂ)) none (a, z)‖ + (1 + lam z / 2) *
        ‖joinMainTransportLinear (joinMainShiftCoefficient c₁ (fun i a ↦ (b₁ i a : ℂ))) (a, z)‖ ≤ B z)
    (hmoment : ∀ n ∈ ({2, 4} : Set ℕ), Integrable (fun z ↦ B z * (2 * lam z) ^ n) joinMainShiftMeasure)
    (hbound : ∀ n ∈ ({2, 4} : Set ℕ), (∫ z, B z * (2 * lam z) ^ n ∂joinMainShiftMeasure) ≤ N) :
    ∃ (b : ℕ → ℝ) (ε : ℕ → ℝ), (∀ i, b₀ i ≤ b i) ∧ (∀ i, ε i ∈ Ioc (0 : ℝ) 1) ∧
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ aStar in atTop,
      ∀ (A t K : ℕ → ℝ) (γ : ℝ) (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i)
        (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
      Monotone (fun i ↦ A i - Real.sqrt (A i)) →
      (∀ i, b i ≤ A i - Real.sqrt (A i)) →
      (∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ A i - Real.sqrt (A i)) →
      (∀ᵐ a ∂volume.restrict (Ioi aStar),
        H[h, δ] a ≤ ε ((sourceActiveLevels _ hB a).card)) →
      ∀ {w wDt : ST → ℂ}, Measurable w → Measurable wDt →
      let μ := (volume.restrict (Ioi aStar)).prod (volume : Measure Space)
      let H := H[h, δ]
      let f := smoothLevelLimit γ (δ / 32) A t
      let W := sourcePlusWeight (sourceActiveLevels _ hB) K (smoothStageIncrement A t δ)
        (fun a ↦ γ * a) H s⁻¹
      let g := fun x ↦ W x • w x
      let gDt := fun x ↦ (W x * (lam x.2 + (H x.1)⁻¹)⁻¹) • wDt x
      let v := joinedErrorProfile H f
        (joinMainCommutator h δ c₁ c₂ (fun i a ↦ (b₁ i a : ℂ)) w wDt +
          joinTruncationCommutator ρ h δ c₁ c₂ b₁ w wDt)
      MemLp g 2 μ → MemLp gDt 2 μ → MemLp v 2 μ ∧ lpNorm v 2 μ ≤
        (D * Real.log (H aStar)⁻¹ ^ (-(3 / 4) : ℝ)) * (lpNorm g 2 μ + lpNorm gDt 2 μ) := by
  obtain ⟨ε, hε, Dm, hDm, hmain⟩ := exists_join_main_comparison_bound hh hh₁ hδ hs hM hN
    c₁ c₂ (fun i a ↦ (b₁ i a : ℂ)) hc₁ hc₂
    (fun i ↦ Complex.continuous_ofReal.measurable.comp (hb₁ i))
    C hC hm₁ hm₂ hfull₁ hfull₂ B hcoeff hmoment hbound
  obtain ⟨aₛ, b, haₛ, hb, htrunc⟩ := exists_join_truncation_comparison_bounds ρ hρ a₀ b₀ hh hh₁ hδ
  obtain ⟨Dt, hDt, htrunc⟩ := htrunc 5 1
  let M₅ := max (B 0) (C 5)
  have hM₅ : 0 ≤ M₅ := (hC 5).trans (le_max_right _ _)
  refine ⟨b, ε, hb, hε, Dm + 2 * (Dt * (1 + M₅)), by positivity, ?_⟩
  filter_upwards [hmain, eventually_ge_atTop aₛ, eventually_join_order_gain_tail hh hδ hs]
    with aStar hmain ha hlate
  intro A t K γ ht hA hB hmono hbAB hdelay hsmall w wDt hw hwDt μ H f W g gDt v hg hgDt
  let ν : Measure ℝ := volume.restrict (Ioi aStar)
  have haν : ∀ᵐ a ∂ν, aStar ≤ a :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ hx ↦ hx.le
  have hν : ν ≤ volume.restrict (Ioi a₀) := restrict_mono (Ioi_subset_Ioi (haₛ.trans ha)) le_rfl
  have haμ : ∀ᵐ x ∂μ, 0 ≤ x.1 := by
    apply (ae_prod_iff_ae_ae (measurableSet_le measurable_const measurable_fst)).2
    exact haν.mono fun a haz ↦ .of_forall fun _ ↦ hlate.1.trans haz
  have hH (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hH₁ {a : ℝ} (haz : 0 ≤ a) : H a ≤ 1 := by
    unfold H sourceScheduleScale
    exact (mul_le_mul hh₁ (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hδ.le) haz)) (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
  have hW {x : ST} (hx : 0 ≤ x.1) : Real.exp (γ * x.1) ≤ W x := by
    unfold W
    rw [sourcePlusWeight, thresholdWeightPlus, thresholdWeight, Real.exp_le_exp]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦
      (smoothStageIncrement_nonneg_le (ht i) (hA i) hδ.le hx).1)
  let V := fun x : ST ↦ Real.exp (γ * x.1) • w x
  let VDt := fun x : ST ↦ (Real.exp (γ * x.1) * (H x.1 * (lam x.2)⁻¹)) • wDt x
  have hVm : Measurable V := (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst)).smul hw
  have hHm : Measurable H := (show Continuous H by unfold H sourceScheduleScale; fun_prop).measurable
  have hlam : Measurable (fun x : ST ↦ lam x.2) :=
    lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd
  have hVDtm : Measurable VDt :=
    ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst)).mul
      ((hHm.comp measurable_fst).mul hlam.inv)).smul hwDt
  have hV := join_input_norm_bound zero_le_one hVm hg (haμ.mono fun x hx ↦ by
    have hp := Real.exp_pos (γ * x.1)
    simp only [V, g, norm_smul, Real.norm_of_nonneg hp.le,
      Real.norm_of_nonneg (hp.le.trans (hW hx)), one_mul]
    exact mul_le_mul_of_nonneg_right (hW hx) (norm_nonneg _))
  have hVDt := join_input_norm_bound (by norm_num : (0 : ℝ) ≤ 2) hVDtm hgDt (haμ.mono fun x hx ↦ by
    have hl := japaneseBracket_pos x.2
    have he := Real.exp_pos (γ * x.1)
    have hi : 0 < (H x.1)⁻¹ := inv_pos.mpr (hH _)
    have hsum := add_pos hl hi
    have hinv : (lam x.2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_japaneseBracket _)
    have hratio : (H x.1 * (lam x.2)⁻¹) * (lam x.2 + (H x.1)⁻¹) ≤ 2 := by
      have heq : (H x.1 * (lam x.2)⁻¹) * (lam x.2 + (H x.1)⁻¹) =
          H x.1 + (lam x.2)⁻¹ := by
        rw [mul_add, mul_assoc, inv_mul_cancel₀ hl.ne', mul_one,
          mul_right_comm (H x.1), mul_inv_cancel₀ (hH _).ne', one_mul]
      rw [heq]
      exact (add_le_add (hH₁ hx) hinv).trans_eq (by norm_num)
    have hmul : H x.1 * (lam x.2)⁻¹ ≤ 2 * (lam x.2 + (H x.1)⁻¹)⁻¹ :=
      (le_div_iff₀ hsum).2 hratio
    have hcoeff : Real.exp (γ * x.1) * (H x.1 * (lam x.2)⁻¹) ≤
        2 * (W x * (lam x.2 + (H x.1)⁻¹)⁻¹) := by
      calc
        _ ≤ W x * (2 * (lam x.2 + (H x.1)⁻¹)⁻¹) :=
          mul_le_mul (hW hx) hmul (mul_nonneg (hH _).le (inv_nonneg.mpr hl.le))
            (he.le.trans (hW hx))
        _ = _ := by ring
    change ‖(Real.exp (γ * x.1) * (H x.1 * (lam x.2)⁻¹)) • wDt x‖ ≤
      2 * ‖(W x * (lam x.2 + (H x.1)⁻¹)⁻¹) • wDt x‖
    rw [norm_smul, norm_smul,
      Real.norm_of_nonneg (mul_nonneg he.le (mul_nonneg (hH _).le (inv_nonneg.mpr hl.le))),
      Real.norm_of_nonneg (mul_nonneg (he.le.trans (hW hx)) (inv_nonneg.mpr hsum.le))]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcoeff (norm_nonneg (wDt x)))
  have hconst₅ (i : I₁) : ∀ᵐ a ∂ν, ‖b₁ i a‖ ≤ M₅ * (H a ^ (5 : ℕ))⁻¹ := by
    filter_upwards [ae_mono hν (norm_join_constant_le_envelope hcoeff i), haν] with a hb ha
    have hsmall : H a ^ (5 : ℕ) ≤ 1 := pow_le_one₀ (hH a).le (hH₁ (hlate.1.trans ha))
    exact (hb.trans (le_max_left _ _)).trans
      (le_mul_of_one_le_right hM₅ ((one_le_inv₀ (pow_pos (hH a) _)).2 hsmall))
  have hmom₅ {c : ST → ℂ}
      (hc : ∀ᵐ a ∂volume.restrict (Ioi a₀), Integrable (fun z ↦ lam z ^ (5 : ℕ) * ‖c (a, z)‖) ∧
        (∫ z, lam z ^ (5 : ℕ) * ‖c (a, z)‖) ≤ C 5 * H a ^ (-(((5 + 5 : ℕ) : ℝ) / 2))) :
      ∀ᵐ a ∂ν, Integrable (fun z ↦ lam z ^ (5 : ℕ) * ‖c (a, z)‖) ∧
        (∫ z, lam z ^ (5 : ℕ) * ‖c (a, z)‖) ≤ M₅ * (H a ^ (5 : ℕ))⁻¹ := by
    filter_upwards [ae_mono hν hc] with a ⟨hint, hbound⟩
    refine ⟨hint, hbound.trans ?_⟩
    rw [show -(((5 + 5 : ℕ) : ℝ) / 2) = -((5 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (hH a).le, Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr (pow_nonneg (hH a).le _))
  obtain ⟨htrM, htrN⟩ := htrunc ht hA hB hmono hbAB ha haν hc₁ hc₂ hb₁ hw hwDt hM₅
    hconst₅ (fun i ↦ hmom₅ (hfull₁ i 5)) (fun i ↦ hmom₅ (hfull₂ i 5)) hV.1 hVDt.1
  have hrate := join_scale_pow_le_log_rate (hH aStar) (hH₁ hlate.1) hlate.2.1 (R := 1) le_rfl
  let Lrate := Real.log (H aStar)⁻¹ ^ (-(3 / 4) : ℝ)
  have htrBound : _ ≤ (2 * (Dt * (1 + M₅)) * Lrate) * (lpNorm g 2 μ + lpNorm gDt 2 μ) :=
    htrN.trans (calc
      _ ≤ (Dt * (1 + M₅) * Lrate) * (lpNorm g 2 μ + 2 * lpNorm gDt 2 μ) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hrate (by positivity))
          (add_le_add (by simpa only [one_mul] using hV.2) hVDt.2)
          (add_nonneg lpNorm_nonneg lpNorm_nonneg)
          (mul_nonneg (by positivity) (Real.rpow_nonneg (zero_le_one.trans hlate.2.1) _))
      _ ≤ (Dt * (1 + M₅) * Lrate) * (2 * lpNorm g 2 μ + 2 * lpNorm gDt 2 μ) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (le_mul_of_one_le_left (show 0 ≤ lpNorm g 2 μ from lpNorm_nonneg)
            (by norm_num : (1 : ℝ) ≤ 2)) le_rfl)
          (mul_nonneg (by positivity) (Real.rpow_nonneg (zero_le_one.trans hlate.2.1) _))
      _ = _ := by ring)
  have hm := hmain A t K γ ht hA hB hdelay hsmall hw hwDt hg hgDt
  have hsum := join_profile_add_bound hm ⟨htrM, htrBound⟩
  exact ⟨hsum.1, hsum.2.trans_eq (by dsimp only [Lrate]; ring)⟩

end NLW
