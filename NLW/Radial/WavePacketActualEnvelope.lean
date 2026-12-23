module

public import NLW.Radial.WavePacketActualUniform
public import NLW.Radial.WavePacketActualWave

import all NLW.Radial.JoinedConeRemainder
import NLW.Radial.JoinedWavePremise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The amplitudes of the incident waves of a chart

(5.6), for the incident waves in Lemma 6.2. The amplitudes `χ κ² q̂ᵢ(κ, y, l)` of the incident waves
of a chart have the properties used in the wave test, with constants which depend on common bounds
of the derivatives of the envelopes and the tapers only. In particular they do not depend on the
number of the packets of a chart, which grows as `ε → 0`.
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff Topology

namespace NLW

local notation "Harm" => {l : ℤ // l ≠ 0}
local notation "ω[" l "]" => (1 + |(l : ℝ)|)

private theorem mul_jets_at {f g : Space → ℂ} {x : Space} {A B η : ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (n : ℕ) (hA : 0 ≤ A) (hη : 0 ≤ η)
    (hfj : ∀ j ≤ n, ‖iteratedFDeriv ℝ j f x‖ ≤ A * η ^ j)
    (hgj : ∀ j ≤ n, ‖iteratedFDeriv ℝ j g x‖ ≤ B * η ^ j) :
    ‖iteratedFDeriv ℝ n (fun y => f y * g y) x‖ ≤ (2 : ℝ) ^ n * (A * B) * η ^ n := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn (m := (n : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨t, ht, hgt⟩ := hg.contDiffOn (m := (n : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp (inter_mem hs ht)
  have h := norm_iteratedFDerivWithin_mul_le (hfs.mono (hU.trans inter_subset_left))
    (hgt.mono (hU.trans inter_subset_right)) ho.uniqueDiffOn hx (n := n) le_rfl
  simp_rw [iteratedFDerivWithin_eq_of_joinedCone_mem_nhds (ho.mem_nhds hx)] at h
  refine h.trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * ((A * B) * η ^ n) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hjn := Finset.mem_range_succ_iff.mp hj
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact (mul_le_mul (hfj j hjn) (hgj _ (Nat.sub_le _ _)) (norm_nonneg _)
        (mul_nonneg hA (pow_nonneg hη _))).trans_eq (by
          rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hjn])
    _ = _ := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      ring

/-- The derivatives of `κ² h`, from the derivatives of `h` with the weight `(1 + κ)²`. -/
private theorem square_jets {a : ℝ} {h : ProfilePoint → ℂ} (hh : ContDiffOn ℝ ∞ h (profileDomain a))
    {C w : ℝ} (hC : 0 ≤ C) (hw : 0 < w) {m : ℕ} {z : ProfilePoint} (hz : a < z.1)
    (hj : ∀ n ≤ m, (1 + |z.1|) ^ 2 * (w * ‖iteratedFDerivWithin ℝ n h (profileDomain a) z‖) ≤ C) :
    ContDiffAt ℝ ∞ (fun z : ProfilePoint => (z.1 : ℂ) ^ 2 * h z) z ∧ ∀ n ≤ m,
      ‖iteratedFDeriv ℝ n (fun z : ProfilePoint => (z.1 : ℂ) ^ 2 * h z) z‖ ≤
        (2 : ℝ) ^ m * ((2 : ℝ) ^ m * (max 1 ‖(Complex.ofRealCLM.comp
          (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) : ProfilePoint →L[ℝ] ℂ)‖) ^ 2 * C) / w := by
  let P : ProfilePoint →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
  let D := max 1 ‖P‖
  have hD : 0 ≤ D := zero_le_one.trans (le_max_left _ _)
  have hnb : profileDomain a ∈ 𝓝 z :=
    mem_of_superset ((isOpen_lt continuous_const continuous_fst).mem_nhds hz)
      fun w hw => ⟨le_of_lt hw, mem_univ w.2⟩
  have hf := hh.contDiffAt hnb
  let t := 1 + |z.1|
  have ht : 0 < t := by positivity
  have hP (j : ℕ) : ‖iteratedFDeriv ℝ j P z‖ ≤ D * t := by
    cases j with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      change ‖(z.1 : ℂ)‖ ≤ D * t
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (le_add_of_nonneg_left zero_le_one).trans
        (le_mul_of_one_le_left ht.le (le_max_left _ _))
    | succ j =>
      exact (norm_joinedCone_linear_jet_le P j z).trans ((le_max_right _ _).trans
        (le_mul_of_one_le_right hD (le_add_of_nonneg_right (abs_nonneg _))))
  have hg (j : ℕ) (hjm : j ≤ m) : ‖iteratedFDeriv ℝ j h z‖ ≤ C / (w * t ^ 2) := by
    rw [le_div_iff₀ (mul_pos hw (pow_pos ht _)), mul_comm,
      ← iteratedFDerivWithin_eq_of_joinedCone_mem_nhds hnb]
    exact (le_of_eq (by ring)).trans (hj j hjm)
  have he : (fun z : ProfilePoint => (z.1 : ℂ) ^ 2 * h z) = fun z => P z * P z * h z :=
    funext fun z => by change (z.1 : ℂ) ^ 2 * _ = (z.1 : ℂ) * (z.1 : ℂ) * _; rw [pow_two]
  rw [he]
  refine ⟨(P.contDiff.contDiffAt.mul P.contDiff.contDiffAt).mul hf, fun n hn => ?_⟩
  have hp (j : ℕ) (hjn : j ≤ n) :
      ‖iteratedFDeriv ℝ j (fun z => P z * P z) z‖ ≤ (2 : ℝ) ^ m * (D * t * (D * t)) :=
    (norm_iteratedFDeriv_mul_uniform P.contDiff.contDiffAt P.contDiff.contDiffAt j
      (mul_nonneg hD ht.le) (fun a _ => hP a) (fun a _ => hP a)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hjn.trans hn)) (by positivity))
  refine (norm_iteratedFDeriv_mul_uniform (P.contDiff.contDiffAt.mul P.contDiff.contDiffAt) hf n
    (by positivity) hp fun j hjn => hg j (hjn.trans hn)).trans ?_
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (by positivity)).trans_eq
    (b := (2 : ℝ) ^ m * (((2 : ℝ) ^ m * (D * t * (D * t))) * (C / (w * t ^ 2)))) ?_
  change _ = (2 : ℝ) ^ m * ((2 : ℝ) ^ m * D ^ 2 * C) / w
  field_simp

variable {N : ℕ} {Λ : ℝ}

/-- The amplitude at phase zero is `χ κ² q̂ᵢ`. -/
private theorem amplitude_eq_mul (lam : ℝ × ℝ → ℝ) (L : Space →ᴬ[ℝ] ProfilePoint) (χ : Space → ℝ)
    (i : AngularIndex N) (l : Harm) :
    joinedConeAmplitude N Λ lam L χ 0 i l = fun y => (χ y : ℂ) * ((fun z : ProfilePoint =>
      (z.1 : ℂ) ^ 2 * joinedActualWaveIncidentHarmonic N Λ lam i l.1 z) ∘ L) y := by
  funext y
  have h : ballTimeCharacter (l.1 • angularLabel N i) 0 = 1 := by simp [ballTimeCharacter_apply]
  rw [joinedConeAmplitude, h, one_mul]
  rfl

/-- The derivatives of an amplitude, from those of `κ² q̂ᵢ` in the slow variables. -/
private theorem amplitude_jets {lam : ℝ × ℝ → ℝ} {L : Space →ᴬ[ℝ] ProfilePoint} {χ : Space → ℝ}
    {i : AngularIndex N} {l : Harm} {A E η : ℝ} (hχ : ContDiff ℝ ∞ χ) (hA : 0 ≤ A) (hη : 0 ≤ η)
    (hE : 0 ≤ E) (hL : ‖L.contLinear‖ ≤ η)
    (hχj : ∀ n ≤ 12, ∀ y, ‖iteratedFDeriv ℝ n (fun y => (χ y : ℂ)) y‖ ≤ A * η ^ n)
    (hf : ∀ y ∈ tsupport χ, ContDiffAt ℝ ∞ (fun z : ProfilePoint => (z.1 : ℂ) ^ 2 *
      joinedActualWaveIncidentHarmonic N Λ lam i l.1 z) (L y) ∧ ∀ n ≤ 12,
        ‖iteratedFDeriv ℝ n (fun z : ProfilePoint => (z.1 : ℂ) ^ 2 *
          joinedActualWaveIncidentHarmonic N Λ lam i l.1 z) (L y)‖ ≤ E) (y : Space) :
    ContDiffAt ℝ ∞ (joinedConeAmplitude N Λ lam L χ 0 i l) y ∧ ∀ n ≤ 12,
      ‖iteratedFDeriv ℝ n (joinedConeAmplitude N Λ lam L χ 0 i l) y‖ ≤
        (2 : ℝ) ^ 12 * (A * E) * η ^ n := by
  rw [amplitude_eq_mul]
  by_cases hy : y ∈ tsupport χ
  · obtain ⟨h₁, h₂⟩ := hf y hy
    have hl : ContDiff ℝ ∞ L := by
      rw [L.decomp]
      exact L.contLinear.contDiff.add contDiff_const
    have hg : ContDiff ℝ ∞ fun y => (χ y : ℂ) := Complex.ofRealCLM.contDiff.comp hχ
    have h₃ := h₁.comp y hl.contDiffAt
    refine ⟨hg.contDiffAt.mul h₃, fun n hn => ?_⟩
    refine (mul_jets_at hg.contDiffAt h₃ n hA hη (fun j hj => hχj j (hj.trans hn) y)
      fun j hj => (norm_joinedCone_affine_jet_le L y h₁ j).trans (mul_le_mul
        (h₂ j (hj.trans hn)) (pow_le_pow_left₀ (norm_nonneg _) hL _) (by positivity) hE)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hn) (mul_nonneg hA hE)) (pow_nonneg hη n)
  · have h₀ : (fun y => (χ y : ℂ) * ((fun z : ProfilePoint => (z.1 : ℂ) ^ 2 *
        joinedActualWaveIncidentHarmonic N Λ lam i l.1 z) ∘ L) y) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hy] with w hw
      rw [image_eq_zero_of_notMem_tsupport hw, Complex.ofReal_zero, zero_mul]
    refine ⟨contDiffAt_const.congr_of_eventuallyEq h₀, fun n _ => ?_⟩
    rw [(h₀.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_fun_zero, norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hA hE)) (pow_nonneg hη n)

/-- (5.6), for the incident waves in Lemma 6.2. For every envelope with the bounds `B` of its
derivatives, every affine chart of slope at most `η` and every taper with derivatives of the scale
`η`, supported in the domain of the incident waves, the amplitudes `χ κ² q̂ᵢ(κ, y, l)` have the
properties used in the wave test. The constant `D` depends on `N`, `Λ`, `B` and the bound `A` of the
taper only, and the constant of the bound of the waves is numerical. -/
theorem exists_isWavePacketAmplitude_cone (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) :
    ∃ δ > (0 : ℝ), ∀ B : ℕ → ℝ, (∀ m, 0 ≤ B m) → ∀ A ≥ (0 : ℝ), ∃ D ≥ (0 : ℝ),
      ∀ lam : ℝ × ℝ → ℝ, IsWavePacketEnvelope B lam →
      ∀ (L : Space →ᴬ[ℝ] ProfilePoint) (χ : Space → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ →
        (∀ y, |χ y| ≤ 1) → (∀ y ∈ tsupport χ, 1 - δ < (L y).1) →
        ∀ {η : ℝ}, 0 ≤ η → η ≤ 1 → ‖L.contLinear‖ ≤ η →
        (∀ n ≤ 12, ∀ y, ‖iteratedFDeriv ℝ n (fun y => (χ y : ℂ)) y‖ ≤ A * η ^ n) →
        IsWavePacketAmplitude N Λ D joinedConePrincipalConstant η
          (joinedConeAmplitude N Λ lam L χ 0) := by
  obtain ⟨δ₁, hδ₁, h⟩ := exists_uniform_incidentHarmonic_jets hN hΛ
  obtain ⟨δ₂, hδ₂, hwave⟩ := exists_norm_joinedActualWave_chartPrincipal_le hN hΛ
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun B hB A hA => ?_⟩
  choose C hC hjet using fun (i : AngularIndex N) (n : ℕ) => h B hB i 2 n 9
  let C₁ (i : AngularIndex N) : ℝ := ∑ n ∈ Finset.range 13, C i n
  have hC₁ (i : AngularIndex N) : 0 ≤ C₁ i := Finset.sum_nonneg fun n _ => hC i n
  let P : ProfilePoint →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
  let c : ℝ := (2 : ℝ) ^ 12 * ((2 : ℝ) ^ 12 * max 1 ‖P‖ ^ 2)
  have hc : 0 ≤ c := by positivity
  have hCi (i : AngularIndex N) : C₁ i ≤ ∑ i, C₁ i :=
    Finset.single_le_sum (fun j _ => hC₁ j) (Finset.mem_univ i)
  have hCs : 0 ≤ ∑ i, C₁ i := Finset.sum_nonneg fun i _ => hC₁ i
  let D : ℝ := (2 : ℝ) ^ 12 * (A * (c * ∑ i, C₁ i))
  have hD : 0 ≤ D := by positivity
  refine ⟨D, hD, fun lam hlam L χ hχ hχc hχb hs η hη hη₁ hL hχj => ?_⟩
  have key (i : AngularIndex N) (l : Harm) (y : Space) :
      ContDiffAt ℝ ∞ (joinedConeAmplitude N Λ lam L χ 0 i l) y ∧ ∀ n ≤ 12,
        ‖iteratedFDeriv ℝ n (joinedConeAmplitude N Λ lam L χ 0 i l) y‖ ≤
          D * η ^ n / ω[l.1] ^ 9 := by
    have hw : 0 < ω[l.1] ^ 9 := by positivity
    have hE : 0 ≤ c * (∑ i, C₁ i) / ω[l.1] ^ 9 := by positivity
    obtain ⟨h₁, h₂⟩ := amplitude_jets (Λ := Λ) (lam := lam) (i := i) (l := l) hχ hA hη hE hL hχj
      (fun y hy => by
        have hz : 1 - δ₁ < (L y).1 :=
          (sub_le_sub_left (min_le_left δ₁ δ₂) 1).trans_lt (hs y hy)
        obtain ⟨h₃, h₄⟩ := square_jets (m := 12) ((hjet i 0 lam hlam).1 l.1) (hC₁ i) hw hz
          fun n hn => ((hjet i n lam hlam).2 (L y) ⟨hz.le, mem_univ _⟩ l.1).trans
            (Finset.single_le_sum (f := C i) (fun j _ => hC i j) (Finset.mem_range.2 (by omega)))
        refine ⟨h₃, fun n hn => (h₄ n hn).trans (div_le_div_of_nonneg_right ?_ hw.le)⟩
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hCi i) hc)
        ring) y
    refine ⟨h₁, fun n hn => (h₂ n hn).trans_eq ?_⟩
    ring
  refine
    { smooth := fun i l => contDiff_iff_contDiffAt.2 fun y => (key i l y).1
      compact := fun i l => ?_
      opposite := fun i l y => joinedConeAmplitude_opposite N Λ lam L χ i l y
      size := fun i l y => ?_
      jets := fun i l j hj₁ hj₁₂ y => ?_
      wave := fun i θ y => ?_ }
  · refine hχc.of_isClosed_subset (isClosed_tsupport _) (closure_mono fun y hy h₀ => hy ?_)
    rw [amplitude_eq_mul]
    change ((χ y : ℝ) : ℂ) * _ = 0
    rw [h₀, Complex.ofReal_zero, zero_mul]
  · have h₁ := (key i l y).2 0 (by norm_num)
    rwa [norm_iteratedFDeriv_zero, pow_zero, mul_one] at h₁
  · refine ((key i l y).2 j hj₁₂).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_of_le_one hη hη₁ (by omega)) hD
  · have he (l : Harm) : wavePacketTwist (joinedConeAmplitude N Λ lam L χ 0) θ i l y =
        joinedConeAmplitude N Λ lam L χ θ i l y := by
      rw [joinedConeAmplitude_eq_character_mul N Λ lam L χ θ i l]
      rfl
    rw [wavePacketDirectionWave, tsum_congr fun l => by rw [he l]]
    by_cases hy : y ∈ tsupport χ
    · refine (le_of_eq ?_).trans (hwave lam hlam.smooth hlam.mem_Icc i (L y)
        ((sub_le_sub_left (min_le_right δ₁ δ₂) 1).trans (hs y hy).le) (χ y) (hχb y) θ y)
      refine congrArg norm (tsum_congr fun l => ?_)
      rw [joinedConeAmplitude, wavePacketFrequency]
      push_cast
      ring
    · have hz (l : Harm) : joinedConeAmplitude N Λ lam L χ θ i l y = 0 := by
        rw [joinedConeAmplitude, image_eq_zero_of_notMem_tsupport hy, Complex.ofReal_zero, zero_mul,
          mul_zero]
      simp only [hz, mul_zero, zero_mul, tsum_zero, norm_zero]
      exact div_nonneg joinedConePrincipalConstant_nonneg (Nat.cast_nonneg _)

end NLW
