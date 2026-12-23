module

public import NLW.Scalar.TerminalCommutatorDecay
public import NLW.Scalar.JoinError
public import NLW.Scalar.JoinBracketEstimate

import all NLW.Scalar.JoinBracketEstimate
import NLW.Scalar.JoinedSchedule
import NLW.Scalar.TerminalCoefficient
import NLW.Scalar.TerminalForcing
import NLW.Scalar.SliceMeasurable
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Tactic.NormNum

/-! # Decay of the localized join commutator -/

public section

noncomputable section

open Filter Set MeasureTheory FourierTransform
open scoped ContDiff ENNReal SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "λ₀" => japaneseBracket
local notation "τ" => fun b : ℝ ↦ Measure.restrict (volume : Measure ℝ) (Ioi b)

private theorem joinWaveDecay_coefficient_slice {K : Set Space} (hK : IsCompact K)
    {f : Space → ℂ} (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ K) (j : ℕ)
    {B : ℝ} (hB : 0 ≤ B)
    (hj : ∀ n : ℕ, n ≤ j → ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ B) (ξ : Space) :
    λ₀ ξ ^ j * ‖𝓕 f ξ‖ ≤ (2 ^ j * (2 ^ j * (j + 1))) * volume.real K * B := by
  have hcs : HasCompactSupport f := hK.of_isClosed_subset isClosed_closure hs
  have hint {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Space → E}
      (hg : Continuous g) (hgs : tsupport g ⊆ K) (hb : ∀ x, ‖g x‖ ≤ B) :
      (∫ x, ‖g x‖) ≤ volume.real K * B := by
    have hc : HasCompactSupport g := hK.of_isClosed_subset isClosed_closure hgs
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hgs h)), norm_zero])]
    simpa only [setIntegral_const, smul_eq_mul] using
      setIntegral_mono_on (hg.integrable_of_hasCompactSupport hc).norm.integrableOn
        (integrableOn_const (hK.measure_ne_top (μ := volume))) hK.measurableSet (fun x _ ↦ hb x)
  have hzero := (Real.norm_fourier_le_integral_norm f ξ).trans (hint (g := f) hf.continuous hs
    (fun x ↦ by simpa only [norm_iteratedFDeriv_zero] using hj 0 (Nat.zero_le _) x))
  have hweight (k n : ℕ) (hk : (k : ℕ∞) ≤ 0) (hn : (n : ℕ∞) ≤ j) :
      Integrable (fun x ↦ ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) := by
    have hk' : k = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hk)
    subst k
    simpa only [pow_zero, one_mul] using
      ((hf.continuous_iteratedFDeriv (by simp)).integrable_of_hasCompactSupport
        (hcs.iteratedFDeriv n)).norm
  have hdec := Real.pow_mul_norm_iteratedFDeriv_fourier_le
    (K := 0) (k := 0) (n := j) (hf.of_le (by simp)) hweight (by simp) (by simp) ξ
  simp only [pow_zero, one_mul, zero_add, Nat.cast_zero, Finset.range_one,
    Finset.singleton_product, Finset.sum_map, Function.Embedding.sectR_apply,
    norm_iteratedFDeriv_zero] at hdec
  norm_num only [mul_zero, zero_add, Function.Embedding.sectR_apply] at hdec
  have hhighest : ‖ξ‖ ^ j * ‖𝓕 f ξ‖ ≤ 2 ^ j * (j + 1) * (volume.real K * B) := by
    have hsum := Finset.sum_le_sum (s := Finset.range (j + 1)) (g := fun _ ↦ volume.real K * B)
      (fun n hn ↦ hint (g := iteratedFDeriv ℝ n f) (hf.continuous_iteratedFDeriv (by simp))
        ((tsupport_iteratedFDeriv_subset (𝕜 := ℝ) n).trans hs)
        (hj n (Nat.le_of_lt_succ (Finset.mem_range.mp hn))))
    have h := hdec.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      mul_assoc] using h
  have hC : 1 ≤ (2 : ℝ) ^ j * (j + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hbr : λ₀ ξ ≤ 2 * max 1 ‖ξ‖ := by
    rw [japaneseBracket, Real.sqrt_le_left (by positivity)]
    have h₁ : 0 ≤ max 1 ‖ξ‖ := zero_le_one.trans (le_max_left _ _)
    have h₂ := pow_le_pow_left₀ zero_le_one (le_max_left (1 : ℝ) ‖ξ‖) 2
    have h₃ := pow_le_pow_left₀ (norm_nonneg ξ) (le_max_right (1 : ℝ) ‖ξ‖) 2
    nlinarith only [h₂, h₃, sq_nonneg (max 1 ‖ξ‖)]
  calc
    _ ≤ (2 * max 1 ‖ξ‖) ^ j * ‖𝓕 f ξ‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (japaneseBracket_pos ξ).le hbr j) (norm_nonneg _)
    _ ≤ _ := by
      rw [mul_pow, mul_assoc]
      simp only [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rcases le_total (1 : ℝ) ‖ξ‖ with h | h
      · simpa only [max_eq_right h, mul_assoc] using hhighest
      · simpa only [max_eq_left h, one_pow, one_mul, mul_assoc] using
          hzero.trans (le_mul_of_one_le_left (by positivity) hC)

/-- Compact, smooth physical coefficient remainders with spatial jet bounds
give the exact Fourier envelope needed for the shifted join terms. The
complex coefficient can already include the fixed cycles derivative factor. -/
theorem exists_joinWaveDecay_coefficient_bound {K : Set Space} (hK : IsCompact K)
    {H : ℝ → ℝ} {b : ℝ} {f : ℝ → Space → ℂ}
    (hf : ∀ᵐ s ∂τ b, ContDiff ℝ ∞ (f s) ∧ tsupport (f s) ⊆ K)
    (hH : ∀ᵐ s ∂τ b, 0 < H s ∧ H s ≤ 1)
    (hjet : ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ s ∂τ b, ∀ x,
      ‖iteratedFDeriv ℝ j (f s) x‖ ≤ B * H s ^ (-((j : ℝ) / 2))) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ s ∂τ b, ∀ ξ,
      ‖𝓕 (f s) ξ‖ ≤ C * H s ^ (-((j : ℝ) / 2)) * (λ₀ ξ ^ j)⁻¹ := by
  choose B hB hbound using hjet
  let M := ∑ n ∈ Finset.range (j + 1), B n
  have hM : 0 ≤ M := Finset.sum_nonneg fun n _ ↦ hB n
  refine ⟨(2 ^ j * (2 ^ j * (j + 1))) * volume.real K * M, by positivity, ?_⟩
  filter_upwards [hf, hH, ae_all_iff.mpr hbound] with s hs hh hbs
  intro ξ
  have hder (n : ℕ) (hn : n ≤ j) (x : Space) :
      ‖iteratedFDeriv ℝ n (f s) x‖ ≤ M * H s ^ (-((j : ℝ) / 2)) := by
    have hnM : B n ≤ M := Finset.single_le_sum (fun n _ ↦ hB n)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
    have he : -((j : ℝ) / 2) ≤ -((n : ℝ) / 2) := by
      have hn' : (n : ℝ) ≤ j := by exact_mod_cast hn
      linarith
    exact (hbs n x).trans (mul_le_mul hnM
      (Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2 he)
      (Real.rpow_nonneg hh.1.le _) hM)
  have h := joinWaveDecay_coefficient_slice hK hs.1 hs.2 j
    (mul_nonneg hM (Real.rpow_nonneg hh.1.le _)) hder ξ
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (japaneseBracket_pos ξ) _)]
  simpa only [mul_comm ‖𝓕 (f s) ξ‖, mul_assoc] using h


/-- The Fourier commutator uses the input multiplier for the one-sided
transport term and the input minus output multiplier for a spatial bracket. -/
@[expose] def joinWaveCommutatorSymbol (oneSided : Bool) (r : Space → ℂ) (m : ST → ℂ)
    (s : ℝ) (ξ ζ : Space) : ℂ :=
  r ζ * if oneSided then m (s, ζ) else m (s, ζ) - m (s, ξ)

private theorem measurable_joinWaveCommutatorSymbol {r : Space → ℂ} (hr : Measurable r)
    {m : ST → ℂ} (hm : Measurable m) (oneSided : Bool) :
    Measurable (fun q : ST × Space ↦ joinWaveCommutatorSymbol oneSided r m q.1.1 q.1.2 q.2) := by
  cases oneSided
  · exact (hr.comp measurable_snd).mul
      ((hm.comp (measurable_fst.fst.prodMk measurable_snd)).sub (hm.comp measurable_fst))
  · exact (hr.comp measurable_snd).mul (hm.comp (measurable_fst.fst.prodMk measurable_snd))

/-- The terminal commutator input is obtained from the temporal estimates
for the underlying field and velocity, coefficient remainders with compact
spatial support, and the separate main and truncation multiplier estimates.
Here the finite shift list uses the first time derivative in its one-sided
members and the original symbol in its spatial-bracket members. The equality
describes the localized Fourier expansion in the cycles convention. -/
theorem joinWaveDecay_of_spectral_expansion
    {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    {h δ γ b : ℝ} {A t : ℕ → ℝ} (hh : 0 < h) (hδ : 0 < δ)
    (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (hb : 0 < Real.log (sourceScheduleScale h δ b)⁻¹)
    {W : ST → ℝ}
    (hweight : ∀ᵐ q ∂(τ b).prod (volume : Measure Space),
      (sourceScheduleScale h δ q.1 ^ 4)⁻¹ / 2 ≤ λ₀ q.2 →
        Real.exp (smoothLevelLimit γ (δ / 32) A t q.1) ≤ W q)
    (u : ι → ST → ℂ) (v : κ → ST → ℂ)
    (hu : ∀ i ∈ I, Measurable (u i)) (hv : ∀ k ∈ J, Measurable (v k))
    (hu₂ : ∀ i ∈ I, MemLp (fun q ↦ (λ₀ q.2)⁻¹ • u i q) 2 ((τ b).prod volume))
    (hv₂ : ∀ k ∈ J, MemLp (fun q ↦ (λ₀ q.2)⁻¹ • v k q) 2 ((τ b).prod volume))
    (huTemporal : ∀ i ∈ I, MemLp
      (fun q ↦ (W q * (λ₀ q.2 + (sourceScheduleScale h δ q.1)⁻¹)⁻¹) • u i q)
      2 ((τ b).prod volume))
    (hvTemporal : ∀ k ∈ J, MemLp
      (fun q ↦ (W q * (λ₀ q.2 + (sourceScheduleScale h δ q.1)⁻¹)⁻¹) • v k q)
      2 ((τ b).prod volume))
    {K : Set Space} (hK : IsCompact K) (f : ι → ℝ → Space → ℂ)
    (hf : ∀ i ∈ I, Measurable (Function.uncurry (f i)))
    (hfsp : ∀ i ∈ I, ∀ᵐ s ∂τ b, ContDiff ℝ ∞ (f i s) ∧ tsupport (f i s) ⊆ K)
    (hfjet : ∀ i ∈ I, ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ s ∂τ b, ∀ x,
      ‖iteratedFDeriv ℝ j (f i s) x‖ ≤ B * sourceScheduleScale h δ s ^ (-((j : ℝ) / 2)))
    (oneSided : ι → Bool) (r : ι → Space → ℂ) (d : ι → ℕ)
    (hr : ∀ i ∈ I, Measurable (r i))
    (hrorder : ∀ i ∈ I, ∀ ζ, ‖r i ζ‖ ≤ λ₀ ζ ^ d i)
    (p₀ p₁ e₀ e₁ : ST → ℂ) (p e : κ → ST → ℝ)
    (hp₀ : Measurable p₀) (hp₁ : Measurable p₁) (he₀ : Measurable e₀) (he₁ : Measurable e₁)
    (hp : ∀ k ∈ J, Measurable (p k)) (he : ∀ k ∈ J, Measurable (e k))
    {B₀ B₁ : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (hp₀B : ∀ q, ‖p₀ q‖ ≤ B₀) (hp₁B : ∀ q, ‖p₁ q‖ ≤ B₁)
    (hp₀lo : ∀ q, λ₀ q.2 < (sourceScheduleScale h δ q.1 ^ 4)⁻¹ → p₀ q = 1)
    (hp₀hi : ∀ q, (sourceScheduleScale h δ q.1 ^ 5)⁻¹ < λ₀ q.2 → p₀ q = 0)
    (hp₁supp : ∀ q, p₁ q ≠ 0 →
      (sourceScheduleScale h δ q.1 ^ 4)⁻¹ ≤ λ₀ q.2 ∧ λ₀ q.2 ≤ (sourceScheduleScale h δ q.1 ^ 5)⁻¹)
    (B : κ → ℝ)
    (hpB : ∀ k ∈ J, ∀ q, ‖p k q‖ ≤ B k)
    (hpsupp : ∀ k ∈ J, ∀ q, p k q ≠ 0 →
      (sourceScheduleScale h δ q.1 ^ 4)⁻¹ ≤ λ₀ q.2 ∧ λ₀ q.2 ≤ (sourceScheduleScale h δ q.1 ^ 5)⁻¹)
    (he₀B : ∀ N j : ℕ, ∃ E : ℝ, 0 ≤ E ∧ ∀ᵐ s ∂τ b, ∀ ξ,
      ‖e₀ (s, ξ)‖ ≤ E * sourceScheduleScale h δ s ^ (N : ℝ) * (λ₀ ξ ^ j)⁻¹)
    (he₁B : ∀ N j : ℕ, ∃ E : ℝ, 0 ≤ E ∧ ∀ᵐ s ∂τ b, ∀ ξ,
      ‖e₁ (s, ξ)‖ ≤ E * sourceScheduleScale h δ s ^ (N : ℝ) * (λ₀ ξ ^ j)⁻¹)
    (heB : ∀ k ∈ J, ∀ N j : ℕ, ∃ E : ℝ, 0 ≤ E ∧ ∀ᵐ q ∂(τ b).prod (volume : Measure Space),
      ‖e k q‖ ≤ E * sourceScheduleScale h δ q.1 ^ (N : ℝ) * (λ₀ q.2 ^ j)⁻¹)
    {χ : Space → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {comm : ST → ℂ} :
    let P := fun i ↦ joinWaveCommutatorSymbol (oneSided i) (r i) (if oneSided i then p₁ else p₀)
    let E := fun i ↦ joinWaveCommutatorSymbol (oneSided i) (r i) (if oneSided i then e₁ else e₀)
    (∀ᵐ q ∂(τ b).prod (volume : Measure Space),
      complexConvolution (𝓕 χ) (fun ξ ↦
        (∑ k ∈ J, (p k (q.1, ξ) • v k (q.1, ξ) + e k (q.1, ξ) • v k (q.1, ξ))) +
        ∑ i ∈ I, (backwardFourierShift volume (𝓕 (f i q.1)) (P i q.1)
          (fun η ↦ u i (q.1, η)) ξ +
          backwardFourierShift volume (𝓕 (f i q.1)) (E i q.1) (fun η ↦ u i (q.1, η)) ξ)) q.2 =
        comm q) →
    ∀ n : ℕ, scalarTailDecay (sourceScheduleScale h δ) λ₀ n b volume comm := by
  intro P E hrep n
  let H := sourceScheduleScale h δ
  have hH : Measurable H := by
    apply Continuous.measurable
    change Continuous (fun s : ℝ ↦ h * Real.exp (-δ * s))
    fun_prop
  have hpos (s : ℝ) : 0 < H s := mul_pos hh (Real.exp_pos _)
  have h₁ : ∀ᵐ s ∂τ b, H s ≤ 1 := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := b))]
      with s hs
    have hlog : 0 < Real.log (H s)⁻¹ := by
      rw [log_inv_sourceScheduleScale hh] at hb ⊢
      exact hb.trans_le (add_le_add_left (mul_le_mul_of_nonneg_left (mem_Ioi.mp hs).le hδ.le) _)
    rw [Real.log_inv, neg_pos] at hlog
    exact (Real.log_nonpos_iff (hpos s).le).mp hlog.le
  have h₁' : ∀ᵐ q ∂(τ b).prod (volume : Measure Space), H q.1 ≤ 1 :=
    Measure.quasiMeasurePreserving_fst.ae h₁
  have hhigh {w : ST → ℂ} (hw : Measurable w) (hwL : MemLp
      (fun q ↦ (W q * (λ₀ q.2 + (H q.1)⁻¹)⁻¹) • w q) 2 ((τ b).prod volume)) :=
    scalar_tail_decay_terminal_high_of_temporal hh hδ ht hA hb hw h₁' hweight hwL
  let c := fun (i : ι) (q : ST) ↦ 𝓕 (f i q.1) q.2
  let D := fun i ↦ if oneSided i then B₁ else B₀ + B₀
  have hrbound (i : ι) (hi : i ∈ I) (ξ ζ : Space) :
      ‖r i ζ‖ ≤ max (λ₀ ξ) (λ₀ ζ) ^ d i :=
    (hrorder i hi ζ).trans (pow_le_pow_left₀ (japaneseBracket_pos ζ).le (le_max_right _ _) _)
  apply scalar_tail_decay_terminal_commutator_of_fourier_expansion I J hH hpos h₁ u v c hu hv
    (fun i hi ↦ measurable_fourier_spatial_slices (hf i hi))
    (fun i hi j ↦ exists_joinWaveDecay_coefficient_bound hK (hfsp i hi)
      ((Filter.Eventually.of_forall hpos).and h₁) (hfjet i hi) j)
    hu₂ hv₂ (fun i hi ↦ hhigh (hu i hi) (huTemporal i hi))
    (fun k hk ↦ hhigh (hv k hk) (hvTemporal k hk)) P E p e
    (fun i hi ↦ measurable_joinWaveCommutatorSymbol (hr i hi) (by split <;> assumption) _)
    (fun i hi ↦ measurable_joinWaveCommutatorSymbol (hr i hi) (by split <;> assumption) _)
    hp he d D B (fun i _ ↦ by dsimp only [D]; split <;> positivity)
    ?_ ?_ ?_ hpB hpsupp heB hχ hχc hrep n
  · intro i hi s ξ ζ
    rcases hside : oneSided i with _ | _
    · simp only [P, D, joinWaveCommutatorSymbol, hside, Bool.false_eq_true, ite_false, norm_mul]
      exact (mul_le_mul (hrbound i hi ξ ζ)
        ((norm_sub_le _ _).trans (add_le_add (hp₀B _) (hp₀B _))) (norm_nonneg _) ((norm_nonneg _).trans (hrbound i hi ξ ζ))
        ).trans_eq (mul_comm _ _)
    · simp only [P, D, joinWaveCommutatorSymbol, hside, ite_true, norm_mul]
      exact (mul_le_mul (hrbound i hi ξ ζ) (hp₁B _) (norm_nonneg _) ((norm_nonneg _).trans (hrbound i hi ξ ζ))).trans_eq
        (mul_comm _ _)
  · intro i hi s ξ ζ hne
    rcases hside : oneSided i with _ | _
    · constructor
      · by_contra! hh
        apply hne
        simp only [P, joinWaveCommutatorSymbol, hside, Bool.false_eq_true, ite_false,
          hp₀lo (s, ξ) ((le_max_left _ _).trans_lt hh),
          hp₀lo (s, ζ) ((le_max_right _ _).trans_lt hh), sub_self, mul_zero]
      · by_contra! hh
        apply hne
        simp only [P, joinWaveCommutatorSymbol, hside, Bool.false_eq_true, ite_false,
          hp₀hi (s, ξ) (hh.trans_le (min_le_left _ _)),
          hp₀hi (s, ζ) (hh.trans_le (min_le_right _ _)), sub_self, mul_zero]
    · have hn : p₁ (s, ζ) ≠ 0 := by
        intro hz
        apply hne
        simp only [P, joinWaveCommutatorSymbol, hside, ite_true, hz, mul_zero]
      obtain ⟨hl, hh⟩ := hp₁supp (s, ζ) hn
      exact ⟨hl.trans (le_max_right _ _), (min_le_right _ _).trans hh⟩
  · intro i hi N j
    let e' := if oneSided i then e₁ else e₀
    have he' : ∀ N j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ s ∂τ b, ∀ ξ,
        ‖e' (s, ξ)‖ ≤ C * H s ^ (N : ℝ) * (λ₀ ξ ^ j)⁻¹ := by
      dsimp only [e']
      split <;> assumption
    obtain ⟨C, hC, hCbound⟩ := he' N j
    refine ⟨C + C, add_nonneg hC hC, ?_⟩
    filter_upwards [hCbound] with s hs
    intro ξ ζ
    have hmin := lt_min (japaneseBracket_pos ξ) (japaneseBracket_pos ζ)
    have hpow (x : Space) (hx : min (λ₀ ξ) (λ₀ ζ) ≤ λ₀ x) :
        ‖e' (s, x)‖ ≤ C * H s ^ (N : ℝ) * (min (λ₀ ξ) (λ₀ ζ) ^ j)⁻¹ :=
      (hs x).trans (mul_le_mul_of_nonneg_left
        (inv_anti₀ (pow_pos hmin _) (pow_le_pow_left₀ hmin.le hx _))
        (mul_nonneg hC (Real.rpow_nonneg (hpos s).le _)))
    have hprod : ‖if oneSided i then e' (s, ζ) else e' (s, ζ) - e' (s, ξ)‖ ≤
        (C + C) * H s ^ (N : ℝ) * (min (λ₀ ξ) (λ₀ ζ) ^ j)⁻¹ := by
      split
      · exact (hpow ζ (min_le_right _ _)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC)
            (Real.rpow_nonneg (hpos s).le _)) (inv_nonneg.mpr (pow_nonneg hmin.le _)))
      · exact ((norm_sub_le _ _).trans
          (add_le_add (hpow ζ (min_le_right _ _)) (hpow ξ (min_le_left _ _)))).trans_eq
          (by rw [add_mul, add_mul])
    change ‖r i ζ * (if oneSided i then e' (s, ζ) else e' (s, ζ) - e' (s, ξ))‖ ≤ _
    rw [norm_mul]
    exact (mul_le_mul (hrbound i hi ξ ζ) hprod (norm_nonneg _)
      ((norm_nonneg _).trans (hrbound i hi ξ ζ))).trans_eq (by ring)


local notation "L[" h "," δ "]" => fun a : ℝ ↦ Real.log (sourceScheduleScale h δ a)⁻¹

/-- A jointly measurable representative of the logarithmic join multiplier
and its time jets. On the late tail it equals the actual time jet. -/
@[expose] def joinWaveDecay_mainJet (h δ : ℝ) (i : ℕ) (q : ST) : ℝ :=
  if (if i = 0 then (0 : ℝ) else 1) < L[h, δ] q.1 then
    (δ / L[h, δ] q.1) ^ i * joinTimeProfile i (Real.log (λ₀ q.2) / L[h, δ] q.1 - 4)
  else 0

theorem measurable_joinWaveDecay_mainJet (h δ : ℝ) (i : ℕ) :
    Measurable (joinWaveDecay_mainJet h δ i) := by
  have hH : Measurable (sourceScheduleScale h δ) := by
    apply Continuous.measurable
    change Continuous (fun s : ℝ ↦ h * Real.exp (-δ * s))
    fun_prop
  have hL : Measurable (fun q : ST ↦ L[h, δ] q.1) :=
    Real.measurable_log.comp (hH.comp measurable_fst).inv
  have hF := Real.measurable_log.comp (lipschitzWith_japaneseBracket.continuous.measurable.comp
    (measurable_snd : Measurable (Prod.snd : ST → Space)))
  exact (((measurable_const.div hL).pow_const i).mul
    ((contDiff_joinTimeProfile i).continuous.measurable.comp ((hF.div hL).sub_const 4))).piecewise
    (measurableSet_lt measurable_const hL) measurable_const

theorem joinWaveDecay_mainJet_eq_iteratedDeriv {h δ : ℝ} {q : ST} (i : ℕ)
    (hq : (if i = 0 then (0 : ℝ) else 1) < L[h, δ] q.1) :
    joinWaveDecay_mainJet h δ i q = iteratedDeriv i (fun s ↦ joinSymbol h δ (s, q.2)) q.1 := by
  have hpos : 0 < L[h, δ] q.1 := (show 0 ≤ (if i = 0 then (0 : ℝ) else 1) by split <;> norm_num).trans_lt hq
  rw [joinWaveDecay_mainJet, ite_eq_left hq, iteratedDeriv_joinSymbol_eq i q.2 hpos.ne']

/-- The order-zero logarithmic multiplier has the two constant regions used
in the spatial commutator. -/
theorem joinWaveDecay_mainJet_zero_bounds {h δ : ℝ} (hh : 0 < h) :
    (∀ q, ‖joinWaveDecay_mainJet h δ 0 q‖ ≤ 1) ∧
    (∀ q, λ₀ q.2 < (sourceScheduleScale h δ q.1 ^ 4)⁻¹ → joinWaveDecay_mainJet h δ 0 q = 1) ∧
    ∀ q, (sourceScheduleScale h δ q.1 ^ 5)⁻¹ < λ₀ q.2 → joinWaveDecay_mainJet h δ 0 q = 0 := by
  have he (q : ST) (hq : 0 < L[h, δ] q.1) : joinWaveDecay_mainJet h δ 0 q = joinSymbol h δ q := by
    simpa only [iteratedDeriv_zero, ite_true] using
      (joinWaveDecay_mainJet_eq_iteratedDeriv (q := q) 0 (by simpa only [ite_true] using hq))
  refine ⟨?_, ?_, ?_⟩
  · intro q
    by_cases hq : 0 < L[h, δ] q.1
    · rw [he q hq, Real.norm_of_nonneg (joinSymbol_mem_Icc q).1]
      exact (joinSymbol_mem_Icc q).2
    · simp only [joinWaveDecay_mainJet, ite_true, hq, ite_false, norm_zero, zero_le_one]
  · intro q hq
    have hH : 0 < sourceScheduleScale h δ q.1 := mul_pos hh (Real.exp_pos _)
    have hscale : sourceScheduleScale h δ q.1 < 1 := by
      by_contra! hc
      have hinv := (inv_le_one₀ (pow_pos hH 4)).2 (one_le_pow₀ hc)
      exact (not_lt_of_ge (one_le_japaneseBracket q.2)) (hq.trans_le hinv)
    have hL : 0 < L[h, δ] q.1 := by
      change 0 < Real.log (sourceScheduleScale h δ q.1)⁻¹
      rw [Real.log_inv, neg_pos]
      exact Real.log_neg hH hscale
    rw [he q hL, joinSymbol_eq_one hh hL hq.le]
  · intro q hq
    by_cases hz : 0 < L[h, δ] q.1
    · rw [he q hz, joinSymbol_eq_zero hh hz hq.le]
    · simp only [joinWaveDecay_mainJet, ite_true, hz, ite_false]

/-- Both time multipliers are uniformly bounded and supported in the actual
joining transition band. -/
theorem exists_joinWaveDecay_mainJet_time_bounds {h δ : ℝ} (hh : 0 < h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i ∈ ({1, 2} : Finset ℕ),
      (∀ q, ‖joinWaveDecay_mainJet h δ i q‖ ≤ C) ∧
      ∀ q, joinWaveDecay_mainJet h δ i q ≠ 0 →
        (sourceScheduleScale h δ q.1 ^ 4)⁻¹ ≤ λ₀ q.2 ∧
        λ₀ q.2 ≤ (sourceScheduleScale h δ q.1 ^ 5)⁻¹ := by
  obtain ⟨C, hC, hbound⟩ := exists_joinSymbol_time_derivative_bounds δ
  refine ⟨C, hC, ?_⟩
  intro i hi
  have hi' : i = 1 ∨ i = 2 := by simpa using hi
  have hi₀ : 0 < i := by rcases hi' with rfl | rfl <;> decide
  have he (q : ST) (hq : 1 < L[h, δ] q.1) :
      joinWaveDecay_mainJet h δ i q = iteratedDeriv i (fun s ↦ joinSymbol h δ (s, q.2)) q.1 :=
    joinWaveDecay_mainJet_eq_iteratedDeriv i (by simpa only [hi₀.ne', ite_false] using hq)
  constructor
  · intro q
    by_cases hq : 1 < L[h, δ] q.1
    · rw [he q hq]
      have hhq := hbound h hh q hq.le
      have hle : C / L[h, δ] q.1 ≤ C := div_le_self hC hq.le
      rcases hi' with rfl | rfl
      · simpa only [joinSymbolDt, iteratedDeriv_one] using hhq.1.trans hle
      · simpa only [joinSymbolDtt, joinSymbolDt, iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using hhq.2.trans hle
    · simpa only [joinWaveDecay_mainJet, hi₀.ne', ite_false, hq, norm_zero] using hC
  · intro q hq
    have hL : 1 < L[h, δ] q.1 := by
      by_contra! hhq
      apply hq
      simp only [joinWaveDecay_mainJet, hi₀.ne', ite_false, not_lt.mpr hhq]
    have hband (hf : λ₀ q.2 ≤ (sourceScheduleScale h δ q.1 ^ 4)⁻¹ ∨
        (sourceScheduleScale h δ q.1 ^ 5)⁻¹ ≤ λ₀ q.2) : False := by
      apply hq
      rw [he q hL]
      exact iteratedDeriv_joinSymbol_eq_zero_of_outside i hi₀ q.2 hh (zero_lt_one.trans hL) hf
    exact ⟨le_of_not_gt (fun h ↦ hband (.inl h.le)),
      le_of_not_gt (fun h ↦ hband (.inr h.le))⟩

/-- A measurable representative of the real cutoff error and its time jets. -/
@[expose] def joinWaveDecay_errorJet (ρ : 𝓢(Space, ℂ)) (h δ : ℝ) (i : ℕ) (q : ST) : ℝ :=
  (complexConvolution (𝓕 ρ : 𝓢(Space, ℂ))
    (fun ξ ↦ (joinWaveDecay_mainJet h δ i (q.1, ξ) : ℂ)) q.2 -
    (joinWaveDecay_mainJet h δ i q : ℂ)).re

theorem measurable_joinWaveDecay_errorJet (ρ : 𝓢(Space, ℂ)) (h δ : ℝ) (i : ℕ) :
    Measurable (joinWaveDecay_errorJet ρ h δ i) := by
  have hm := Complex.continuous_ofReal.measurable.comp (measurable_joinWaveDecay_mainJet h δ i)
  exact Complex.continuous_re.measurable.comp
    ((measurable_complexConvolution (f := fun (_ : ℝ) ξ ↦ (𝓕 ρ : 𝓢(Space, ℂ)) ξ)
      (g := fun s ξ ↦ (joinWaveDecay_mainJet h δ i (s, ξ) : ℂ))
      ((𝓕 ρ : 𝓢(Space, ℂ)).continuous.measurable.comp measurable_snd) hm).sub hm)

theorem joinWaveDecay_errorJet_eq_iteratedDeriv {h δ : ℝ} (hh : 0 < h)
    (ρ : 𝓢(Space, ℂ)) (i : ℕ) {q : ST} (hq : 1 < L[h, δ] q.1) :
    joinWaveDecay_errorJet ρ h δ i q =
      (iteratedDeriv i (fun s ↦ joinError ρ h δ s q.2) q.1).re := by
  have hi : (if i = 0 then (0 : ℝ) else 1) ≤ 1 := by split <;> norm_num
  rw [joinWaveDecay_errorJet, iteratedDeriv_joinError_eq ρ hh i hq q.2]
  have he (ξ : Space) := joinWaveDecay_mainJet_eq_iteratedDeriv (q := (q.1, ξ)) i (hi.trans_lt hq)
  simp_rw [he]

/-- The measurable cutoff-error jets have arbitrary powers of scale and
frequency decay on the logarithmic tail. -/
theorem exists_joinWaveDecay_errorJet_bounds {h δ b : ℝ} (hh : 0 < h)
    (ρ : 𝓢(Space, ℂ)) (hρ : (ρ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1)
    (hb : ∀ᵐ s ∂τ b, 1 < L[h, δ] s) (i N j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ s ∂τ b, ∀ ξ,
      ‖joinWaveDecay_errorJet ρ h δ i (s, ξ)‖ ≤
        C * sourceScheduleScale h δ s ^ (N : ℝ) * (λ₀ ξ ^ j)⁻¹ := by
  obtain ⟨C, hC, hbound⟩ := exists_iteratedDeriv_joinError_le ρ hρ δ i j N
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb] with s hs
  intro ξ
  rw [joinWaveDecay_errorJet_eq_iteratedDeriv hh ρ i hs, Real.norm_eq_abs, Real.rpow_natCast]
  exact (Complex.abs_re_le_norm _).trans (hbound h s hh hs ξ)


/-- The decay proved on a late tail extends across an earlier bounded time
slab once the commutator is square integrable there at the same spatial order. -/
theorem scalarTailDecay_joinWave_of_bounded_slab {h δ b b' : ℝ}
    (hh : 0 < h) (hδ : 0 ≤ δ) (hb : b ≤ b') {comm : ST → ℂ} {n : ℕ}
    (hslab : MemLp (fun q ↦ λ₀ q.2 ^ n • comm q) 2
      ((volume.restrict (Ioc b b')).prod (volume : Measure Space)))
    (htail : scalarTailDecay (sourceScheduleScale h δ) λ₀ n b' volume comm) :
    scalarTailDecay (sourceScheduleScale h δ) λ₀ n b volume comm := by
  let H := sourceScheduleScale h δ
  have hH : Measurable H := by
    apply Continuous.measurable
    change Continuous (fun s : ℝ ↦ h * Real.exp (-δ * s))
    fun_prop
  have hpos (s : ℝ) : 0 < H s := mul_pos hh (Real.exp_pos _)
  have hsplit : τ b = volume.restrict (Ioc b b') + τ b' := by
    have he : Ioc b b' ∪ Ioi b' = Ioi b := by
      ext s
      simp only [mem_union, mem_Ioc, mem_Ioi]
      exact ⟨fun he ↦ he.elim And.left (hb.trans_lt), fun he ↦
        (le_or_gt s b').elim (fun h ↦ Or.inl ⟨he, h⟩) Or.inr⟩
    change volume.restrict (Ioi b) = _
    rw [← he, Measure.restrict_union (disjoint_left.mpr fun s (hs : s ∈ Ioc b b') (hs' : s ∈ Ioi b') ↦ hs.2.not_gt hs')
      measurableSet_Ioi]
  intro m hm
  rw [hsplit, Measure.add_prod, memLp_add_measure]
  refine ⟨?_, htail m hm⟩
  let ν := (volume.restrict (Ioc b b')).prod (volume : Measure Space)
  have hs : ∀ᵐ q ∂ν, q.1 ∈ Ioc b b' :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hM : AEStronglyMeasurable (fun q : ST ↦ H q.1 ^ (-m) • (λ₀ q.2 ^ n • comm q)) ν :=
    (((hH.comp measurable_fst).pow_const (-m)).aestronglyMeasurable.smul hslab.aestronglyMeasurable)
  have hweighted := hslab.of_le_mul (c := H b' ^ (-m)) hM (by
    filter_upwards [hs] with q hq
    have hscale : H b' ≤ H q.1 :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left hq.2 (neg_nonpos.mpr hδ))) hh.le
    simp only [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (hpos q.1).le _)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (hpos b') hscale
      (neg_nonpos.mpr hm.le)) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  simpa only [smul_smul] using hweighted

/-- A bounded time coefficient times a spatial symbol of order one preserves
terminal decay with one additional spatial order on the input. -/
theorem scalarTailDecay_joinWave_order_one_mul {H : ℝ → ℝ} {b : ℝ} {n : ℕ}
    (hH : Measurable H) (hpos : ∀ a, 0 < H a)
    {u r : ST → ℂ} (hu : Measurable u) (hr : Measurable r) {B : ℝ}
    (hrB : ∀ᵐ q ∂(τ b).prod (volume : Measure Space), ‖r q‖ ≤ B * λ₀ q.2)
    (hdec : scalarTailDecay H λ₀ (n + 1) b volume u) :
    scalarTailDecay H λ₀ n b volume (fun q ↦ r q * u q) := by
  intro m hm
  have hbr := lipschitzWith_japaneseBracket.continuous.measurable.comp
    (measurable_snd : Measurable (Prod.snd : ST → Space))
  refine (hdec m hm).of_le_mul (c := B) ((((hH.comp measurable_fst).pow_const (-m)).mul
    (hbr.pow_const n)).smul (hr.mul hu)).aestronglyMeasurable ?_
  filter_upwards [hrB] with q hq
  rw [norm_smul, norm_smul, norm_mul (r q), Real.norm_of_nonneg (mul_nonneg
    (Real.rpow_nonneg (hpos q.1).le _) (pow_nonneg (japaneseBracket_pos q.2).le _)),
    Real.norm_of_nonneg (mul_nonneg
    (Real.rpow_nonneg (hpos q.1).le _) (pow_nonneg (japaneseBracket_pos q.2).le _))]
  calc
    _ ≤ (H q.1 ^ (-m) * λ₀ q.2 ^ n) * ((B * λ₀ q.2) * ‖u q‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq (norm_nonneg _))
        (mul_nonneg (Real.rpow_nonneg (hpos q.1).le _) (pow_nonneg (japaneseBracket_pos q.2).le _))
    _ = _ := by rw [pow_succ]; ring

/-- The constant-in-space first-order transport in the one-sided time term
can be added to the finite varying-coefficient expansion. A bounded
order-one symbol costs one spatial order after applying the time multiplier. -/
theorem joinWaveDecay_constant_transport {h δ γ b : ℝ} {A t : ℕ → ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (hb : 1 ≤ Real.log (sourceScheduleScale h δ b)⁻¹)
    (ρ : 𝓢(Space, ℂ)) (hρ : (ρ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1)
    {χ : Space → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {u r : ST → ℂ} (hu : Measurable u) (hr : Measurable r) {B : ℝ}
    (hrB : ∀ᵐ q ∂(τ b).prod (volume : Measure Space), ‖r q‖ ≤ B * λ₀ q.2)
    (hu₂ : MemLp (fun q ↦ (λ₀ q.2)⁻¹ • u q) 2 ((τ b).prod volume))
    {W : ST → ℝ}
    (hweight : ∀ᵐ q ∂(τ b).prod (volume : Measure Space),
      (sourceScheduleScale h δ q.1 ^ 4)⁻¹ / 2 ≤ λ₀ q.2 →
        Real.exp (smoothLevelLimit γ (δ / 32) A t q.1) ≤ W q)
    (huTemporal : MemLp
      (fun q ↦ (W q * (λ₀ q.2 + (sourceScheduleScale h δ q.1)⁻¹)⁻¹) • u q)
      2 ((τ b).prod volume)) (n : ℕ) :
    scalarTailDecay (sourceScheduleScale h δ) λ₀ n b volume
      (fun q ↦ complexConvolution (𝓕 χ)
        (fun ξ ↦ r (q.1, ξ) *
          ((joinWaveDecay_mainJet h δ 1 (q.1, ξ) + joinWaveDecay_errorJet ρ h δ 1 (q.1, ξ)) •
            u (q.1, ξ))) q.2) := by
  let H := sourceScheduleScale h δ
  have hH : Measurable H := by
    apply Continuous.measurable
    change Continuous (fun s : ℝ ↦ h * Real.exp (-δ * s))
    fun_prop
  have hpos (s : ℝ) : 0 < H s := mul_pos hh (Real.exp_pos _)
  have hlog : ∀ᵐ s ∂τ b, 1 < L[h, δ] s := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := b))]
      with s hs
    rw [log_inv_sourceScheduleScale hh] at hb ⊢
    exact hb.trans_lt (add_lt_add_left (mul_lt_mul_of_pos_left (mem_Ioi.mp hs) hδ) _)
  have hlog' : ∀ᵐ q ∂(τ b).prod (volume : Measure Space), 1 < L[h, δ] q.1 :=
    Measure.quasiMeasurePreserving_fst.ae hlog
  have h₁ : ∀ᵐ q ∂(τ b).prod (volume : Measure Space), H q.1 ≤ 1 := by
    filter_upwards [hlog'] with q hq
    change 1 < Real.log (H q.1)⁻¹ at hq
    rw [Real.log_inv] at hq
    exact (Real.log_nonpos_iff (hpos q.1).le).mp
      (neg_nonneg.mp (zero_le_one.trans hq.le))
  obtain ⟨C, _, hmain⟩ := exists_joinWaveDecay_mainJet_time_bounds (δ := δ) hh
  have hmain₁ := hmain 1 (by simp)
  have hhigh := scalar_tail_decay_terminal_high_of_temporal hh hδ ht hA
    (zero_lt_one.trans_le hb) hu h₁ hweight huTemporal
  have hd₀ := scalar_tail_decay_terminal_transition_multiplier hH hpos
    (measurable_joinWaveDecay_mainJet h δ 1) hmain₁.1 hmain₁.2 hhigh (n + 1)
  have hd₁ := scalar_tail_decay_smoothing_error hH hpos h₁ hu₂
    (measurable_joinWaveDecay_errorJet ρ h δ 1) (fun N j ↦ by
      obtain ⟨D, hD, hloc⟩ := exists_joinWaveDecay_errorJet_bounds hh ρ hρ hlog 1 N j
      exact ⟨D, hD, (Measure.quasiMeasurePreserving_fst.ae hloc).mono fun q hq ↦ hq q.2⟩)
    (n := n + 1)
  have hd : scalarTailDecay H λ₀ (n + 1) b volume
      (fun q ↦ (joinWaveDecay_mainJet h δ 1 q + joinWaveDecay_errorJet ρ h δ 1 q) • u q) :=
    (hd₀.add hd₁).congr (.of_forall fun q ↦ (add_smul _ _ (u q)).symm)
  have hu' := ((measurable_joinWaveDecay_mainJet h δ 1).add
    (measurable_joinWaveDecay_errorJet ρ h δ 1)).smul hu
  exact (scalarTailDecay_joinWave_order_one_mul hH hpos hu' hr hrB hd).smooth_cutoff_fourier
    hH hpos (hr.mul hu') hχ hχc

/-- The localized spectral expansion with the actual logarithmic and cutoff
multipliers supplies every terminal Sobolev order. The two diagonal inputs are
the velocity with its factor of two and the field. The constant part of the
one-sided transport is an order-one symbol acting on the second input. -/
theorem joinWaveDecay_of_logarithmic_expansion
    {ι : Type*} (I : Finset ι)
    {h δ γ b : ℝ} {A t : ℕ → ℝ} (hh : 0 < h) (hδ : 0 < δ)
    (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (hb : 1 ≤ Real.log (sourceScheduleScale h δ b)⁻¹)
    {W : ST → ℝ}
    (hweight : ∀ᵐ q ∂(τ b).prod (volume : Measure Space),
      (sourceScheduleScale h δ q.1 ^ 4)⁻¹ / 2 ≤ λ₀ q.2 →
        Real.exp (smoothLevelLimit γ (δ / 32) A t q.1) ≤ W q)
    (u : ι → ST → ℂ) (v : Fin 2 → ST → ℂ)
    (hu : ∀ i ∈ I, Measurable (u i)) (hv : ∀ k, Measurable (v k))
    (hu₂ : ∀ i ∈ I, MemLp (fun q ↦ (λ₀ q.2)⁻¹ • u i q) 2 ((τ b).prod volume))
    (hv₂ : ∀ k, MemLp (fun q ↦ (λ₀ q.2)⁻¹ • v k q) 2 ((τ b).prod volume))
    (huTemporal : ∀ i ∈ I, MemLp
      (fun q ↦ (W q * (λ₀ q.2 + (sourceScheduleScale h δ q.1)⁻¹)⁻¹) • u i q)
      2 ((τ b).prod volume))
    (hvTemporal : ∀ k, MemLp
      (fun q ↦ (W q * (λ₀ q.2 + (sourceScheduleScale h δ q.1)⁻¹)⁻¹) • v k q)
      2 ((τ b).prod volume))
    {K : Set Space} (hK : IsCompact K) (f : ι → ℝ → Space → ℂ)
    (hf : ∀ i ∈ I, Measurable (Function.uncurry (f i)))
    (hfsp : ∀ i ∈ I, ∀ᵐ s ∂τ b, ContDiff ℝ ∞ (f i s) ∧ tsupport (f i s) ⊆ K)
    (hfjet : ∀ i ∈ I, ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ s ∂τ b, ∀ x,
      ‖iteratedFDeriv ℝ j (f i s) x‖ ≤ B * sourceScheduleScale h δ s ^ (-((j : ℝ) / 2)))
    (oneSided : ι → Bool) (r : ι → Space → ℂ) (d : ι → ℕ)
    (hr : ∀ i ∈ I, Measurable (r i))
    (hrorder : ∀ i ∈ I, ∀ ζ, ‖r i ζ‖ ≤ λ₀ ζ ^ d i)
    (rConst : ST → ℂ) (hrConst : Measurable rConst) {BConst : ℝ}
    (hrConstB : ∀ᵐ q ∂(τ b).prod (volume : Measure Space), ‖rConst q‖ ≤ BConst * λ₀ q.2)
    (ρ : 𝓢(Space, ℂ)) (hρ : (ρ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1)
    {χ : Space → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {comm : ST → ℂ} :
    let jMain := joinWaveDecay_mainJet h δ
    let jError := joinWaveDecay_errorJet ρ h δ
    let P := fun i ↦ joinWaveCommutatorSymbol (oneSided i) (r i)
      (fun q ↦ (jMain (if oneSided i then 1 else 0) q : ℂ))
    let E := fun i ↦ joinWaveCommutatorSymbol (oneSided i) (r i)
      (fun q ↦ (jError (if oneSided i then 1 else 0) q : ℂ))
    let varying := fun q : ST ↦ complexConvolution (𝓕 χ) (fun ξ ↦
        (∑ k : Fin 2, (jMain (k.val + 1) (q.1, ξ) • v k (q.1, ξ) +
          jError (k.val + 1) (q.1, ξ) • v k (q.1, ξ))) +
        ∑ i ∈ I, (backwardFourierShift volume (𝓕 (f i q.1)) (P i q.1)
          (fun η ↦ u i (q.1, η)) ξ +
          backwardFourierShift volume (𝓕 (f i q.1)) (E i q.1) (fun η ↦ u i (q.1, η)) ξ)) q.2
    let constant := fun q : ST ↦ complexConvolution (𝓕 χ) (fun ξ ↦
      rConst (q.1, ξ) * ((jMain 1 (q.1, ξ) + jError 1 (q.1, ξ)) • v 1 (q.1, ξ))) q.2
    (∀ᵐ q ∂(τ b).prod (volume : Measure Space), varying q + constant q = comm q) →
    ∀ n : ℕ, scalarTailDecay (sourceScheduleScale h δ) λ₀ n b volume comm := by
  intro jMain jError P E varying constant hrep n
  obtain ⟨h₀B, h₀lo, h₀hi⟩ := joinWaveDecay_mainJet_zero_bounds (δ := δ) hh
  obtain ⟨C, hC, hCbound⟩ := exists_joinWaveDecay_mainJet_time_bounds (δ := δ) hh
  have hidx (k : Fin 2) : k.val + 1 ∈ ({1, 2} : Finset ℕ) := by
    fin_cases k <;> decide
  have hlog : ∀ᵐ s ∂τ b, 1 < L[h, δ] s := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := b))]
      with s hs
    rw [log_inv_sourceScheduleScale hh] at hb ⊢
    exact hb.trans_lt (add_lt_add_left (mul_lt_mul_of_pos_left (mem_Ioi.mp hs) hδ) _)
  have hm (i : ℕ) :
      Measurable (fun q ↦ (jMain i q : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (measurable_joinWaveDecay_mainJet h δ i)
  have he (i : ℕ) :
      Measurable (fun q ↦ (jError i q : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (measurable_joinWaveDecay_errorJet ρ h δ i)
  have heB (i N j : ℕ) := exists_joinWaveDecay_errorJet_bounds hh ρ hρ hlog i N j
  have heBC (i N j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ s ∂τ b, ∀ ξ,
      ‖(jError i (s, ξ) : ℂ)‖ ≤ C * sourceScheduleScale h δ s ^ (N : ℝ) * (λ₀ ξ ^ j)⁻¹ := by
    simpa only [Complex.norm_real] using heB i N j
  have hPsel : P = fun i ↦ joinWaveCommutatorSymbol (oneSided i) (r i)
      (if oneSided i then (fun q ↦ (jMain 1 q : ℂ)) else fun q ↦ (jMain 0 q : ℂ)) := by
    funext i
    unfold P
    split <;> rfl
  have hEsel : E = fun i ↦ joinWaveCommutatorSymbol (oneSided i) (r i)
      (if oneSided i then (fun q ↦ (jError 1 q : ℂ)) else fun q ↦ (jError 0 q : ℂ)) := by
    funext i
    unfold E
    split <;> rfl
  have hvary := joinWaveDecay_of_spectral_expansion I Finset.univ hh hδ ht hA (zero_lt_one.trans_le hb) hweight
    u v hu (fun k _ ↦ hv k) hu₂ (fun k _ ↦ hv₂ k) huTemporal (fun k _ ↦ hvTemporal k)
    hK f hf hfsp hfjet oneSided r d hr hrorder
    (fun q ↦ (jMain 0 q : ℂ)) (fun q ↦ (jMain 1 q : ℂ))
    (fun q ↦ (jError 0 q : ℂ)) (fun q ↦ (jError 1 q : ℂ))
    (fun k ↦ jMain (k.val + 1)) (fun k ↦ jError (k.val + 1))
    (hm 0) (hm 1) (he 0) (he 1)
    (fun k _ ↦ measurable_joinWaveDecay_mainJet h δ (k.val + 1))
    (fun k _ ↦ measurable_joinWaveDecay_errorJet ρ h δ (k.val + 1))
    zero_le_one hC (fun q ↦ by simpa only [Complex.norm_real] using h₀B q)
    (fun q ↦ by simpa only [Complex.norm_real] using (hCbound 1 (by simp)).1 q)
    (fun q hq ↦ by rw [show jMain 0 q = 1 from h₀lo q hq, Complex.ofReal_one])
    (fun q hq ↦ by rw [show jMain 0 q = 0 from h₀hi q hq, Complex.ofReal_zero])
    (fun q hq ↦ (hCbound 1 (by simp)).2 q (fun hz ↦ hq (by rw [show jMain 1 q = 0 from hz,
      Complex.ofReal_zero])))
    (fun _ ↦ C) (fun k _ ↦ (hCbound (k.val + 1) (hidx k)).1)
    (fun k _ ↦ (hCbound (k.val + 1) (hidx k)).2)
    (heBC 0) (heBC 1) (fun k _ N j ↦ by
      obtain ⟨D, hD, hloc⟩ := heB (k.val + 1) N j
      exact ⟨D, hD, (Measure.quasiMeasurePreserving_fst.ae hloc).mono fun q hq ↦ hq q.2⟩)
    hχ hχc (comm := varying) (by
      apply Filter.Eventually.of_forall
      intro q
      dsimp only [varying]
      rw [hPsel, hEsel])
  have hconst : scalarTailDecay (sourceScheduleScale h δ) λ₀ n b volume constant :=
    joinWaveDecay_constant_transport hh hδ ht hA hb ρ hρ hχ hχc
      (hv 1) hrConst hrConstB (hv₂ 1) hweight (hvTemporal 1) n
  exact ((hvary n).add hconst).congr hrep

/-- The existing first- and second-order cycles symbols satisfy the order
bounds for the shifted commutator expansion. -/
theorem joinWaveDecay_differential_symbol_bounds :
    (∀ i : Option (Fin 3), Measurable (joinT1Symbol i) ∧
      ∀ ξ, ‖joinT1Symbol i ξ‖ ≤ λ₀ ξ ^ (1 : ℕ)) ∧
    (∀ i : Option (Fin 3 ⊕ (Fin 3 × Fin 3)), Measurable (joinT2Symbol i) ∧
      ∀ ξ, ‖joinT2Symbol i ξ‖ ≤ λ₀ ξ ^ (2 : ℕ)) :=
  ⟨measurable_norm_joinT1Symbol, measurable_norm_joinT2Symbol⟩


/-- The actual delayed plus weight saturates on the high-frequency inputs
used in the terminal commutator estimates. -/
theorem joinWaveDecay_plusWeight_on_high {h δ γ b C : ℝ} {A t K : ℕ → ℝ}
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (hb : 0 ≤ b)
    (hlog : 1 ≤ L[h, δ] b)
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i)
    (hstart : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (hC : 1 ≤ C)
    (hdelay : ∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ A i - Real.sqrt (A i)) :
    let H := sourceScheduleScale h δ
    let W := sourcePlusWeight (sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hstart) K
      (smoothStageIncrement A t δ) (fun s ↦ γ * s) H C
    ∀ᵐ q ∂(τ b).prod (volume : Measure Space),
      (H q.1 ^ 4)⁻¹ / 2 ≤ λ₀ q.2 →
      Real.exp (smoothLevelLimit γ (δ / 32) A t q.1) ≤ W q := by
  intro H W
  have htail : ∀ᵐ q ∂(τ b).prod (volume : Measure Space), q.1 ∈ Ioi b :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [htail] with q hq
  intro hfreq
  have hL : 1 ≤ L[h, δ] q.1 := by
    change 1 ≤ Real.log (sourceScheduleScale h δ b)⁻¹ at hlog
    change 1 ≤ Real.log (sourceScheduleScale h δ q.1)⁻¹
    rw [log_inv_sourceScheduleScale hh] at hlog ⊢
    exact hlog.trans (add_le_add_left (mul_le_mul_of_nonneg_left (mem_Ioi.mp hq).le hδ.le) _)
  have hpos : 0 < H q.1 := mul_pos hh (Real.exp_pos _)
  have hInv : 2 ≤ (H q.1)⁻¹ := by
    rw [← Real.exp_log (inv_pos.mpr hpos)]
    linarith only [Real.add_one_le_exp (L[h, δ] q.1), hL]
  have hH : H q.1 ≤ 1 := (one_le_inv₀ hpos).mp (one_le_two.trans hInv)
  have hhigh : q ∈ sourceHighSet H := by
    change (H q.1 ^ 2)⁻¹ ≤ λ₀ q.2
    apply le_trans _ hfreq
    rw [← inv_pow, ← inv_pow, le_div_iff₀ zero_lt_two]
    have hi : 2 ≤ (H q.1)⁻¹ ^ 2 :=
      (by norm_num : (2 : ℝ) ≤ (2 : ℝ) ^ 2).trans
        (pow_le_pow_left₀ zero_le_two hInv 2)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (sq_nonneg (H q.1)⁻¹)]
  exact (sourcePlusWeight_smooth_eq_exp_on_highSet ht hA hstart hh hh₁ hδ hC hdelay
    (hb.trans (mem_Ioi.mp hq).le) hH hhigh).ge

end NLW
