module

public import NLW.Scalar.WeylTail
public import NLW.Scalar.WeylBound
public import NLW.Scalar.WindowFourierDecay

import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Off-annulus bounds for Fourier kernels

Radial separation in the Japanese bracket forces a large Fourier shift. For a compact
annulus at either endpoint or at the Weyl midpoint, the shift also controls both endpoint
weights. The resulting integrable shift majorant gives the weighted operator estimate.
-/

public section

namespace NLW

open MeasureTheory Set
open scoped ContDiff

/-- The frequency annulus for the projection (G_i). -/
@[expose] def annularBand (H K C : ℝ) : Set Space :=
  {ξ | K / C ≤ H * japaneseBracket ξ ∧ H * japaneseBracket ξ ≤ C * K}

/-- The enlarged annulus with the lower edge halved and the upper edge doubled. -/
@[expose] def enlargedAnnularBand (H K C : ℝ) : Set Space :=
  {ξ | K / (2 * C) ≤ H * japaneseBracket ξ ∧ H * japaneseBracket ξ ≤ 2 * C * K}

/-- The sharp annular Fourier projection uses a measurable set. -/
theorem measurableSet_annularBand (H K C : ℝ) : MeasurableSet (annularBand H K C) := by
  have hb : Measurable (fun ξ : Space ↦ H * japaneseBracket ξ) :=
    measurable_const.mul (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable
  exact (measurableSet_le measurable_const hb).inter (measurableSet_le hb measurable_const)

/-- The enlarged Fourier projection also uses a measurable set. -/
theorem measurableSet_enlargedAnnularBand (H K C : ℝ) :
    MeasurableSet (enlargedAnnularBand H K C) := by
  have hb : Measurable (fun ξ : Space ↦ H * japaneseBracket ξ) :=
    measurable_const.mul (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable
  exact (measurableSet_le measurable_const hb).inter (measurableSet_le hb measurable_const)

/-- A frequency in the annulus and one outside its enlargement are separated by
at least the difference of the lower edges. -/
theorem annular_gap_le_norm_sub {H K C : ℝ} (hH : 0 < H) (hK : 0 < K)
    (hC : 1 ≤ C) {ξ η : Space} (hξ : ξ ∈ annularBand H K C)
    (hη : η ∉ enlargedAnnularBand H K C) :
    K / (2 * C) ≤ H * ‖ξ - η‖ := by
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have hc : 0 < K / (2 * C) := by positivity
  have hlow : K / C = 2 * (K / (2 * C)) := by ring
  have hhigh : K / (2 * C) ≤ C * K := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * C)).2
    have h₁ : 1 ≤ C * (2 * C) := one_le_mul_of_one_le_of_one_le hC (by linarith)
    calc
      K ≤ K * (C * (2 * C)) := le_mul_of_one_le_right hK.le h₁
      _ = C * K * (2 * C) := by ring
  have hLip := (lipschitzWith_japaneseBracket (E := Space)).dist_le_mul ξ η
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm] at hLip
  have hl := mul_le_mul_of_nonneg_left (abs_le.mp hLip).1 hH.le
  have hu := mul_le_mul_of_nonneg_left (abs_le.mp hLip).2 hH.le
  change K / C ≤ H * japaneseBracket ξ ∧ H * japaneseBracket ξ ≤ C * K at hξ
  change ¬ (K / (2 * C) ≤ H * japaneseBracket η ∧
    H * japaneseBracket η ≤ 2 * C * K) at hη
  rcases not_and_or.mp hη with hη | hη
  · linarith only [hξ.1, not_le.mp hη, hlow, hu]
  · linarith only [hξ.2, not_le.mp hη, hhigh, hl]

/-- The separated support configurations for a kernel: one endpoint is in the annulus
and the other lies beyond the enlargement, or the midpoint is in the annulus and
at least one endpoint lies beyond the enlargement. -/
@[expose] def AnnularlySeparated (H K C : ℝ) (ξ η : Space) : Prop :=
  (ξ ∈ annularBand H K C ∧ η ∉ enlargedAnnularBand H K C) ∨
  (η ∈ annularBand H K C ∧ ξ ∉ enlargedAnnularBand H K C) ∨
  ((1 / 2 : ℝ) • (ξ + η) ∈ annularBand H K C ∧
    (ξ ∉ enlargedAnnularBand H K C ∨ η ∉ enlargedAnnularBand H K C))

/-- The separated pairs form a measurable set, so their indicator can serve as
a two-frequency cutoff. -/
theorem measurableSet_annularlySeparated (H K C : ℝ) :
    MeasurableSet {p : Space × Space | AnnularlySeparated H K C p.1 p.2} := by
  have hg := measurableSet_annularBand H K C
  have ht := (measurableSet_enlargedAnnularBand H K C).compl
  have hmid : Continuous (fun p : Space × Space ↦ (1 / 2 : ℝ) • (p.1 + p.2)) :=
    (continuous_fst.add continuous_snd).const_smul (1 / 2 : ℝ)
  exact ((hg.preimage measurable_fst).inter (ht.preimage measurable_snd)).union
    (((hg.preimage measurable_snd).inter (ht.preimage measurable_fst)).union
      ((hg.preimage hmid.measurable).inter
        ((ht.preimage measurable_fst).union (ht.preimage measurable_snd))))

/-- On separated pairs the shift is large, and both endpoint brackets are controlled
by a multiple of the shift bracket depending only on the annular ratio. -/
theorem AnnularlySeparated.shift_bounds {H K C : ℝ} (hH : 0 < H) (hK : 0 < K)
    (hC : 1 ≤ C) {ξ η : Space} (h : AnnularlySeparated H K C ξ η) :
    K / (2 * C) ≤ H * japaneseBracket (ξ - η) ∧
      japaneseBracket ξ ≤ (1 + 2 * C ^ 2) * japaneseBracket (ξ - η) ∧
      japaneseBracket η ≤ (1 + 2 * C ^ 2) * japaneseBracket (ξ - η) := by
  let w := (1 / 2 : ℝ) • (ξ + η)
  have h₁ : w - ξ = (1 / 2 : ℝ) • (η - ξ) := by
    dsimp [w]
    module
  have h₂ : w - η = (1 / 2 : ℝ) • (ξ - η) := by
    dsimp [w]
    module
  have hnorm₁ : ‖w - ξ‖ ≤ ‖ξ - η‖ := by
    rw [h₁, norm_smul, norm_sub_rev η ξ, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    linarith only [norm_nonneg (ξ - η)]
  have hnorm₂ : ‖w - η‖ ≤ ‖ξ - η‖ := by
    rw [h₂, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    linarith only [norm_nonneg (ξ - η)]
  have hanchor : ∃ z ∈ annularBand H K C, ‖ξ - z‖ ≤ ‖ξ - η‖ ∧
      ‖η - z‖ ≤ ‖ξ - η‖ ∧ K / (2 * C) ≤ H * ‖ξ - η‖ := by
    rcases h with h | h | h
    · refine ⟨ξ, h.1, ?_, (norm_sub_rev η ξ).le, annular_gap_le_norm_sub hH hK hC h.1 h.2⟩
      rw [sub_self, norm_zero]
      exact norm_nonneg _
    · refine ⟨η, h.1, le_rfl, ?_, ?_⟩
      · rw [sub_self, norm_zero]
        exact norm_nonneg _
      · simpa only [norm_sub_rev η ξ] using annular_gap_le_norm_sub hH hK hC h.1 h.2
    · refine ⟨w, h.1, ?_, ?_, ?_⟩
      · simpa only [norm_sub_rev ξ w] using hnorm₁
      · simpa only [norm_sub_rev η w] using hnorm₂
      · rcases h.2 with hξ | hη
        · exact (annular_gap_le_norm_sub hH hK hC h.1 hξ).trans
            (mul_le_mul_of_nonneg_left hnorm₁ hH.le)
        · exact (annular_gap_le_norm_sub hH hK hC h.1 hη).trans
            (mul_le_mul_of_nonneg_left hnorm₂ hH.le)
  obtain ⟨z, hz, hξ, hη, hgap⟩ := hanchor
  have hshift := hgap.trans (mul_le_mul_of_nonneg_left (norm_le_japaneseBracket (ξ - η)) hH.le)
  have hz' : japaneseBracket z ≤ (2 * C ^ 2) * japaneseBracket (ξ - η) := by
    refine le_of_mul_le_mul_left ?_ hH
    calc
      H * japaneseBracket z ≤ C * K := hz.2
      _ = (2 * C ^ 2) * (K / (2 * C)) := by
        have hc : C ≠ 0 := (zero_lt_one.trans_le hC).ne'
        field_simp
      _ ≤ H * ((2 * C ^ 2) * japaneseBracket (ξ - η)) := by
        calc
          _ ≤ (2 * C ^ 2) * (H * japaneseBracket (ξ - η)) :=
            mul_le_mul_of_nonneg_left hshift (by positivity)
          _ = _ := by ring
  have hweight (x : Space) (hx : ‖x - z‖ ≤ ‖ξ - η‖) :
      japaneseBracket x ≤ (1 + 2 * C ^ 2) * japaneseBracket (ξ - η) := by
    calc
      japaneseBracket x ≤ japaneseBracket z + ‖x - z‖ := by
        simpa only [add_sub_cancel] using japaneseBracket_add_le z (x - z)
      _ ≤ (2 * C ^ 2) * japaneseBracket (ξ - η) + japaneseBracket (ξ - η) :=
        add_le_add hz' (hx.trans (norm_le_japaneseBracket _))
      _ = _ := by ring
  exact ⟨hshift, hweight ξ hξ, hweight η hη⟩

/-- A separated Fourier kernel transfers any specified input loss and output gain to
powers of the shift. With decay order at least (s+t+m+5), the weighted kernel is
dominated by a fixed integrable shift profile times the gain ((2CH/K)^m). -/
theorem norm_annular_kernel_weighted_le {H K C A₀ : ℝ} (hH : 0 < H) (hK : 0 < K)
    (hC : 1 ≤ C) (hA₀ : 0 ≤ A₀) {s t m N : ℕ} (hN : s + t + m + 5 ≤ N)
    {ξ η : Space} {a : ℂ}
    (hsep : a ≠ 0 → AnnularlySeparated H K C ξ η)
    (hdec : ‖a‖ ≤ A₀ * japaneseBracket (ξ - η) ^ (-(N : ℤ))) :
    japaneseBracket ξ ^ t * japaneseBracket η ^ s * ‖a‖ ≤
      (A₀ * (1 + 2 * C ^ 2) ^ (s + t) * (H / (K / (2 * C))) ^ m) *
        japaneseBracket (ξ - η) ^ (-5 : ℤ) := by
  let b := japaneseBracket (ξ - η)
  let D := 1 + 2 * C ^ 2
  let R := H / (K / (2 * C))
  have hb := japaneseBracket_pos (ξ - η)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hc : 0 < K / (2 * C) := div_pos hK (mul_pos (by norm_num) (zero_lt_one.trans_le hC))
  have hR : 0 ≤ R := div_nonneg hH.le hc.le
  by_cases ha : a = 0
  · rw [ha, norm_zero, mul_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hA₀ (pow_nonneg hD _)) (pow_nonneg hR _))
      (zpow_nonneg hb.le _)
  obtain ⟨hgap, hξ, hη⟩ := (hsep ha).shift_bounds hH hK hC
  have hRb : 1 ≤ R * b := by
    simpa only [R, b, div_mul_eq_mul_div] using (le_div_iff₀ hc).2 (by simpa using hgap)
  have hweights : japaneseBracket ξ ^ t * japaneseBracket η ^ s ≤ D ^ (s + t) * b ^ (s + t) := by
    calc
      _ ≤ (D * b) ^ t * (D * b) ^ s :=
        mul_le_mul (pow_le_pow_left₀ (japaneseBracket_pos ξ).le hξ _)
          (pow_le_pow_left₀ (japaneseBracket_pos η).le hη _)
          (pow_nonneg (japaneseBracket_pos η).le _) (pow_nonneg (mul_nonneg hD hb.le) _)
      _ = _ := by rw [mul_comm, ← pow_add, mul_pow]
  have hexp : ((s + t + m : ℕ) : ℤ) + -(N : ℤ) ≤ -5 := by omega
  calc
    _ ≤ (D ^ (s + t) * b ^ (s + t)) * (A₀ * b ^ (-(N : ℤ))) :=
      mul_le_mul hweights hdec (norm_nonneg _) (mul_nonneg (pow_nonneg hD _) (pow_nonneg hb.le _))
    _ ≤ ((D ^ (s + t) * b ^ (s + t)) * (A₀ * b ^ (-(N : ℤ)))) * (R * b) ^ m :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hRb)
    _ = (A₀ * D ^ (s + t) * R ^ m) * b ^ (((s + t + m : ℕ) : ℤ) + -(N : ℤ)) := by
      rw [zpow_add₀ hb.ne', zpow_natCast, pow_add, mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (zpow_le_zpow_right₀ (one_le_japaneseBracket (ξ - η)) hexp) (by positivity)

/-- Quantitative (H^{-s}) to (H^t) bound in Fourier coordinates for a separated
measurable kernel. The integral in the input frequency is absolutely convergent almost
everywhere, and the output gains any power paid for by the pointwise decay order. -/
theorem memLp_annular_kernel {H K C A₀ : ℝ} (hH : 0 < H) (hK : 0 < K)
    (hC : 1 ≤ C) (hA₀ : 0 ≤ A₀) {s t m N : ℕ} (hN : s + t + m + 5 ≤ N)
    {A : Space → Space → ℂ} (hA : Measurable (Function.uncurry A))
    (hsep : ∀ ξ η, A ξ η ≠ 0 → AnnularlySeparated H K C ξ η)
    (hdec : ∀ ξ η, ‖A ξ η‖ ≤ A₀ * japaneseBracket (ξ - η) ^ (-(N : ℤ)))
    {u : Space → ℂ} (hu : Measurable u)
    (hu₂ : MemLp (fun η ↦ japaneseBracket η ^ (-(s : ℤ)) • u η) 2 volume) :
    (∀ᵐ ξ ∂(volume : Measure Space), Integrable (fun η ↦ A ξ η * u η)) ∧
    MemLp (fun ξ ↦ japaneseBracket ξ ^ t • ∫ η, A ξ η * u η) 2 volume ∧
    lpNorm (fun ξ ↦ japaneseBracket ξ ^ t • ∫ η, A ξ η * u η) 2 volume ≤
      (A₀ * (1 + 2 * C ^ 2) ^ (s + t) * (H / (K / (2 * C))) ^ m * weylMomentConstant) *
        lpNorm (fun η ↦ japaneseBracket η ^ (-(s : ℤ)) • u η) 2 volume := by
  let M := A₀ * (1 + 2 * C ^ 2) ^ (s + t) * (H / (K / (2 * C))) ^ m
  let g := fun η ↦ japaneseBracket η ^ (-(s : ℤ)) • u η
  let L := fun ξ q ↦ japaneseBracket ξ ^ t • (A ξ (ξ - q) * u (ξ - q))
  have hc : 0 < C := zero_lt_one.trans_le hC
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hbr := (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable
  have hshift : Measurable (fun p : Space × Space ↦ p.1 - p.2) :=
    measurable_fst.sub measurable_snd
  have hL : Measurable (Function.uncurry L) :=
    ((hbr.comp measurable_fst).pow_const t).smul
      ((hA.comp (measurable_fst.prodMk hshift)).mul (hu.comp hshift))
  have hdom (ξ q : Space) : ‖L ξ q‖ ≤ (M * japaneseBracket q ^ (-5 : ℤ)) * ‖g (ξ - q)‖ := by
    have h := norm_annular_kernel_weighted_le hH hK hC hA₀ hN
      (hsep ξ (ξ - q)) (hdec ξ (ξ - q))
    have hp := japaneseBracket_pos (ξ - q)
    rw [sub_sub_cancel] at h
    have h' := mul_le_mul_of_nonneg_right h (norm_nonneg (g (ξ - q)))
    have hcancel : japaneseBracket (ξ - q) ^ s * japaneseBracket (ξ - q) ^ (-(s : ℤ)) = 1 := by
      rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hp.ne')]
    simp only [g, L, norm_smul, norm_mul, Real.norm_of_nonneg (pow_nonneg
      (japaneseBracket_pos ξ).le _), Real.norm_of_nonneg (zpow_nonneg hp.le _)] at h' ⊢
    refine le_trans (le_of_eq ?_) h'
    calc
      _ = (japaneseBracket ξ ^ t * ‖A ξ (ξ - q)‖ * ‖u (ξ - q)‖) *
          (japaneseBracket (ξ - q) ^ s * japaneseBracket (ξ - q) ^ (-(s : ℤ))) := by
        rw [hcancel, mul_one, mul_assoc]
      _ = _ := by ring
  obtain ⟨hi, hmem, hbound⟩ := memLp_integral_of_norm_le_shift (μ := (volume : Measure Space))
    hL.aestronglyMeasurable (integrable_weyl_moment_majorant.const_mul M)
    (.of_forall fun q ↦ mul_nonneg hM (zpow_nonneg (japaneseBracket_pos q).le _))
    hu₂ (.of_forall fun ξ ↦ .of_forall (hdom ξ))
  have heq (ξ : Space) : (∫ q, L ξ q) = japaneseBracket ξ ^ t • ∫ η, A ξ η * u η := by
    simp only [L, integral_smul]
    rw [integral_sub_left_eq_self (fun η ↦ A ξ η * u η) volume ξ]
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hi] with ξ hξ
    have ht := hξ.fun_smul (japaneseBracket ξ ^ t)⁻¹
    have ht' : Integrable (fun q ↦ A ξ (ξ - q) * u (ξ - q)) := by
      simpa only [L, inv_smul_smul₀ (pow_ne_zero _ (japaneseBracket_pos ξ).ne')] using ht
    exact ((volume : Measure Space).measurePreserving_sub_left ξ).integrable_comp_emb
      (MeasurableEquiv.subLeft ξ).measurableEmbedding |>.1 ht'
  · simpa only [heq] using hmem
  · simpa only [heq, integral_const_mul, weylMomentConstant, M, g] using hbound


open FourierTransform

/-- A uniform constant for order (2n) spatial Fourier decay on a common support. -/
@[expose] noncomputable def compactFourierDecayConstant (n : ℕ) (S : Set Space) : ℝ :=
  2 ^ n * (1 + 2 ^ (2 * n)) * (2 * n + 1) * volume.real S

/-- Compact spatial support and bounds on derivatives through order (2n) imply
pointwise order-(2n) decay of the actual Fourier transform. -/
theorem norm_fourier_le_compact_derivative_bound {n : ℕ} {S : Set Space} (hS : IsCompact S)
    {f : Space → ℂ} (hf : ContDiff ℝ (2 * n : ℕ) f) (hs : tsupport f ⊆ S)
    {L : ℝ}
    (hd : ∀ j ≤ 2 * n, ∀ y, ‖iteratedFDeriv ℝ j f y‖ ≤ L) (q : Space) :
    ‖𝓕 f q‖ ≤ compactFourierDecayConstant n S * L * japaneseBracket q ^ (-(↑(2 * n) : ℤ)) := by
  have hcs : HasCompactSupport f := hS.of_isClosed_subset isClosed_closure hs
  have hi (j : ℕ) (hj : j ≤ 2 * n) : Integrable (iteratedFDeriv ℝ j f) :=
    (hf.continuous_iteratedFDeriv (by exact_mod_cast hj)).integrable_of_hasCompactSupport
      (hcs.iteratedFDeriv j)
  let D := ∑ j ∈ Finset.range (2 * n + 1), ∫ y, ‖iteratedFDeriv ℝ j f y‖
  have hDle : D ≤ (2 * (n : ℝ) + 1) * (volume.real S * L) := by
    have hb (j : ℕ) (hj : j ∈ Finset.range (2 * n + 1)) :
        (∫ y, ‖iteratedFDeriv ℝ j f y‖) ≤ volume.real S * L := by
      have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hz (y : Space) (hy : y ∉ S) : ‖iteratedFDeriv ℝ j f y‖ = 0 := by
        by_contra h
        exact hy (hs (support_iteratedFDeriv_subset (𝕜 := ℝ) j
          (show y ∈ Function.support (iteratedFDeriv ℝ j f) from
            fun he ↦ h (by rw [he, norm_zero]))))
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
      have hb' := setIntegral_mono_on (hi j hj').norm.integrableOn
        (integrableOn_const (hS.measure_ne_top (μ := volume))) hS.measurableSet
        (fun y _ ↦ hd j hj' y)
      simpa only [setIntegral_const, smul_eq_mul] using hb'
    calc
      _ ≤ ∑ _j ∈ Finset.range (2 * n + 1), volume.real S * L := Finset.sum_le_sum hb
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
          Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have h₀ : ‖𝓕 f q‖ ≤ D :=
    (Real.norm_fourier_le_integral_norm f q).trans <| calc
      (∫ y, ‖f y‖) = ∫ y, ‖iteratedFDeriv ℝ 0 f y‖ := by
        simp only [norm_iteratedFDeriv_zero]
      _ ≤ D := Finset.single_le_sum (f := fun j ↦ ∫ y, ‖iteratedFDeriv ℝ j f y‖)
        (fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (Finset.mem_range.mpr (Nat.zero_lt_succ _))
  have hN : ‖q‖ ^ (2 * n) * ‖𝓕 f q‖ ≤ 2 ^ (2 * n) * D := by
    have hw (k j : ℕ) (hk : (k : ℕ∞) ≤ 0) (hj : (j : ℕ∞) ≤ (2 * n : ℕ)) :
        Integrable (fun y ↦ ‖y‖ ^ k * ‖iteratedFDeriv ℝ j f y‖) := by
      have hk' : k = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hk)
      subst k
      simpa only [pow_zero, one_mul] using (hi j (by exact_mod_cast hj)).norm
    have h := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K := 0) (k := 0)
      (n := 2 * n) hf hw (by simp) (by exact_mod_cast (le_refl (2 * n))) q
    simp only [pow_zero, one_mul, zero_add, Nat.cast_zero, Finset.range_one,
      Finset.singleton_product, Finset.sum_map, Function.Embedding.sectR_apply,
      norm_iteratedFDeriv_zero, mul_zero] at h
    change ‖q‖ ^ (2 * n) * ‖𝓕 f q‖ ≤ 2 ^ (2 * n) * D at h
    exact h
  have hbr : japaneseBracket q ^ (2 * n) ≤ 2 ^ n * (1 + ‖q‖ ^ (2 * n)) := by
    have hsq : japaneseBracket q ^ 2 = 1 + ‖q‖ ^ 2 := by
      rw [japaneseBracket, Real.sq_sqrt (by positivity)]
    rw [pow_mul, hsq]
    by_cases h : ‖q‖ ^ 2 ≤ 1
    · calc
        _ ≤ (2 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
    · calc
        _ ≤ (2 * ‖q‖ ^ 2) ^ n := pow_le_pow_left₀ (by positivity) (by linarith [le_of_not_ge h]) _
        _ ≤ _ := by
          rw [mul_pow, ← pow_mul]
          exact mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_left zero_le_one) (by positivity)
  have hm : japaneseBracket q ^ (2 * n) * ‖𝓕 f q‖ ≤ compactFourierDecayConstant n S * L := by
    calc
      _ ≤ (2 ^ n * (1 + ‖q‖ ^ (2 * n))) * ‖𝓕 f q‖ :=
        mul_le_mul_of_nonneg_right hbr (norm_nonneg _)
      _ = 2 ^ n * (‖𝓕 f q‖ + ‖q‖ ^ (2 * n) * ‖𝓕 f q‖) := by ring
      _ ≤ 2 ^ n * (D + 2 ^ (2 * n) * D) :=
        mul_le_mul_of_nonneg_left (add_le_add h₀ hN) (by positivity)
      _ = (2 ^ n * (1 + 2 ^ (2 * n))) * D := by ring
      _ ≤ _ := by
        unfold compactFourierDecayConstant
        calc
          _ ≤ (2 ^ n * (1 + 2 ^ (2 * n))) * ((2 * (n : ℝ) + 1) * (volume.real S * L)) :=
            mul_le_mul_of_nonneg_left hDle (by positivity)
          _ = _ := by ring
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos (japaneseBracket_pos q) _)).2 (by simpa only [mul_comm] using hm)

/-- The actual Fourier-side Weyl kernel of a symbol multiplied by a two-frequency cutoff. -/
@[expose] noncomputable def localizedWeylFourierKernel (χ q : Space → Space → ℂ)
    (ξ η : Space) : ℂ :=
  χ ξ η * windowSpatialFourier q (ξ - η) ((1 / 2 : ℝ) • (ξ + η))

/-- A jointly measurable cutoff and symbol give a jointly measurable localized kernel. -/
theorem measurable_localizedWeylFourierKernel {χ q : Space → Space → ℂ}
    (hχ : Measurable (Function.uncurry χ)) (hq : Measurable (Function.uncurry q)) :
    Measurable (Function.uncurry (localizedWeylFourierKernel χ q)) := by
  have hs : Measurable (fun p : Space × Space ↦ p.1 - p.2) :=
    measurable_fst.sub measurable_snd
  have ha : Measurable (fun p : Space × Space ↦ p.1 + p.2) :=
    measurable_fst.add measurable_snd
  have hm : Measurable (fun p : Space × Space ↦ (1 / 2 : ℝ) • (p.1 + p.2)) := by
    have hh : Continuous (fun x : Space ↦ (1 / 2 : ℝ) • x) := continuous_const_smul _
    exact hh.measurable.comp ha
  let coords : Space × Space → Space × Space :=
    fun p ↦ (p.1 - p.2, (1 / 2 : ℝ) • (p.1 + p.2))
  have hp : Measurable (Function.uncurry (windowSpatialFourier q) ∘ coords) :=
    (measurable_window_spatial_fourier (q := q) hq).comp (hs.prodMk hm)
  have heq : Function.uncurry (localizedWeylFourierKernel χ q) =
      Function.uncurry χ * (Function.uncurry (windowSpatialFourier q) ∘ coords) := rfl
  rw [heq]
  exact hχ.mul hp

/-- Compact spatial derivatives at cost (H^{-n}) through order (2n) give a gain
(H^m) after annular separation, even with input loss (s) and output order (t).
A measurable cutoff of modulus at most one can select either endpoint or midpoint
separation. The constant depends on the fixed support, annulus, and orders. -/
theorem memLp_localizedWeylFourierKernel {S : Set Space} (hS : IsCompact S)
    {K C : ℝ} (hK : 0 < K) (hC : 1 ≤ C) {s t m n : ℕ} (hn : s + t + m + 5 ≤ n) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ {H L : ℝ}, 0 < H → 0 ≤ L →
      ∀ {χ q : Space → Space → ℂ}, Measurable (Function.uncurry χ) →
      (∀ ξ η, ‖χ ξ η‖ ≤ 1) →
      (∀ ξ η, χ ξ η ≠ 0 → AnnularlySeparated H K C ξ η) →
      Measurable (Function.uncurry q) →
      (∀ z, ContDiff ℝ (2 * n : ℕ) (fun y ↦ q y z)) →
      (∀ z, tsupport (fun y ↦ q y z) ⊆ S) →
      (∀ j ≤ 2 * n, ∀ y z, ‖iteratedFDeriv ℝ j (fun x ↦ q x z) y‖ ≤ L * H ^ (-(n : ℤ))) →
      ∀ {u : Space → ℂ}, Measurable u →
      MemLp (fun η ↦ japaneseBracket η ^ (-(s : ℤ)) • u η) 2 volume →
      let A := localizedWeylFourierKernel χ q
      (∀ᵐ ξ ∂(volume : Measure Space), Integrable (fun η ↦ A ξ η * u η)) ∧
      MemLp (fun ξ ↦ japaneseBracket ξ ^ t • ∫ η, A ξ η * u η) 2 volume ∧
      lpNorm (fun ξ ↦ japaneseBracket ξ ^ t • ∫ η, A ξ η * u η) 2 volume ≤
        D * L * H ^ m * lpNorm (fun η ↦ japaneseBracket η ^ (-(s : ℤ)) • u η) 2 volume := by
  let c := K / (2 * C)
  let F := compactFourierDecayConstant n S
  let D := F * (1 + 2 * C ^ 2) ^ (s + t) / c ^ (n + m) * weylMomentConstant
  have hc : 0 < c := div_pos hK (mul_pos (by norm_num) (zero_lt_one.trans_le hC))
  have hF : 0 ≤ F := by unfold F compactFourierDecayConstant; positivity
  refine ⟨D, ?_, ?_⟩
  · dsimp only [D]
    exact mul_nonneg (div_nonneg (mul_nonneg hF (by positivity)) (pow_nonneg hc.le _))
      weylMomentConstant_nonneg
  intro H L hH hL χ q hχ hχ₁ hsep hq hqd hqs hb u hu hu₂ A
  have hA : Measurable (Function.uncurry A) := measurable_localizedWeylFourierKernel hχ hq
  have hAsep (ξ η : Space) (h : A ξ η ≠ 0) : AnnularlySeparated H K C ξ η := by
    apply hsep ξ η
    intro hz
    exact h (show χ ξ η * _ = 0 by rw [hz, zero_mul])
  have hscale : 0 ≤ L * H ^ (-(n : ℤ)) := by positivity
  have hdec (ξ η : Space) :
      ‖A ξ η‖ ≤ (F * (L * H ^ (-(n : ℤ)))) * japaneseBracket (ξ - η) ^ (-(↑(2 * n) : ℤ)) := by
    unfold A localizedWeylFourierKernel
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hχ₁ ξ η)).trans ?_
    let z := (1 / 2 : ℝ) • (ξ + η)
    exact norm_fourier_le_compact_derivative_bound hS (hqd z) (hqs z)
      (fun j hj y ↦ hb j hj y z) (ξ - η)
  obtain ⟨hi, hm, hbound⟩ := memLp_annular_kernel hH hK hC (mul_nonneg hF hscale)
    (s := s) (t := t) (m := n + m) (N := 2 * n) (by omega) hA hAsep hdec hu hu₂
  refine ⟨hi, hm, hbound.trans_eq ?_⟩
  change (F * (L * H ^ (-(n : ℤ))) * (1 + 2 * C ^ 2) ^ (s + t) *
      (H / c) ^ (n + m) * weylMomentConstant) * _ = D * L * H ^ m * _
  have hcancel : H ^ (-(n : ℤ)) * H ^ n = 1 := by
    rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hH.ne')]
  have heq : H ^ (-(n : ℤ)) * (H / c) ^ (n + m) = H ^ m / c ^ (n + m) := by
    rw [div_pow, pow_add H, mul_div_assoc, ← mul_assoc, hcancel, one_mul]
  rw [show F * (L * H ^ (-(n : ℤ))) * (1 + 2 * C ^ 2) ^ (s + t) * (H / c) ^ (n + m) =
    F * L * (1 + 2 * C ^ 2) ^ (s + t) * (H ^ (-(n : ℤ)) * (H / c) ^ (n + m)) by ring, heq]
  dsimp only [D]
  ring

end NLW
