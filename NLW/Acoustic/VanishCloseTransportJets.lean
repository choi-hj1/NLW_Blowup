module

public import NLW.Acoustic.GraphJoinActualProbes
public import NLW.Acoustic.GraphJoinSignedExtraction

import all NLW.Acoustic.GraphJoinSignedExtraction
import all NLW.Scalar.NarrowGapSymbolJets
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Dilated jets of the logarithmic band symbols

Section 8.9, the test functions (8.33): at scale `H` the jets of the band symbol in the rescaled
covector lose the factor `H ^ (-1/100)`, because of the narrow windows. On the support of the symbol
the band frequency lies between one and a multiple of `log (1 / H)`, so the radian covector is at
least a multiple of `1 / H`. Hence the symbol is of order `1 / 50` in the radian covector, uniformly
in the scale.

* `exists_logBand_dilated_jet_le`: the uniform bound of order `1 / 50`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "J" => japaneseBracket

/-- A power of a logarithm is bounded by a small power. -/
private theorem exists_log_pow_le {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R) :
    ∃ C ≥ (1 : ℝ), ∀ H : ℝ, 0 < H → H < 1 → ∀ r : ℕ, r ≤ 14 →
      (1 + R * (2 * narrowWindowB * (Real.log (1 / H) / a) + 1)) ^ r ≤
        C * (1 / H) ^ (1 / 100 : ℝ) := by
  have hB : 0 ≤ narrowWindowB := by norm_num [narrowWindowB]
  let e : ℝ := 1 / 1400
  let D := 1 + R * (2 * narrowWindowB * (1400 / a) + 1)
  have hD : 1 ≤ D := le_add_of_nonneg_right (by positivity)
  refine ⟨D ^ 14, one_le_pow₀ hD, fun H hH hH₁ r hr ↦ ?_⟩
  have hx : 1 ≤ 1 / H := (one_le_div hH).2 hH₁.le
  have hx₀ : 0 ≤ 1 / H := zero_le_one.trans hx
  have hlog : Real.log (1 / H) ≤ 1400 * (1 / H) ^ e := by
    have h := Real.log_le_rpow_div hx₀ (show 0 < e by norm_num [e])
    exact h.trans_eq (by simp only [e]; ring)
  have hlog₀ : 0 ≤ Real.log (1 / H) := Real.log_nonneg hx
  have hp : 1 ≤ (1 / H) ^ e := Real.one_le_rpow hx (by norm_num [e])
  have hdiv : Real.log (1 / H) / a ≤ (1400 / a) * (1 / H) ^ e :=
    (div_le_div_of_nonneg_right hlog ha.le).trans_eq (by ring)
  have hle : 1 + R * (2 * narrowWindowB * (Real.log (1 / H) / a) + 1) ≤ D * (1 / H) ^ e := by
    have h₁ : 2 * narrowWindowB * (Real.log (1 / H) / a) + 1 ≤
        (2 * narrowWindowB * (1400 / a) + 1) * (1 / H) ^ e := by
      have h := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 2 * narrowWindowB)
      nlinarith only [h, hp]
    have h₂ := mul_le_mul_of_nonneg_left h₁ hR
    dsimp only [D]
    nlinarith only [h₂, hp]
  have hbase : 1 ≤ 1 + R * (2 * narrowWindowB * (Real.log (1 / H) / a) + 1) :=
    le_add_of_nonneg_right (by positivity)
  refine (pow_le_pow_right₀ hbase hr).trans ((pow_le_pow_left₀ (zero_le_one.trans hbase) hle 14).trans
    (le_of_eq ?_))
  rw [mul_pow, ← Real.rpow_natCast ((1 / H) ^ e) 14, ← Real.rpow_mul hx₀]
  norm_num [e]

/-- Section 8.9: the band symbols are uniformly of order `1 / 50` in the radian covector. The
hypotheses are those of `exists_logBand_physical_test_jet_le`. -/
theorem exists_logBand_dilated_jet_le
    {ι : Type*} {b : ι → Space → Matrix (Fin 3) (Fin 3) ℝ}
    {B κ : ℝ} (hB : 0 < B) (hκ : 0 < κ)
    (hb : ∀ τ i j, ContDiff ℝ ∞ (fun y ↦ b τ y i j))
    (hbB : ∀ τ i j r, r ≤ 30 → ∀ y, ‖iteratedFDeriv ℝ r (fun z ↦ b τ z i j) y‖ ≤ B)
    (hell : ∀ τ y (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, b τ y i j * (ξ i * ξ j))
    {n w : ℕ → ℝ} (hn : Tendsto n atTop atTop) {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (j₀ : ℕ) (hw : ∀ j, c * Real.exp (-(2 * a * n j)) ≤ w j)
    (hw₁ : ∀ j ≥ j₀, w j ≤ 1) (hhigh : ∀ j ≥ j₀, 1 ≤ n j - 3 * w j)
    (hgap : ∀ j ≥ j₀, n (j + 1) ≤ 2 * n j)
    {F φ : ℝ → ℝ} {A U₀ C₀ u₀ : ℝ} (hA : 0 ≤ A) (hU₀ : 0 ≤ U₀) (hC₀ : 0 ≤ C₀)
    (hF : ContDiff ℝ 30 F) (hFA : ∀ r ≤ 30, ∀ u, ‖iteratedDeriv r F u‖ ≤ A)
    (hl : ∀ u ≤ -1, F u = 0) (hr : ∀ u ≥ 1, F u = 1)
    (hu₀ : 0 ≤ u₀) (hu₀' : 2 * u₀ ≤ narrowWindowB)
    (hφ : ∀ u ≥ u₀, φ u = 0) (hφ₁ : ∀ u, |φ u| ≤ 1)
    (hcard : ∀ H, 0 < H → H < 1 → (scaledNarrowWindowActive n hn ha j₀ H).card ≤
      C₀ * (1 + Real.log (1 / H) / a))
    (Q : ι → Space × Space → ℝ)
    (hQ : ∀ τ j, ContDiff ℝ 30
      (fun p : Space × (Fin 3 → ℝ) ↦ Q τ (p.1, (n j)⁻¹ • WithLp.toLp 2 p.2)))
    (hQB : ∀ τ j r, r ≤ 30 → ∀ x, ‖iteratedFDeriv ℝ r
      (fun p : Space × (Fin 3 → ℝ) ↦ Q τ (p.1, (n j)⁻¹ • WithLp.toLp 2 p.2)) x‖ ≤ U₀) :
    ∃ C ≥ (0 : ℝ), ∀ τ H, 0 < H → H < 1 → ∀ r ≤ 14, ∀ y ξ : Space,
      ‖iteratedFDeriv ℝ r (fun x : Space × Space ↦ logBandSymbol hn ha j₀ F φ w H
        (narrowGapFrequency (b τ) H x.1 (WithLp.ofLp (H • (J ξ • x.2)))) x.1 (H • (J ξ • x.2))
          (Q τ)) (y, (J ξ)⁻¹ • ξ)‖ ≤ C * J ξ ^ (1 / 50 : ℝ) := by
  have hell' (τ : ι) (y : Space) (z : Fin 3 → ℝ) :
      κ * ‖z‖ ^ 2 ≤ ∑ i, ∑ j, b τ y i j * z i * z j := by
    have h := hell τ y (WithLp.toLp 2 z)
    have hz : ‖z‖ ≤ ‖(WithLp.toLp 2 z : Space)‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦
        PiLp.norm_apply_le (WithLp.toLp 2 z : Space) i
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2) hκ.le).trans
      (h.trans_eq ?_)
    simp only [mul_assoc]
  obtain ⟨L, hL, hjet⟩ := exists_logBand_physical_test_jet_le hB hκ
    (fun τ i j ↦ (hb τ i j).of_le (by simp)) hbB hell' hn ha hc j₀ hw hw₁ hhigh hgap hA hU₀ hC₀
    hF hFA hl hr hu₀ hu₀' hφ hφ₁ hcard Q hQ hQB
  obtain ⟨-, -, D, hD, -, -, hroot, -⟩ := exists_graph_join_metric_angular_normalized_jets
    (fun τ i j y ↦ b τ y i j) hB hκ hb (fun τ i j r hr y ↦ hbB τ i j r hr y) hell
  let R := Real.sqrt (3 / κ)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  obtain ⟨E, hE, hpow⟩ := exists_log_pow_le ha hR
  have hE₀ : 0 ≤ E := zero_le_one.trans hE
  refine ⟨L * E * D ^ (1 / 50 : ℝ), by positivity, fun τ H hH hH₁ r hr₁ y ξ ↦ ?_⟩
  have hξ := japaneseBracket_pos ξ
  have hx : 1 ≤ 1 / H := (one_le_div hH).2 hH₁.le
  have hx₀ : 0 < 1 / H := one_div_pos.mpr hH
  have hw₀ (j : ℕ) : 0 < w j := (mul_pos hc (Real.exp_pos _)).trans_le (hw j)
  let U := 2 * narrowWindowB * (Real.log (1 / H) / a) + 1
  let k (p : Space × Space) := narrowGapFrequency (b τ) H p.1 (WithLp.ofLp p.2)
  let q (p : Space × Space) := logBandSymbol hn ha j₀ F φ w H (k p) p.1 p.2 (Q τ)
  let T : Space × Space →L[ℝ] Space × Space :=
    (ContinuousLinearMap.fst ℝ Space Space).prod
      ((H * J ξ) • ContinuousLinearMap.snd ℝ Space Space)
  have hTx (x : Space × Space) : T x = (x.1, H • (J ξ • x.2)) := by
    change (x.1, (H * J ξ) • x.2) = _
    rw [mul_smul]
  have hpt : T (y, (J ξ)⁻¹ • ξ) = (y, H • ξ) := by
    rw [hTx, smul_inv_smul₀ hξ.ne']
  change ‖iteratedFDeriv ℝ r (fun x : Space × Space ↦ q (x.1, H • (J ξ • x.2)))
    (y, (J ξ)⁻¹ • ξ)‖ ≤ _
  rw [show (fun x : Space × Space ↦ q (x.1, H • (J ξ • x.2))) = q ∘ T from
    funext fun x ↦ congrArg q (hTx x).symm]
  obtain ⟨hq, hqj⟩ := hjet τ H hH hH₁
  have hkc : Continuous k := by
    unfold k narrowGapFrequency
    refine Real.continuous_sqrt.comp (continuous_const.add (continuous_finsetSum _ fun i _ ↦
      continuous_finsetSum _ fun j _ ↦ ?_))
    have hz (i : Fin 3) : Continuous (fun p : Space × Space ↦ (WithLp.ofLp p.2) i) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).continuous.comp continuous_snd
    exact (((hb τ i j).continuous.comp continuous_fst).mul (hz i)).mul (hz j)
  have hsupp (p : Space × Space) (hp : k p < 1 ∨ U < k p) : q p = 0 := by
    rcases hp with hp | hp
    · refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj' := (mem_scaledNarrowWindowActive.mp hj).1
      have hz (i : ℕ) (hi : j₀ ≤ i) : F ((k p - n i) / w i) = 0 := hl _ (by
        rw [div_le_iff₀ (hw₀ i)]
        linarith only [hp, hhigh i hi, hw₀ i])
      rw [logBandWeight, hz j hj', hz (j + 1) (hj'.trans (Nat.le_succ _)), sub_zero, zero_mul,
        mul_zero]
    · by_contra hne
      exact hp.not_ge (logBandSymbol_frequency_le_of_ne_zero hn ha j₀ hH hH₁.le hr hw₀ hw₁ hgap
        _ _ _ hne)
  by_cases hk : 1 ≤ k (y, H • ξ) ∧ k (y, H • ξ) ≤ U
  · have hkr : k (y, H • ξ) = H * graphMetricRoot (fun i j y ↦ b τ y i j) y
        ((2 * Real.pi : ℝ)⁻¹ • ξ) := narrowGapFrequency_radian_eq_graphMetricRoot (b τ) hH.le y ξ
    have hrt : graphMetricRoot (fun i j y ↦ b τ y i j) y ((2 * Real.pi : ℝ)⁻¹ • ξ) ≤ D * J ξ := by
      have h := hroot τ 0 (by norm_num) y ξ
      rw [norm_iteratedFDeriv_zero, smul_inv_smul₀ hξ.ne'] at h
      exact (le_abs_self _).trans h
    have hinv : 1 / H ≤ D * J ξ := by
      rw [div_le_iff₀ hH, mul_comm]
      exact (hk.1.trans_eq hkr).trans (mul_le_mul_of_nonneg_left hrt hH.le)
    have hz := norm_le_logBand_radius_of_frequency_le hκ (hell' τ) hk.2
    rw [norm_smul, Real.norm_of_nonneg hH.le] at hz
    have hJξ : J ξ ≤ 1 + ‖ξ‖ := japaneseBracket_le_one_add_norm ξ
    have hHJ : H * J ξ ≤ 1 + R * U := by
      have h := mul_le_mul_of_nonneg_left hJξ hH.le
      rw [mul_add, mul_one] at h
      linarith only [h, hz, hH₁]
    have hRU : 1 ≤ 1 + R * U := le_add_of_nonneg_right (mul_nonneg hR (by
      have h₁ := Real.log_nonneg hx
      have h₂ : 0 ≤ narrowWindowB := by norm_num [narrowWindowB]
      positivity))
    have hT : ‖T‖ ≤ 1 + R * U := by
      refine T.opNorm_le_bound (zero_le_one.trans hRU) fun x ↦ ?_
      change ‖(x.1, (H * J ξ) • x.2)‖ ≤ _
      rw [Prod.norm_def, max_le_iff, norm_smul, Real.norm_of_nonneg (mul_nonneg hH.le hξ.le)]
      exact ⟨(norm_fst_le x).trans (le_mul_of_one_le_left (norm_nonneg _) hRU),
        mul_le_mul hHJ (norm_snd_le x) (norm_nonneg _) (zero_le_one.trans hRU)⟩
    rw [T.iteratedFDeriv_comp_right hq _ (by exact_mod_cast hr₁.trans (by norm_num : 14 ≤ 30))]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hHp : H ^ (-(1 / 100 : ℝ)) = (1 / H) ^ (1 / 100 : ℝ) := by
      rw [one_div H, Real.inv_rpow hH.le, Real.rpow_neg hH.le]
    calc
      _ ≤ (L * (1 / H) ^ (1 / 100 : ℝ)) * (E * (1 / H) ^ (1 / 100 : ℝ)) := by
        refine mul_le_mul ((hqj r (hr₁.trans (by norm_num)) _).trans_eq (by rw [hHp]))
          ((pow_le_pow_left₀ (norm_nonneg _) hT r).trans (hpow H hH hH₁ r hr₁))
          (by positivity) (by positivity)
      _ = L * E * (1 / H) ^ (1 / 50 : ℝ) := by
        rw [show (1 / 50 : ℝ) = 1 / 100 + 1 / 100 by norm_num, Real.rpow_add hx₀]
        ring
      _ ≤ L * E * (D * J ξ) ^ (1 / 50 : ℝ) := by
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx₀.le hinv (by norm_num))
          (mul_nonneg hL hE₀)
      _ = _ := by rw [Real.mul_rpow hD hξ.le]; ring
  · have ho : IsOpen {p : Space × Space | k p < 1 ∨ U < k p} :=
      (isOpen_lt hkc continuous_const).union (isOpen_lt continuous_const hkc)
    have hmem : T (y, (J ξ)⁻¹ • ξ) ∈ {p : Space × Space | k p < 1 ∨ U < k p} := by
      rw [hpt]
      by_contra hn
      exact hk ⟨not_lt.mp fun h ↦ hn (Or.inl h), not_lt.mp fun h ↦ hn (Or.inr h)⟩
    have he : q ∘ T =ᶠ[𝓝 (y, (J ξ)⁻¹ • ξ)] fun _ ↦ 0 := by
      filter_upwards [T.continuous.continuousAt.eventually (ho.mem_nhds hmem)] with x hx
      exact hsupp _ hx
    have hz : iteratedFDeriv ℝ r (fun _ : Space × Space ↦ (0 : ℝ)) (y, (J ξ)⁻¹ • ξ) = 0 := by
      simp
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ he r).eq_of_nhds, hz, norm_zero]
    positivity

end NLW
