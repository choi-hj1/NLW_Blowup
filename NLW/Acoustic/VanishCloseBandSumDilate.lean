module

public import NLW.Acoustic.VanishCloseBandSumJets
public import NLW.Acoustic.VanishCloseTransportJets

import all NLW.Acoustic.GraphJoinSignedExtraction
import all NLW.Acoustic.VanishCloseTransportJets
import all NLW.Scalar.NarrowGapSymbolJets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Orders of symbols supported at logarithmic magnitudes

Section 8.9: the symbols of Lemma 8.14 have jets bounded by `H^(-1/100)` in the rescaled covector `z
= H ξ`, and live at magnitudes `k` between one and a multiple of `log (1 / H)`. There `H` is at most
a power of the reciprocal covector, so that the symbols have order `1 / 50` in the radian covector,
and with one factor `H` they have order `-24 / 25`.

* `exists_logarithmic_symbol_jets`: the two orders, uniformly in the scale and the metric.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "J" => japaneseBracket
local notation "Raw" => Space × (Fin 3 → ℝ)

/-- The rescaled covector in coordinates. -/
@[expose] def vanishCloseBandSumScale (H : ℝ) (w : Space × Space) : Raw := (w.1, WithLp.ofLp (H • w.2))

private def scaleCLM (H : ℝ) : Space × Space →L[ℝ] Raw :=
  (ContinuousLinearMap.fst ℝ Space Space).prod
    (H • ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap.comp
      (ContinuousLinearMap.snd ℝ Space Space)))

private theorem scaleCLM_apply (H : ℝ) (w : Space × Space) :
    scaleCLM H w = vanishCloseBandSumScale H w := rfl

theorem contDiff_vanishCloseBandSumScale (H : ℝ) : ContDiff ℝ ∞ (vanishCloseBandSumScale H) :=
  (scaleCLM H).contDiff

private theorem norm_scaleCLM_le {H : ℝ} (hH : 0 ≤ H) : ‖scaleCLM H‖ ≤ 1 + H := by
  refine (scaleCLM H).opNorm_le_bound (by positivity) fun w ↦ ?_
  have hz : ‖WithLp.ofLp (H • w.2)‖ ≤ ‖H • w.2‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ PiLp.norm_apply_le (H • w.2) i
  have h₁ := norm_fst_le w
  have h₂ := mul_le_mul_of_nonneg_left (norm_snd_le w) hH
  have h₃ := norm_nonneg w
  rw [norm_smul, Real.norm_of_nonneg hH] at hz
  change max ‖w.1‖ ‖WithLp.ofLp (H • w.2)‖ ≤ _
  refine max_le ?_ ?_
  · nlinarith only [h₁, h₃, mul_nonneg hH h₃]
  · linarith only [hz, h₂, h₃]

/-- Section 8.9: symbols whose jets in the rescaled covector are at most `L H^(-1/100)` and which
live at magnitudes between `1` and `6 b_* log (1 / H) / a + 3`, with `b_* = 10 l₀`, have order `1 /
50` in the radian covector, and order `-24 / 25` after multiplication by `H`. The constant is
uniform in the scale, in the index `τ` of the metrics and in the symbol. -/
theorem exists_logarithmic_symbol_jets {ι : Type*} {b : ι → Space → Matrix (Fin 3) (Fin 3) ℝ}
    {B κ a : ℝ} (hB : 0 < B) (hκ : 0 < κ) (ha : 0 < a)
    (hb : ∀ τ i j, ContDiff ℝ ∞ (fun y ↦ b τ y i j))
    (hbB : ∀ τ i j r, r ≤ 30 → ∀ y, ‖iteratedFDeriv ℝ r (fun z ↦ b τ z i j) y‖ ≤ B)
    (hell : ∀ τ y (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, b τ y i j * (ξ i * ξ j)) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C ≥ (0 : ℝ), ∀ τ H, 0 < H → H < 1 → ∀ q : Raw → ℝ, ContDiff ℝ ∞ q →
      (∀ r ≤ 14, ∀ x, ‖iteratedFDeriv ℝ r q x‖ ≤ L * H ^ (-(1 / 100 : ℝ))) →
      (∀ x, q x ≠ 0 → 1 ≤ narrowGapFrequency (b τ) H x.1 x.2 ∧
        narrowGapFrequency (b τ) H x.1 x.2 ≤ 3 * (2 * narrowWindowB * (Real.log (1 / H) / a) + 1)) →
      VanishCloseBandSumJets (1 / 50) C (fun w ↦ q (vanishCloseBandSumScale H w)) ∧
      VanishCloseBandSumJets (-(24 / 25)) C (fun w ↦ H * q (vanishCloseBandSumScale H w)) := by
  have hell' (τ : ι) (y : Space) (z : Fin 3 → ℝ) :
      κ * ‖z‖ ^ 2 ≤ ∑ i, ∑ j, b τ y i j * z i * z j := by
    have h := hell τ y (WithLp.toLp 2 z)
    have hz : ‖z‖ ≤ ‖(WithLp.toLp 2 z : Space)‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦
        PiLp.norm_apply_le (WithLp.toLp 2 z : Space) i
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2) hκ.le).trans
      (h.trans_eq ?_)
    simp only [mul_assoc]
  obtain ⟨-, -, D, hD, -, -, hroot, -⟩ := exists_graph_join_metric_angular_normalized_jets
    (fun τ i j y ↦ b τ y i j) hB hκ hb (fun τ i j r hr y ↦ hbB τ i j r hr y) hell
  let R := 3 * Real.sqrt (3 / κ)
  have hR : 0 ≤ R := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  obtain ⟨E, hE, hpow⟩ := exists_log_pow_le ha (add_nonneg zero_le_one hR)
  have hE₀ : 0 ≤ E := zero_le_one.trans hE
  let C := L * E * D ^ (1 / 50 : ℝ) + L * E * E * (D ^ (1 / 100 : ℝ) * D ^ (1 / 50 : ℝ))
  have hC : 0 ≤ C := by positivity
  refine ⟨C, hC, fun τ H hH hH₁ q hq hqj hsupp ↦ ?_⟩
  have hx : 1 ≤ 1 / H := (one_le_div hH).2 hH₁.le
  have hx₀ : 0 < 1 / H := one_div_pos.mpr hH
  let U := 2 * narrowWindowB * (Real.log (1 / H) / a) + 1
  have hU : 1 ≤ U := by
    have h₁ := Real.log_nonneg hx
    have h₂ : 0 ≤ narrowWindowB := by norm_num [narrowWindowB]
    exact le_add_of_nonneg_left (by positivity)
  let k (p : Raw) := narrowGapFrequency (b τ) H p.1 p.2
  have hkc : Continuous k := (contDiff_narrowGapFrequency (N := ∞) hH (hb τ)
    (fun y z ↦ (mul_nonneg hκ.le (sq_nonneg _)).trans (hell' τ y z))).continuous
  let f (w : Space × Space) := q (vanishCloseBandSumScale H w)
  have hf : ContDiff ℝ ∞ f := hq.comp (contDiff_vanishCloseBandSumScale H)
  -- each jet is zero, or the point is at a logarithmic magnitude
  have key (r : ℕ) (hr : r ≤ 14) (y ξ : Space) :
      ‖iteratedFDeriv ℝ r (fun x : Space × Space ↦ f (x.1, J ξ • x.2)) (y, (J ξ)⁻¹ • ξ)‖ ≤
        L * E * D ^ (1 / 50 : ℝ) * J ξ ^ (1 / 50 : ℝ) ∧
      H * ‖iteratedFDeriv ℝ r (fun x : Space × Space ↦ f (x.1, J ξ • x.2)) (y, (J ξ)⁻¹ • ξ)‖ ≤
        L * E * E * (D ^ (1 / 100 : ℝ) * D ^ (1 / 50 : ℝ)) * J ξ ^ (-(24 / 25) : ℝ) := by
    have hξ := japaneseBracket_pos ξ
    have hξ₁ := one_le_japaneseBracket ξ
    let T := scaleCLM (H * J ξ)
    have hTx (x : Space × Space) : T x = vanishCloseBandSumScale H (x.1, J ξ • x.2) := by
      change (x.1, WithLp.ofLp ((H * J ξ) • x.2)) = (x.1, WithLp.ofLp (H • (J ξ • x.2)))
      rw [mul_smul]
    have hpt : T (y, (J ξ)⁻¹ • ξ) = (y, WithLp.ofLp (H • ξ)) := by
      rw [hTx]
      change (y, WithLp.ofLp (H • (J ξ • (J ξ)⁻¹ • ξ))) = _
      rw [smul_inv_smul₀ hξ.ne']
    have hfun : (fun x : Space × Space ↦ f (x.1, J ξ • x.2)) = q ∘ T :=
      funext fun x ↦ congrArg q (hTx x).symm
    rw [hfun]
    by_cases hk : 1 ≤ k (y, WithLp.ofLp (H • ξ)) ∧ k (y, WithLp.ofLp (H • ξ)) ≤ 3 * U
    · have hkr : k (y, WithLp.ofLp (H • ξ)) = H * graphMetricRoot (fun i j y ↦ b τ y i j) y
          ((2 * Real.pi : ℝ)⁻¹ • ξ) := narrowGapFrequency_radian_eq_graphMetricRoot (b τ) hH.le y ξ
      have hrt : graphMetricRoot (fun i j y ↦ b τ y i j) y ((2 * Real.pi : ℝ)⁻¹ • ξ) ≤ D * J ξ := by
        have h := hroot τ 0 (by norm_num) y ξ
        rw [norm_iteratedFDeriv_zero, smul_inv_smul₀ hξ.ne'] at h
        exact (le_abs_self _).trans h
      have hinv : 1 / H ≤ D * J ξ := by
        rw [div_le_iff₀ hH, mul_comm]
        exact (hk.1.trans_eq hkr).trans (mul_le_mul_of_nonneg_left hrt hH.le)
      have hz := norm_le_logBand_radius_of_frequency_le hκ (hell' τ) hk.2
      rw [WithLp.toLp_ofLp, norm_smul, Real.norm_of_nonneg hH.le] at hz
      have hHJ : H * J ξ ≤ 1 + R * U := by
        have h := mul_le_mul_of_nonneg_left (japaneseBracket_le_one_add_norm ξ) hH.le
        rw [mul_add, mul_one] at h
        have hz' : H * ‖ξ‖ ≤ R * U := hz.trans_eq (by simp only [R]; ring)
        linarith only [h, hz', hH₁]
      have hRU : 1 + H * J ξ ≤ 1 + (1 + R) * U := by linarith only [hHJ, hU]
      have hHJ₀ : 0 ≤ H * J ξ := mul_nonneg hH.le hξ.le
      have hT : ‖T‖ ≤ 1 + (1 + R) * U := (norm_scaleCLM_le hHJ₀).trans hRU
      have hHp : H ^ (-(1 / 100 : ℝ)) = (1 / H) ^ (1 / 100 : ℝ) := by
        rw [one_div H, Real.inv_rpow hH.le, Real.rpow_neg hH.le]
      have h₁ : ‖iteratedFDeriv ℝ r (q ∘ T) (y, (J ξ)⁻¹ • ξ)‖ ≤ L * E * (1 / H) ^ (1 / 50 : ℝ) := by
        rw [T.iteratedFDeriv_comp_right (n := ∞) hq _ (by simp)]
        refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        calc
          _ ≤ (L * (1 / H) ^ (1 / 100 : ℝ)) * (E * (1 / H) ^ (1 / 100 : ℝ)) :=
            mul_le_mul ((hqj r hr _).trans_eq (by rw [hHp]))
              ((pow_le_pow_left₀ (norm_nonneg _) hT r).trans (hpow H hH hH₁ r hr))
              (by positivity) (by positivity)
          _ = _ := by
            rw [show (1 / 50 : ℝ) = 1 / 100 + 1 / 100 by norm_num, Real.rpow_add hx₀]
            ring
      have h₂ : (1 / H) ^ (1 / 50 : ℝ) ≤ D ^ (1 / 50 : ℝ) * J ξ ^ (1 / 50 : ℝ) :=
        (Real.rpow_le_rpow hx₀.le hinv (by norm_num)).trans_eq (Real.mul_rpow hD hξ.le)
      have h₃ : (1 / H) ^ (1 / 100 : ℝ) ≤ D ^ (1 / 100 : ℝ) * J ξ ^ (1 / 100 : ℝ) :=
        (Real.rpow_le_rpow hx₀.le hinv (by norm_num)).trans_eq (Real.mul_rpow hD hξ.le)
      have h₄ : H ≤ E * (1 / H) ^ (1 / 100 : ℝ) * (J ξ)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hξ]
        have h := hpow H hH hH₁ 1 (by norm_num)
        rw [pow_one] at h
        linarith only [h, hRU]
      have h₅ : (J ξ)⁻¹ * (J ξ ^ (1 / 100 : ℝ) * J ξ ^ (1 / 50 : ℝ)) ≤ J ξ ^ (-(24 / 25) : ℝ) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hξ, ← Real.rpow_add hξ]
        exact Real.rpow_le_rpow_of_exponent_le hξ₁ (by norm_num)
      refine ⟨h₁.trans ((mul_le_mul_of_nonneg_left h₂ (mul_nonneg hL hE₀)).trans_eq (by ring)), ?_⟩
      calc
        _ ≤ (E * (D ^ (1 / 100 : ℝ) * J ξ ^ (1 / 100 : ℝ)) * (J ξ)⁻¹) *
            (L * E * (D ^ (1 / 50 : ℝ) * J ξ ^ (1 / 50 : ℝ))) := by
          refine mul_le_mul (h₄.trans ?_)
            (h₁.trans (mul_le_mul_of_nonneg_left h₂ (mul_nonneg hL hE₀))) (norm_nonneg _)
              (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ hE₀)
            (inv_nonneg.mpr hξ.le)
        _ = L * E * E * (D ^ (1 / 100 : ℝ) * D ^ (1 / 50 : ℝ)) *
            ((J ξ)⁻¹ * (J ξ ^ (1 / 100 : ℝ) * J ξ ^ (1 / 50 : ℝ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h₅ (by positivity)
    · have ho : IsOpen {p : Raw | k p < 1 ∨ 3 * U < k p} :=
        (isOpen_lt hkc continuous_const).union (isOpen_lt continuous_const hkc)
      have hmem : T (y, (J ξ)⁻¹ • ξ) ∈ {p : Raw | k p < 1 ∨ 3 * U < k p} := by
        rw [hpt]
        by_contra hn
        exact hk ⟨not_lt.mp fun h ↦ hn (Or.inl h), not_lt.mp fun h ↦ hn (Or.inr h)⟩
      have he : q ∘ T =ᶠ[𝓝 (y, (J ξ)⁻¹ • ξ)] fun _ ↦ 0 := by
        filter_upwards [T.continuous.continuousAt.eventually (ho.mem_nhds hmem)] with x hx
        by_contra hne
        obtain ⟨h₁, h₂⟩ := hsupp _ hne
        rcases hx with hx | hx
        · exact h₁.not_gt hx
        · exact h₂.not_gt hx
      have hz : iteratedFDeriv ℝ r (fun _ : Space × Space ↦ (0 : ℝ)) (y, (J ξ)⁻¹ • ξ) = 0 := by simp
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ he r).eq_of_nhds, hz, norm_zero, mul_zero]
      exact ⟨by positivity, by positivity⟩
  refine ⟨⟨hf, hC, fun r hr y ξ ↦ (key r hr y ξ).1.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by positivity)) (Real.rpow_nonneg (japaneseBracket_pos ξ).le _))⟩,
    contDiff_const.mul hf, hC, fun r hr y ξ ↦ ?_⟩
  have hs : ContDiff ℝ ∞ (fun x : Space × Space ↦ f (x.1, J ξ • x.2)) :=
    hf.comp (contDiff_fst.prodMk (contDiff_const.fun_smul contDiff_snd))
  have hs' := hs.contDiffAt (x := (y, (J ξ)⁻¹ • ξ)) |>.of_le (by simp : (r : ℕ∞ω) ≤ ∞)
  have he : iteratedFDeriv ℝ r (fun x : Space × Space ↦ H * f (x.1, J ξ • x.2)) (y, (J ξ)⁻¹ • ξ) =
      H • iteratedFDeriv ℝ r (fun x : Space × Space ↦ f (x.1, J ξ • x.2)) (y, (J ξ)⁻¹ • ξ) :=
    iteratedFDeriv_const_smul_apply' (a := H) hs'
  change ‖iteratedFDeriv ℝ r (fun x : Space × Space ↦ H * f (x.1, J ξ • x.2)) (y, (J ξ)⁻¹ • ξ)‖ ≤ _
  rw [he, norm_smul, Real.norm_of_nonneg hH.le]
  exact (key r hr y ξ).2.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (by positivity)) (Real.rpow_nonneg (japaneseBracket_pos ξ).le _))

end NLW
