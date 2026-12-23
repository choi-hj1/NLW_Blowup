module

public import NLW.Angular.LowTransfer
public import NLW.Angular.LowMode

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Low spectral modes of the balanced trace error -/

public section

open MeasureTheory
open scoped ContDiff

namespace NLW

/-- The low cutoff at scale `D₁ / (2J)` gives the trace error bound
for every physical angular word. The only derivative bounds used on the
data are for the word on `U` and for the shorter word on `F`. -/
theorem exists_low_trace_word_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {D D₁ J r : ℝ}, 1 ≤ D → 120 * D ≤ D₁ → D₁ ≤ J →
      ∀ {n : ℕ}, 0 < n → ∀ {p : Fin n → UnitSphere} {S : Fin n → Finset UnitSphere},
        AngularPacketGeometry (D / J) r p S →
        ∀ {L : ℕ}, 1 ≤ L → 2 ≤ (L : ℝ) * (D₁ / (2 * J)) →
          (L : ℝ) * (D₁ / (2 * J)) ≤ 3 →
        ∀ {F U : Space → ℝ}, ContDiff ℝ ∞ F → ContDiff ℝ ∞ U →
          (∀ i, (∫ z in angularCell p i, F (z : Space) ∂sphereProb) = 0) →
        ∀ (w : List (Fin 3 × Fin 3)) {M : ℝ},
          (∀ z : UnitSphere, |F (z : Space)| ≤ M) →
          (∀ z : UnitSphere, |scaledAngularWord J w.tail F (z : Space)| ≤ M) →
          (∀ z : UnitSphere, |scaledAngularWord J w U (z : Space)| ≤ M) →
          ∀ x : UnitSphere,
            let a := fun l => spectralCutoff (zonalEigen (D₁ / (2 * J)) l)
            |scaledAngularWord J w (zonalIntegral (zonalSum L a)
              (fun z => F z - (J ^ 2)⁻¹ * sphericalLaplaceAt U z)) (x : Space)| ≤
                C * M * (D / D₁ + (D₁ ^ 2)⁻¹) := by
  obtain ⟨B, hB, hcut⟩ := exists_spectralCutoff_derivative_bounds
  obtain ⟨B', hB', hcut'⟩ := exists_id_mul_spectralCutoff_derivative_bounds
  let C_F := max (29393280000000 * B) (756 * (243000000 * B))
  let C_U := 4 * (30618000000 * B')
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hB'₀ : 0 < B' := zero_lt_one.trans_le hB'
  have hC_F : 0 < C_F := (mul_pos (by norm_num : (0 : ℝ) < 29393280000000) hB₀).trans_le
    (le_max_left _ _)
  have hC_U : 0 < C_U := by dsimp only [C_U]; positivity
  refine ⟨C_F + C_U, add_pos hC_F hC_U, ?_⟩
  intro D D₁ J r hD hD₁ hJ n hn p S hgeom L hL hLlo hLhi F U hF hU hmean w M hF₀ hFtail hUw x
  let h := D₁ / (2 * J)
  let a := fun l => spectralCutoff (zonalEigen h l)
  let b := fun l => zonalEigen h l * spectralCutoff (zonalEigen h l)
  let P := zonalIntegral (zonalSum L a) F
  let Q := zonalIntegral (zonalSum L b) U
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hD₁pos : 0 < D₁ := (mul_pos (by norm_num : (0 : ℝ) < 120) hDpos).trans_le hD₁
  have hJpos : 0 < J := hD₁pos.trans_le hJ
  have hh : 0 < h := div_pos hD₁pos (mul_pos zero_lt_two hJpos)
  have hh₂ : h ≤ 1 / 2 := by
    apply (div_le_iff₀ (mul_pos zero_lt_two hJpos)).mpr
    linarith only [hJ]
  have hM : 0 ≤ M := (abs_nonneg _).trans (hF₀ x)
  have hsym {t : ℝ} (ht : 2 ≤ t) : spectralCutoff t = 0 :=
    spectralCutoff_eq_zero (ht.trans (le_abs_self t))
  have hdata (t : ℝ) (_ : 0 ≤ t) :
      |spectralCutoff t| ≤ B ∧ |deriv (deriv spectralCutoff) t| ≤ B ∧
      |deriv (deriv (deriv spectralCutoff)) t| ≤ B ∧
      |deriv (deriv (deriv (deriv spectralCutoff))) t| ≤ B :=
    ⟨(hcut t).1, (hcut t).2.2⟩
  have hPword : |scaledAngularWord J w P (x : Space)| ≤ C_F * M * (D / D₁) := by
    cases w with
    | nil =>
      have hFbound := abs_zonalApply_low_mode_le hDpos hD₁ hJ hn hgeom
        (contDiff_spectralCutoff.of_le (by simp)) (fun _ => hsym) hdata hLlo hLhi
        (hF.continuous.comp continuous_subtypeVal) hF₀ hmean x
      change |zonalApply L a (fun z => F (z : Space)) x| ≤ _
      exact hFbound.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hM) (div_nonneg hDpos.le hD₁pos.le))
    | cons ij w =>
      obtain ⟨hsupp, hval, hdiff⟩ := compact_zonal_symbol_bounds
        (contDiff_spectralCutoff.of_le (by simp)) (fun _ => hsym) hdata hh hh₂ hLlo hLhi
      have hFbound := abs_scaledAngularWord_zonalIntegral_cons_le hL
        (fun l => (hval l).trans (le_mul_of_one_le_left hB₀.le (by norm_num)))
        hsupp hdiff hF ij.1 ij.2 w hFtail hD₁pos hJpos hLhi x
      change |scaledAngularWord J (ij :: w) P (x : Space)| ≤ _
      calc
        _ ≤ 756 * (243000000 * B) * M / D₁ := hFbound
        _ = 756 * (243000000 * B) * M * (1 / D₁) := by rw [mul_one_div]
        _ ≤ C_F * M * (D / D₁) := mul_le_mul
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hM)
          (div_le_div_of_nonneg_right hD hD₁pos.le) (div_nonneg zero_le_one hD₁pos.le)
          (mul_nonneg hC_F.le hM)
  have hk (a' : ℕ → ℝ) : ContDiff ℝ ∞ (zonalSum L a') :=
    ContDiff.sum fun _ _ => contDiff_const.mul (contDiff_legendre _)
  have hQword : |scaledAngularWord J w Q (x : Space)| ≤ 30618000000 * B' * M := by
    change |scaledAngularWord J w (zonalIntegral (zonalSum L b) U) (x : Space)| ≤ _
    rw [scaledAngularWord_zonalIntegral J w (hk b) hU]
    exact abs_zonalApply_compact_symbol_le (contDiff_id_mul_spectralCutoff.of_le (by simp))
      (fun t ht => id_mul_spectralCutoff_eq_zero (ht.trans (le_abs_self t)))
      (fun t _ => ⟨(hcut' t).1, (hcut' t).2.2⟩) hh hh₂ hLlo hLhi
      ((contDiff_scaledAngularWord J w hU).continuous.comp continuous_subtypeVal) hUw x
  have hErr : ContDiff ℝ ∞ (fun z => F z - (J ^ 2)⁻¹ * sphericalLaplaceAt U z) :=
    hF.sub (contDiff_const.mul (contDiff_sphericalLaplaceAt hU))
  have hQ : ContDiff ℝ ∞ Q := contDiff_zonalIntegral (hk b) hU
  have hP : ContDiff ℝ ∞ P := contDiff_zonalIntegral (hk a) hF
  have hWordEq := scaledAngularWord_eqOn_unitSphere J w (contDiff_zonalIntegral (hk a) hErr)
    (hP.add (contDiff_const.mul hQ)) (zonalIntegral_low_trace_eqOn hD₁pos hJpos L hF hU)
  change |scaledAngularWord J w (zonalIntegral (zonalSum L a)
    (fun z => F z - (J ^ 2)⁻¹ * sphericalLaplaceAt U z)) (x : Space)| ≤ _
  have hxEq := hWordEq x.property
  change scaledAngularWord J w (zonalIntegral (zonalSum L a)
    (fun z => F z - (J ^ 2)⁻¹ * sphericalLaplaceAt U z)) (x : Space) =
    scaledAngularWord J w (fun y => P y + (4 / D₁ ^ 2) * Q y) (x : Space) at hxEq
  rw [hxEq, scaledAngularWord_add_const_mul J _ w hP hQ]
  calc
    _ ≤ |scaledAngularWord J w P (x : Space)| +
      |(4 / D₁ ^ 2) * scaledAngularWord J w Q (x : Space)| := abs_add_le _ _
    _ ≤ C_F * M * (D / D₁) + (4 / D₁ ^ 2) * (30618000000 * B' * M) := by
      rw [abs_mul, abs_of_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg D₁))]
      exact add_le_add hPword
        (mul_le_mul_of_nonneg_left hQword (div_nonneg (by norm_num) (sq_nonneg D₁)))
    _ = C_F * M * (D / D₁) + C_U * M * (D₁ ^ 2)⁻¹ := by dsimp only [C_U]; ring
    _ ≤ _ := by
      have h₁ := mul_nonneg (mul_nonneg hC_U.le hM) (div_nonneg hDpos.le hD₁pos.le)
      have h₂ := mul_nonneg (mul_nonneg hC_F.le hM) (inv_nonneg.mpr (sq_nonneg D₁))
      nlinarith only [h₁, h₂]

end NLW
