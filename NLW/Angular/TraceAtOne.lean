module

public import NLW.Angular.HeatTheorem
public import NLW.Angular.TracePropagation
public import NLW.Angular.TraceErrors
import NLW.Angular.LowMode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The adjusted spherical heat trace at time one -/

public section

open Function MeasureTheory Set
open scoped BigOperators ContDiff

namespace NLW

private theorem heatSourceDecay_mono {A B a b : ℝ} {f : ℝ → Space → ℝ}
    (hf : HasHeatSourceDecay A a b f) (hAB : A ≤ B) : HasHeatSourceDecay B a b f := by
  intro t ht y
  have h := mul_le_mul_of_nonneg_right hAB (by positivity : 0 ≤ ((1 + t / b) ^ 2)⁻¹)
  exact ⟨(hf t ht y).1.trans h, (hf t ht y).2.trans h⟩

private theorem angularHeatAdjusted_solves_of_word_decay
    {f : ℝ → Space → ℝ} {F U : Space → ℝ} {J D₁ a : ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f)) (hF : ContDiff ℝ ∞ F) (hU : ContDiff ℝ ∞ U)
    (ha : 0 ≤ a) (hb : 1 ≤ D₁ ^ 2)
    (hdec : ∀ w, ∃ A, 0 ≤ A ∧ HasHeatSourceDecay A a (D₁ ^ 2) (fun t => scaledAngularWord 1 w (f t))) :
    ∀ x ≥ a, ∀ y : UnitSphere, HasDerivWithinAt (fun t => angularHeatAdjusted J D₁ a f F U t y)
      (f x (y : Space) + (1 / (2 * J)) ^ 2 *
        sphereLaplacian (angularHeatAdjusted J D₁ a f F U x) y) (Ici a) x := by
  obtain ⟨A, hA, h₀⟩ := hdec []
  choose B hB h₁ using fun ij : Fin 3 × Fin 3 => hdec [ij]
  choose D hD h₂ using fun ij : Fin 3 × Fin 3 => hdec [ij, ij]
  let K := A + (∑ ij, B ij) + ∑ ij, D ij
  have hsumB : 0 ≤ ∑ ij, B ij := Finset.sum_nonneg fun ij _ => hB ij
  have hsumD : 0 ≤ ∑ ij, D ij := Finset.sum_nonneg fun ij _ => hD ij
  have hK : 0 ≤ K := add_nonneg (add_nonneg hA hsumB) hsumD
  have hAK : A ≤ K := (le_add_of_nonneg_right hsumB).trans (le_add_of_nonneg_right hsumD)
  have hBK (ij : Fin 3 × Fin 3) : B ij ≤ K := by
    have hle : B ij ≤ ∑ p, B p := Finset.single_le_sum (fun p _ => hB p) (Finset.mem_univ _)
    exact hle.trans ((le_add_of_nonneg_left hA).trans (le_add_of_nonneg_right hsumD))
  have hDK (ij : Fin 3 × Fin 3) : D ij ≤ K := by
    have hle : D ij ≤ ∑ p, D p := Finset.single_le_sum (fun p _ => hD p) (Finset.mem_univ _)
    exact hle.trans (le_add_of_nonneg_left (add_nonneg hA hsumB))
  intro x hx
  refine hasDerivWithinAt_angularHeatAdjusted_eq_sphereLaplacian hf hF hU hK ha hb hx
    (heatSourceDecay_mono h₀ hAK) (fun i j => ?_) (fun i j => ?_)
  · simpa only [scaledAngularWord, inv_one, one_mul] using
      heatSourceDecay_mono (h₁ (i, j)) (hBK (i, j))
  · simpa only [scaledAngularWord, inv_one, one_mul] using
      heatSourceDecay_mono (h₂ (i, j)) (hDK (i, j))

/-- At the paper's scales, the adjusted spherical heat solution has a smooth
ambient inverse trace at the base time and satisfies the actual forced heat
equation. The initial trace discrepancy and its value at time one obey the
same power bound, with the latter using a bound on the time derivatives
of just the nine longer words. -/
theorem exists_angularHeatAdjusted_trace_at_one :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε J r : ℝ}, 0 < ε → ε ≤ 1 →
      let D := ε ^ (-1 / 256 : ℝ)
      let D₁ := ε ^ (-1 / 128 : ℝ)
      let a := 1 - ε ^ (1 / 8 : ℝ)
      120 * D ≤ D₁ → D₁ ≤ J →
      ∀ {n : ℕ}, 0 < n → ∀ {p : Fin n → UnitSphere} {S : Fin n → Finset UnitSphere},
        AngularPacketGeometry (D / J) r p S →
        ∀ {f : ℝ → Space → ℝ} {F : Space → ℝ},
          ContDiff ℝ ∞ (uncurry f) → ContDiff ℝ ∞ F → HasScaledSphereSourceDecay J a 1 f →
          (∀ i, (∫ z in angularCell p i, F (z : Space) ∂sphereProb) = 0) →
          ∃ Uₐ : Space → ℝ, ContDiff ℝ ∞ Uₐ ∧
            (∀ y : UnitSphere, Uₐ (y : Space) = angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a f a y) ∧
            let H := angularHeatAdjusted J D₁ a f F Uₐ
            (∀ x ≥ a, ∀ y : UnitSphere,
              HasDerivWithinAt (fun t => H t y)
                (f x (y : Space) + (1 / (2 * J)) ^ 2 * sphereLaplacian (H x) y) (Ici a) x) ∧
            (∀ x ≥ a, HasScaledSphereWordRotation J (H x)) ∧
            ∀ (w : List (Fin 3 × Fin 3)) {M : ℝ}, 0 ≤ M →
              (∀ z : UnitSphere, |F (z : Space)| ≤ M) →
              (∀ z : UnitSphere, |scaledSphereWord J w.tail (fun y => F (y : Space)) z| ≤ M) →
              (∀ z : UnitSphere, |scaledSphereWord J w
                (angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a f a) z| ≤ M) →
              ∀ y : UnitSphere,
                let E := fun t => scaledSphereWord J w
                  (fun z => F (z : Space) - (J ^ 2)⁻¹ * sphereLaplacian (H t) z) y
                |E a| ≤ C * M * ε ^ (1 / 256 : ℝ) ∧
                ∀ {d : (Fin 3 × Fin 3) → ℝ → ℝ},
                  (∀ ij t, t ∈ Icc a 1 →
                    HasDerivWithinAt (fun s => scaledSphereWord J (w ++ [ij, ij]) (H s) y)
                      (d ij t) (Icc a 1) t) →
                  (∀ ij t, t ∈ Icc a 1 → |d ij t| ≤ M) →
                  |E 1| ≤ C * M * ε ^ (1 / 256 : ℝ) := by
  obtain ⟨C, hC, hinitial⟩ := exists_contDiff_angularHeatAdjustedTrace_initial_error
  refine ⟨2 * C + 9 / 2, by positivity, ?_⟩
  intro ε J r hε hε₁ D D₁ a hD₁ hJ n hn p S hgeom f F hf hF hsrc hmean
  obtain ⟨hD, _, ha, ha₁, hb⟩ := trace_scales_bounds hε hε₁
  have hD' : 1 ≤ D := hD
  have hD₁pos : 0 < D₁ := by linarith only [hD', hD₁]
  have hJpos := hD₁pos.trans_le hJ
  have hdec := hsrc.exists_heatSourceDecay hf hJpos ha zero_lt_one hb
  have hdec₁ := hsrc.exists_heatSourceDecay_one hf hJpos ha zero_lt_one hb
  obtain ⟨L, hL, hlo, hhi⟩ := exists_physical_zonal_low_mode_cutoff hD₁pos hJ
  obtain ⟨U, hU, hext, _, hinit⟩ := hinitial hD hD₁ hJ hn hgeom hL hlo hhi ha hf hF hdec₁ hmean
  refine ⟨U, hU, hext, angularHeatAdjusted_solves_of_word_decay hf hF hU ha hb hdec₁, ?_, ?_⟩
  · intro x hx
    exact hasDerivAt_scaledSphereWord_angularHeatAdjusted_rotPlane hf hF hU hJpos ha hb hx hdec
  intro w M hM hF₀ hFtail hUw y E
  have hE₀ : |E a| ≤ C * M * (D / D₁ + (D₁ ^ 2)⁻¹) := by
    dsimp only [E]
    rw [angularHeatAdjusted_at_base]
    exact hinit w hF₀ hFtail hUw y
  obtain ⟨hratio, hinv, hlength⟩ := trace_error_scales hε
  change D / D₁ = ε ^ (1 / 256 : ℝ) at hratio
  change (D₁ ^ 2)⁻¹ = ε ^ (1 / 64 : ℝ) at hinv
  change 1 - a = ε ^ (1 / 8 : ℝ) at hlength
  have hinv' : (D₁ ^ 2)⁻¹ ≤ ε ^ (1 / 256 : ℝ) := by
    rw [hinv]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
  have hlength' : 1 - a ≤ ε ^ (1 / 256 : ℝ) := by
    rw [hlength]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
  have hE₀' : |E a| ≤ (2 * C) * M * ε ^ (1 / 256 : ℝ) := by
    calc
      _ ≤ _ := hE₀
      _ ≤ C * M * (ε ^ (1 / 256 : ℝ) + ε ^ (1 / 256 : ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add hratio.le hinv') (mul_nonneg hC.le hM)
      _ = _ := by ring
  refine ⟨hE₀'.trans (by
    gcongr
    linarith), ?_⟩
  intro d htime hd
  have hrot (x : ℝ) (hx : x ∈ Icc a 1) :
      HasScaledSphereWordRotation J (angularHeatAdjusted J D₁ a f F U x) :=
    hasDerivAt_scaledSphereWord_angularHeatAdjusted_rotPlane hf hF hU hJpos ha hb hx.1 hdec
  have hmove : |E 1 - E a| ≤ (9 / 2 : ℝ) * M * (1 - a) :=
    abs_sub_scaledSphereWord_trace_discrepancy_le hF ha₁ hrot w y htime hd
  calc
    |E 1| ≤ |E 1 - E a| + |E a| := by simpa only [sub_zero] using abs_sub_le (E 1) (E a) 0
    _ ≤ (9 / 2 : ℝ) * M * (1 - a) + (2 * C) * M * ε ^ (1 / 256 : ℝ) := add_le_add hmove hE₀'
    _ ≤ (9 / 2 : ℝ) * M * ε ^ (1 / 256 : ℝ) + (2 * C) * M * ε ^ (1 / 256 : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_left hlength' (by positivity : 0 ≤ (9 / 2 : ℝ) * M)) le_rfl
    _ = _ := by ring

end NLW
