module

public import NLW.Scalar.WindowMatrixError
public import NLW.Scalar.WindowMatrixMeasurable

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Window matrix error from physical symbol derivatives

The Fourier amplitudes used by the window comparison are the entrywise spatial
Fourier transforms of the compact part of the symbol. The spatially constant
part contributes separately through the zero shift atom.
-/

public section

namespace NLW

open Filter MeasureTheory Set WithLp
open scoped ContDiff ComplexConjugate FourierTransform

local notation "V" => (volume : Measure Space)
local notation "L²" => Lp ℂ 2 V
local notation "PairL²" => PiLp 2 (fun _ : Fin 2 ↦ L²)
local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ

/-- All four Fourier entries and their first two center derivatives have a
common continuous envelope proportional to the inverse eighth power of the
Japanese bracket. Its mass with weight `2 + ‖l‖ ^ 2` is linear in the bound on
the physical spatial and mixed derivatives. -/
theorem exists_window_matrix_taylor_envelope {K : Set Space} (hK : IsCompact K) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ {a : Space → Space → Mat₂} {L : ℝ}, 0 ≤ L →
      (∀ i j, ContDiff ℝ ∞ (fun t : Space × Space ↦ a t.1 t.2 i j)) →
      (∀ z i j, tsupport (fun x ↦ a x z i j) ⊆ K) →
      (∀ n ≤ 8, ∀ x z i j, ‖iteratedFDeriv ℝ n (fun y ↦ a y z i j) x‖ ≤ L) →
      (∀ n ≤ 8, ∀ x z i j,
        ‖iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ (fun w ↦ a y w i j) z) x‖ ≤ L) →
      (∀ n ≤ 8, ∀ x z i j,
        ‖iteratedFDeriv ℝ n
          (fun y ↦ fderiv ℝ (fderiv ℝ (fun w ↦ a y w i j)) z) x‖ ≤ L) →
      ∃ A : Space → ℝ, (∀ l, A l = C * L * japaneseBracket l ^ (-8 : ℤ)) ∧
        Continuous A ∧ (∀ l, 0 ≤ A l) ∧
        (∀ i j l z, ‖windowMatrixSpatialFourier a z i j l‖ ≤ A l ∧
          ‖fderiv ℝ (fun w ↦ windowMatrixSpatialFourier a w i j l) z‖ ≤ A l ∧
          ‖fderiv ℝ (fderiv ℝ (fun w ↦ windowMatrixSpatialFourier a w i j l)) z‖ ≤ A l) ∧
        Integrable A ∧ Integrable (fun l ↦ ‖l‖ ^ 2 * A l) ∧
        Integrable (fun l ↦ (1 + ‖l‖ ^ 2) * A l + A l) ∧
        (∫ l, (1 + ‖l‖ ^ 2) * A l + A l) ≤ D * L := by
  obtain ⟨C, D, hC, hD, henv⟩ := exists_window_spatial_fourier_envelopes hK
  refine ⟨C, D, hC, hD, ?_⟩
  intro a L hL ha hs h₀ h₁ h₂
  have hentry (i j : Fin 2) :=
    henv (q := fun y z ↦ a y z i j) hL (ha i j) (fun z ↦ hs z i j)
      (fun n hn x z ↦ h₀ n hn x z i j)
      (fun n hn x z ↦ h₁ n hn x z i j)
      (fun n hn x z ↦ h₂ n hn x z i j)
  obtain ⟨A, B, heq, hc, _, hpos, _, hAi, hA₂, _, hAW, hmass⟩ := hentry 0 0
  have hBA : B = A := funext fun l ↦ (heq l).2
  rw [hBA] at hAW hmass
  refine ⟨A, fun l ↦ (heq l).1, hc, fun l ↦ (hpos l).1, ?_, hAi, hA₂, hAW, hmass⟩
  intro i j l z
  obtain ⟨A', B', heq', _, _, _, hb, _, _, _, _, _⟩ := hentry i j
  have ha' : A' l = A l := (heq' l).1.trans (heq l).1.symm
  have hb' : B' l = A l := (heq' l).2.trans ha'
  simpa only [windowMatrixSpatialFourier, ha', hb'] using hb l z

/-- A common compact spatial support and uniform bounds through eight spatial
and two center derivatives give an `O(H * L)` Weyl versus compression pairing
error. The same `L` bounds the value and second derivative of the spatially
constant matrix. With `D` from `exists_window_matrix_taylor_envelope`, the
coefficient is `4 * ((1 + windowWeylErrorConstant) * D + 1)`. The Fourier output
rows belong to L² and the pairing densities to L¹. -/
theorem exists_window_matrix_pairing_error_of_contDiff {K : Set Space} (hK : IsCompact K) :
    ∃ C_K : ℝ, 0 ≤ C_K ∧
      ∀ {a : Space → Space → Mat₂} {p : Space → Mat₂} {H L : ℝ}, 0 < H → 0 ≤ L →
      (∀ i j, ContDiff ℝ ∞ (fun t : Space × Space ↦ a t.1 t.2 i j)) →
      (∀ z i j, tsupport (fun x ↦ a x z i j) ⊆ K) →
      (∀ n ≤ 8, ∀ x z i j, ‖iteratedFDeriv ℝ n (fun y ↦ a y z i j) x‖ ≤ L) →
      (∀ n ≤ 8, ∀ x z i j,
        ‖iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ (fun w ↦ a y w i j) z) x‖ ≤ L) →
      (∀ n ≤ 8, ∀ x z i j,
        ‖iteratedFDeriv ℝ n
          (fun y ↦ fderiv ℝ (fderiv ℝ (fun w ↦ a y w i j)) z) x‖ ≤ L) →
      (∀ i j, ContDiff ℝ 2 (fun z ↦ p z i j)) →
      (∀ z i j, ‖p z i j‖ ≤ L) →
      (∀ z i j, ‖fderiv ℝ (fderiv ℝ (fun w ↦ p w i j)) z‖ ≤ L) →
      ∀ u v : PairL²,
        let q := fun i j l z ↦ windowMatrixSpatialFourier a z i j l
        (∀ i, MemLp (windowMatrixWeylFourierRow q p H u i) 2 V ∧
          MemLp (windowMatrixCompressionFourierRow q p H u i) 2 V ∧
          Integrable (fun ξ ↦ conj ((𝓕 (v i) : L²) ξ) * windowMatrixWeylFourierRow q p H u i ξ) V ∧
          Integrable (fun ξ ↦
            conj ((𝓕 (v i) : L²) ξ) * windowMatrixCompressionFourierRow q p H u i ξ) V) ∧
        ‖windowMatrixWeylPairing q p H u v - windowMatrixCompressionPairing q p H u v‖ ≤
          C_K * H * L * ‖u‖ * ‖v‖ := by
  obtain ⟨_, D, _, hD, henv⟩ := exists_window_matrix_taylor_envelope hK
  have hw : 0 ≤ windowWeylErrorConstant := by unfold windowWeylErrorConstant; positivity
  refine ⟨4 * ((1 + windowWeylErrorConstant) * D + 1), by positivity, ?_⟩
  intro a p H L hH hL ha hs h₀ h₁ h₂ hp hpA hpB u v
  obtain ⟨A, _, _, hA, hb, hi, hi₂, hiW, hm⟩ := henv hL ha hs h₀ h₁ h₂
  let q (i j : Fin 2) (l z : Space) := windowMatrixSpatialFourier a z i j l
  change (∀ i, _ ) ∧
    ‖windowMatrixWeylPairing q p H u v - windowMatrixCompressionPairing q p H u v‖ ≤ _
  have hq (i j : Fin 2) : Measurable (Function.uncurry (q i j)) :=
    (continuous_window_spatial_fourier_of_compact_support
      (a := fun y z ↦ a y z i j) hK (ha i j).continuous
      (fun z ↦ hs z i j)).measurable
  have hdiff (i j : Fin 2) (l z : Space) :=
    window_spatial_fourier_z_derivatives (q := fun y w ↦ a y w i j)
      hK (ha i j) (fun w ↦ hs w i j) l z
  have hreg (i j : Fin 2) :
      ∀ᵐ l ∂V, Differentiable ℝ (q i j l) ∧ Differentiable ℝ (fderiv ℝ (q i j l)) :=
    Eventually.of_forall fun l ↦
      ⟨fun z ↦ (hdiff i j l z).1.differentiableAt, fun z ↦ (hdiff i j l z).2.differentiableAt⟩
  have hp₂ (i j : Fin 2) : Differentiable ℝ (fderiv ℝ (fun z ↦ p z i j)) :=
    ((hp i j).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  obtain ⟨hrows, herr⟩ := norm_windowMatrixWeylPairing_sub_windowMatrixCompressionPairing_le
    (A := fun _ _ ↦ A) (B := fun _ _ ↦ A) (A₀ := fun _ _ ↦ L) (B₀ := fun _ _ ↦ L)
    hH hq hreg (fun i j ↦ Eventually.of_forall fun l z ↦ (hb i j l z).1)
    (fun i j ↦ Eventually.of_forall fun l z ↦ (hb i j l z).2.2)
    (fun _ _ ↦ hi) (fun _ _ ↦ hi₂) (fun _ _ ↦ hi)
    (fun i j ↦ (hp i j).differentiable (by norm_num)) hp₂
    (fun i j z ↦ hpA z i j) (fun i j z ↦ hpB z i j) u v
  refine ⟨hrows, herr.trans ?_⟩
  have hmass :
      windowWeylErrorConstant * (∫ l, ‖l‖ ^ 2 * A l) + (∫ l, A l) ≤
        (1 + windowWeylErrorConstant) * (D * L) := by
    calc
      _ = ∫ l, windowWeylErrorConstant * (‖l‖ ^ 2 * A l) + A l := by
        rw [integral_add (hi₂.const_mul _) hi, integral_const_mul]
      _ ≤ ∫ l, (1 + windowWeylErrorConstant) * ((1 + ‖l‖ ^ 2) * A l + A l) := by
        apply integral_mono ((hi₂.const_mul _).add hi)
        · exact hiW.const_mul _
        · intro l
          change windowWeylErrorConstant * (‖l‖ ^ 2 * A l) + A l ≤
            (1 + windowWeylErrorConstant) * ((1 + ‖l‖ ^ 2) * A l + A l)
          have heq :
              (1 + windowWeylErrorConstant) * ((1 + ‖l‖ ^ 2) * A l + A l) =
                (windowWeylErrorConstant * (‖l‖ ^ 2 * A l) + A l) +
                  (1 + ‖l‖ ^ 2 + 2 * windowWeylErrorConstant) * A l := by ring
          rw [heq]
          exact le_add_of_nonneg_right (mul_nonneg (by positivity) (hA l))
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hm (by positivity)
  have hsum :
      (∑ _i : Fin 2, ∑ _j : Fin 2,
        (windowWeylErrorConstant * (∫ l, ‖l‖ ^ 2 * A l) + (∫ l, A l) + L)) ≤
        4 * ((1 + windowWeylErrorConstant) * (D * L) + L) := by
    calc
      _ ≤ ∑ _i : Fin 2, ∑ _j : Fin 2, ((1 + windowWeylErrorConstant) * (D * L) + L) :=
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ add_le_add_left hmass L
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat]; ring
  calc
    _ ≤ H * (4 * ((1 + windowWeylErrorConstant) * (D * L) + L)) * ‖u‖ * ‖v‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hH.le) (norm_nonneg _))
        (norm_nonneg _)
    _ = _ := by ring

end NLW
