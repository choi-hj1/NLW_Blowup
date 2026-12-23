module

public import NLW.Angular.EnvelopeTheorem
public import NLW.Angular.HeatTraceTheorem

import NLW.Angular.EnvelopeWords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Angular packets with an adjusted heat trace

The balanced packet and its envelope are chosen independently of the heat
source. Finite angular word bounds for the source then control the endpoint
trace error on the same packet.
-/

public section

open Function MeasureTheory Set
open scoped ContDiff

namespace NLW

/-- For physical packet spacing `d` between one and `D`, a single packet at
unit-sphere radii `D / J` and `d / J` gives a cell-balanced correction and a
pointwise negative damping bound. The envelope and normalized correction
have uniform angular word bounds of every order. For each smooth source
rapidly decreasing on scale one, the adjusted heat solution for that same
correction satisfies the equation and has trace error at both endpoints
bounded by `C n * (1 + M) * ε ^ (1 / 256 : ℝ)` through order `n`, using
only the order-`n + 4` source bound with constant `M`. -/
theorem exists_angular_packet_heat_trace :
    ∃ (aStar : ℝ) (B C : ℕ → ℝ), 0 < aStar ∧ aStar ≤ 1 ∧
      (∀ n, 0 ≤ B n) ∧ (∀ n, 0 < C n) ∧
      ∀ {ε J d : ℝ} {N : ℕ} {Λ : ℝ}, 0 < ε → ε ≤ 1 → 1 ≤ d → 1 ≤ N → 4 ≤ Λ →
        let D := ε ^ (-1 / 256 : ℝ)
        let D₁ := ε ^ (-1 / 128 : ℝ)
        let a := 1 - ε ^ (1 / 8 : ℝ)
        let r := d / J
        let scale := Λ ^ 2 * (N : ℝ)
        let Astar := aStar / scale
        let ℓ := (aStar / 16) / scale
        d ≤ D → 120 * D ≤ D₁ → D₁ ≤ J →
        0 < ℓ ∧ 2 * ℓ < Astar ∧
        ∃ k : ℕ, 0 < k ∧
          ∃ (p : Fin k → UnitSphere) (S : Fin k → Finset UnitSphere),
            AngularPacketGeometry (D / J) r p S ∧
            ∃ lam F : Space → ℝ, ContDiff ℝ ∞ lam ∧ ContDiff ℝ ∞ F ∧
              (∀ x, lam x ∈ Icc 0 1) ∧
              (∀ x, (∀ i, ∀ q ∈ S i, r / 10 ≤ dist x (q : Space)) →
                lam x = 0 ∧ F x = -2 * Astar) ∧
              (∀ i, ∀ q ∈ S i, ∀ x, dist x (q : Space) ≤ r / 20 → lam x = 1) ∧
              (∀ i, (∫ y : UnitSphere in angularCell p i, F (y : Space) ∂sphereProb) = 0) ∧
              (∀ y : UnitSphere, 2 * ℓ + angularEnvelopeFunctional N Λ (lam (y : Space)) +
                F (y : Space) / 2 ≤ -(3 * aStar / 4) / scale) ∧
              (∀ (n : ℕ) (w : List (Fin 3 × Fin 3)), w.length ≤ n → ∀ y : UnitSphere,
                |scaledSphereWord J w (fun z => lam (z : Space)) y| ≤ B n ∧
                |scaledSphereWord J w (fun z => scale * F (z : Space)) y| ≤ B n ∧
                |scaledSphereWord J w (fun z => F (z : Space)) y| ≤ B n) ∧
              ∀ {f : ℝ → Space → ℝ},
                ContDiff ℝ ∞ (uncurry f) → HasScaledSphereSourceDecay J a 1 f →
                ∃ Uₐ : Space → ℝ, ContDiff ℝ ∞ Uₐ ∧
                  (∀ y : UnitSphere, Uₐ (y : Space) =
                    angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a f a y) ∧
                  let H := angularHeatAdjusted J D₁ a f F Uₐ
                  (∀ t ≥ a, ∀ y : UnitSphere,
                    HasDerivWithinAt (fun s => H s y)
                      (f t (y : Space) + (1 / (2 * J)) ^ 2 * sphereLaplacian (H t) y)
                      (Ici a) t) ∧
                  (∀ t ≥ a, HasScaledSphereWordRotation J (H t)) ∧
                  ∀ (n : ℕ) {M : ℝ}, 0 ≤ M →
                    (∀ v : List (Fin 3 × Fin 3), v.length ≤ n + 4 → ∀ t ≥ a, ∀ z : UnitSphere,
                      |scaledSphereWord J v (fun y => f t (y : Space)) z| ≤ M * ((1 + t) ^ 2)⁻¹) →
                    ∀ (w : List (Fin 3 × Fin 3)), w.length ≤ n → ∀ y : UnitSphere,
                      let E := fun t => scaledSphereWord J w
                        (fun z => F (z : Space) - (J ^ 2)⁻¹ * sphereLaplacian (H t) z) y
                      |E a| ≤ C n * (1 + M) * ε ^ (1 / 256 : ℝ) ∧
                      |E 1| ≤ C n * (1 + M) * ε ^ (1 / 256 : ℝ) := by
  obtain ⟨aStar, A, haStar, haStar₁, _, henvelope⟩ := exists_angular_envelope
  choose B hB hword using fun n => exists_bound_scaledSphereWord_of_iteratedFDeriv A n
  obtain ⟨K, hK, hheat⟩ := exists_angularHeatAdjusted_trace_bound
  refine ⟨aStar, B, fun n => K * (1 + B (n + 2)), haStar, haStar₁, hB,
    fun n => mul_pos hK (add_pos_of_pos_of_nonneg zero_lt_one (hB (n + 2))), ?_⟩
  intro ε J d N Λ hε hε₁ hd hN hΛ D D₁ a r scale Astar ℓ hdD hDD₁ hD₁J
  obtain ⟨hD, hDleD₁, _, _, _⟩ := trace_scales_bounds hε hε₁
  have hJ : 1 ≤ J := hD.trans (hDleD₁.trans hD₁J)
  have hJpos : 0 < J := zero_lt_one.trans_le hJ
  have hr : 0 < r := div_pos (zero_lt_one.trans_le hd) hJpos
  have hrD : r ≤ D / J := div_le_div_of_nonneg_right hdD hJpos.le
  have hscale : 1 ≤ scale := by
    have hΛ₁ : 1 ≤ Λ := (by norm_num : (1 : ℝ) ≤ 4).trans hΛ
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hΛ₁) (Nat.one_le_cast.mpr hN)
  obtain ⟨hℓ, hAstar, k, hk, p, S, hgeom, lam, F, hlam, hF, hIcc, hfar, hnear,
    hmean, hsign, hderiv⟩ := henvelope hN hΛ hr hrD
  have hwords (n : ℕ) (w : List (Fin 3 × Fin 3)) (hw : w.length ≤ n) (y : UnitSphere) :
      |scaledSphereWord J w (fun z => lam (z : Space)) y| ≤ B n ∧
      |scaledSphereWord J w (fun z => scale * F (z : Space)) y| ≤ B n ∧
      |scaledSphereWord J w (fun z => F (z : Space)) y| ≤ B n := by
    have hlamBound := hword n hJ hd hlam (fun m _ z => (hderiv m (z : Space)).1) w hw y
    have hscaled := hword n hJ hd (contDiff_const.mul hF)
      (fun m _ z => (hderiv m (z : Space)).2) w hw y
    have hraw := hscaled
    rw [scaledSphereWord_const_mul, abs_mul, abs_of_nonneg (zero_le_one.trans hscale)] at hraw
    exact ⟨hlamBound, hscaled, (le_mul_of_one_le_left (abs_nonneg _) hscale).trans hraw⟩
  refine ⟨hℓ, hAstar, k, hk, p, S, hgeom, lam, F, hlam, hF, hIcc, hfar, hnear,
    hmean, hsign, hwords, ?_⟩
  intro f hf hdec
  obtain ⟨Uₐ, hUₐ, hinit, hsolve, hrot, htrace⟩ :=
    hheat (ε := ε) hε hε₁ hDD₁ hD₁J hk hgeom hf hF hdec hmean
  refine ⟨Uₐ, hUₐ, hinit, hsolve, hrot, ?_⟩
  intro n M hM hsource w hw y E
  have hBₙ := hB (n + 2)
  have htarget (v : List (Fin 3 × Fin 3)) (hv : v.length ≤ w.length + 2) (z : UnitSphere) :
      |scaledSphereWord J v (fun x => F (x : Space)) z| ≤ B (n + 2) + M :=
    ((hwords (n + 2) v (hv.trans (Nat.add_le_add_right hw 2)) z).2.2).trans
      (le_add_of_nonneg_right hM)
  have hsource' (v : List (Fin 3 × Fin 3)) (hv : v.length ≤ w.length + 4)
      (t : ℝ) (ht : a ≤ t) (z : UnitSphere) :
      |scaledSphereWord J v (fun x => f t (x : Space)) z| ≤
        (B (n + 2) + M) * ((1 + t) ^ 2)⁻¹ :=
    (hsource v (hv.trans (Nat.add_le_add_right hw 4)) t ht z).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hBₙ) (inv_nonneg.mpr (sq_nonneg _)))
  obtain ⟨hleft, hright⟩ := htrace w (add_nonneg hBₙ hM) htarget hsource' y
  have hsum : B (n + 2) + M ≤ (1 + B (n + 2)) * (1 + M) := by
    nlinarith only [mul_nonneg hBₙ hM]
  have herr := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hK.le)
    (Real.rpow_nonneg hε.le (1 / 256))
  rw [← mul_assoc K (1 + B (n + 2)) (1 + M)] at herr
  exact ⟨hleft.trans herr, hright.trans herr⟩

end NLW
