module

public import NLW.Angular.InwardSequence

import NLW.Angular.InwardUniformHeat
import Mathlib.Tactic.Positivity

/-! # Uniform higher inward heat steps at varying starts

Each start carries its own singleton packet sequence. Bounds on the preceding
fast and slow coefficients control the actual next slow coefficient uniformly.
-/

public section

open Set
open scoped ContDiff

namespace NLW
namespace InwardSequenceStage

open SlowProfile

/-- Common scale-one fast bounds and spherical slow bounds at stage `r` give
common spherical bounds at stage `r + 1` and common chart bounds for its new
slow coefficient. The heat inverse uses the actual start of each singleton
packet, including in the time derivatives at the lower endpoint. -/
theorem exists_uniform_slow_jets_next_of_varying_starts
    {ι : Type*} {a J D D₁ d : ι → ℝ} {aStar : ℝ} {N Λ r : ℕ}
    {hN₀ : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ}
    (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
    (ha : ∀ u, 0 ≤ a u) (hD : ∀ u, 1 ≤ D u) (hJ : ∀ u, 12 * D u ≤ J u)
    (hD₁ : ∀ u, 1 ≤ D₁ u)
    {S T : ∀ u, InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count)}
    (step : ∀ u, Step (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN₀ hΛ c ℓ (r + 3) (S u) (T u))
    (hfast : ∀ n b, ∃ C ≥ (0 : ℝ), ∀ u k m, m ≤ r + 2 →
      ∀ l ≤ n, ∀ q ≤ 1, ∀ z : profileDomain (a u),
        ((S u).fast () k m).jetSeminorm l q z ≤ C * D₁ u ^ (8 * m) / (1 + z.val.1) ^ b)
    (hslow : ∀ n b, ∃ C ≥ (0 : ℝ), ∀ u m, m ≤ r →
      ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n → ∀ t ≥ a u, ∀ y : UnitSphere,
        |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin l
          (fun s ↦ ((S u).slow () m).value (s, x)) (Ici (a u)) t) y| ≤
          C * D₁ u ^ (8 * m + 2) / (1 + t / D₁ u ^ 2) ^ b) :
    (∀ n b, ∃ C ≥ (0 : ℝ), ∀ u m, m ≤ r + 1 →
      ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n → ∀ t ≥ a u, ∀ y : UnitSphere,
        |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin l
          (fun s ↦ ((T u).slow () m).value (s, x)) (Ici (a u)) t) y| ≤
          C * D₁ u ^ (8 * m + 2) / (1 + t / D₁ u ^ 2) ^ b) ∧
    (∀ n q b, ∃ C ≥ (0 : ℝ), ∀ u k (z : profileDomain (a u)),
      (((T u).slow () (r + 1)).chart ((P u).centers k) (P u).chart_pos
        (P u).chart_lt (P u).chart_inside).jetSeminorm n q z ≤
        C * D₁ u ^ (8 * (r + 1) + 2) / (1 + z.val.1 / D₁ u ^ 2) ^ b) := by
  classical
  let A := incidentLabels hN₀ hΛ
  choose CF hCF hF using hfast
  choose CH hCH hH using hslow
  obtain ⟨M, Q, hM, hQ, hHeat⟩ :=
    exists_uniform_inward_residual_heat_step_of_packet_geometry (r + 3) A.d (by omega)
      c ℓ CF CH hCF hCH
  have hsolve (u : ι) :=
    (hHeat (ha u) (hD u) (hJ u) (hD₁ u) A.P Λ (P u).centers (P u).packets
      (P u).geometry ((S u).fast ()) (fun m ↦ ((S u).slow () m).value)
      (fun m ↦ ((S u).slow () m).smooth)
      (fun n b k m hm l hl q hq z ↦ hF n b u k m (by omega) l hl q hq z)
      (fun n b m hm ↦ hH n b u m (by omega))).2
  have hdegree : r + 3 - 2 = r + 1 := by omega
  choose G hG hmatch hjets hchart using hsolve
  have heq (u : ι) (t : ℝ) (ht : a u ≤ t) (y : UnitSphere) :
      ((T u).slow () (r + 1)).value (t, y) = G u (t, y) := by
    have hstep := ((step u).heat () t ht y).1
    rw [hdegree] at hstep
    exact hstep.trans (hmatch u t ht y).symm
  refine ⟨?_, ?_⟩
  · intro n b
    refine ⟨CH n b + M n b, add_nonneg (hCH n b) (hM n b), ?_⟩
    intro u m hm l w hl t ht y
    have ht₀ := (ha u).trans ht
    have hscale := zero_le_one.trans (hD₁ u)
    have enlarge {C : ℝ} (hC : C ≤ CH n b + M n b) :
        C * D₁ u ^ (8 * m + 2) / (1 + t / D₁ u ^ 2) ^ b ≤
          (CH n b + M n b) * D₁ u ^ (8 * m + 2) / (1 + t / D₁ u ^ 2) ^ b :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC (pow_nonneg hscale _)) (by positivity)
    by_cases hm₀ : m ≤ r
    · have hold := (step u).slow_eq () m (by omega)
      rw [hold]
      exact (hH n b u m hm₀ l w hl t ht y).trans (enlarge (le_add_of_nonneg_right (hM n b)))
    · have hm₁ : m = r + 1 := by omega
      subst m
      have htime :
          (fun x : UnitSphere ↦ iteratedDerivWithin l
            (fun s ↦ ((T u).slow () (r + 1)).value (s, x)) (Ici (a u)) t) =
          fun x : UnitSphere ↦ iteratedDerivWithin l (fun s ↦ G u (s, x)) (Ici (a u)) t :=
        funext fun x ↦ iteratedDerivWithin_congr (fun s hs ↦ heq u s hs x) ht
      rw [htime]
      have hnew := hjets u n b l w hl t ht y
      rw [hdegree] at hnew
      exact hnew.trans (enlarge (le_add_of_nonneg_left (hCH n b)))
  · intro n q b
    refine ⟨Q n b, hQ n b, fun u k z ↦ ?_⟩
    unfold InwardSmoothBackground.chart
    rw [inwardBackgroundProfile_congr_sphere ((P u).centers k) (P u).chart_pos
      (P u).chart_lt (P u).chart_inside ((T u).slow () (r + 1)).smooth (hG u) (heq u),
      inwardBackgroundProfile_eq_zeroMode]
    have hnew := hchart u n b q ((P u).centers k) z
    rwa [hdegree] at hnew

end InwardSequenceStage
end NLW
