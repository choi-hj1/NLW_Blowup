module

public import NLW.Acoustic.SeedStageCore
public import NLW.Acoustic.SeedTaperActual
import all NLW.Angular.RoundSlowSelectedTrace
import NLW.Angular.AdjustedEquation
import NLW.Acoustic.OuterSlowGlue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The first slow coefficient between the packets

Section 3.3, (3.26), Section 3.4, (3.29) and Lemma 4.7(i). Away from the packets the source of the
first heat equation vanishes at `κ = 1` and the function `F` of Lemma 3.7 is the constant `-2 A_*`
with `A_* = aStar / (Λ² N)`. So the Laplacian and the radial derivative of the first slow
coefficient at `κ = 1` are constant up to `O(ε ^ (1 / 256))` in all fixed words. The constants of
the bounds are recorded in a structure. For the histories of all lengths with common first
coefficients they do not depend on the length.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Word" => List (Fin 3 × Fin 3)

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}

/-- Bounds for the first slow coefficient at `κ = 1` on the whole sphere, with constants `C j` for
the words of at most `j` rotations: the heat trace (3.26), and the size `d₁⁴` of the coefficient. -/
structure SeedTaperHistory.OuterSlowStartHeat (H : SeedTaperHistory hN hΛ aStar d r) (C : ℕ → ℝ) : Prop where
  trace : ∀ (j : ℕ) (u : H.Index) (w : Word), w.length ≤ j → ∀ y : UnitSphere,
    |scaledSphereWord u.radius w (fun z : UnitSphere ↦ (H.packet u).correction z - (u.radius ^ 2)⁻¹ *
      sphereLaplacian (fun x : UnitSphere ↦ (H.heat u).value (1, x)) z) y| ≤ C j * u.eps ^ (1 / 256 : ℝ)
  size : ∀ (j : ℕ) (u : H.Index) (w : Word), w.length ≤ j → ∀ y : UnitSphere,
    |scaledSphereWord u.radius w (fun x : UnitSphere ↦ (H.heat u).value (1, x)) y| ≤ C j * u.lossScale ^ 2

/-- One sequence of constants for the histories of all lengths and all smaller ranges of `ε`. -/
theorem SeedStageHistories.exists_outerSlowStart_heat (E : SeedStageHistories hN hΛ aStar d) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧ ∀ (r : ℕ) (η : ℝ) (hη : 0 < η), ((E.level r).shrink η hη).OuterSlowStartHeat C := by
  choose C₁ hC₁ h₁ using E.toSeedTaperHistory.heat_trace
  choose C₂ hC₂ h₂ using fun j ↦ E.toSeedTaperHistory.weighted j 0 0 0
  refine ⟨fun j ↦ C₁ j + C₂ j, fun j ↦ add_nonneg (hC₁ j) (hC₂ j), fun r η hη ↦ ⟨fun j u w hw y ↦ ?_, fun j u w hw y ↦ ?_⟩⟩
  · have h₃ := h₁ j (u.embed (min_le_left _ _)) w hw y
    refine le_trans h₃ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hC₂ j)) (Real.rpow_nonneg u.eps_pos.le _))
  · let v := u.embed (min_le_left (E.level r).bound η)
    have hstart : v.start ≤ 1 := (E.start_mem v).2.le
    have h₃ := (h₂ j).2 0 le_rfl v 0 le_rfl 0 w (by omega) 1 hstart y
    have h₄ : (E.toSeedTaperHistory.stage v 0).slow () 0 = E.toSeedTaperHistory.heat v :=
      E.toSeedTaperHistory.slow_zero v 0 le_rfl
    simp only [iteratedDerivWithin_zero, h₄, pow_zero, div_one, mul_zero, zero_add] at h₃
    exact le_trans h₃ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hC₁ j)) (sq_nonneg _))

namespace SeedTaperHistory

variable {H : SeedTaperHistory hN hΛ aStar d r} {C : ℕ → ℝ}

theorem outerSlowStart_contDiff_heat (H : SeedTaperHistory hN hΛ aStar d r) (u : H.Index) :
    ContDiff ℝ ∞ (fun x : Space ↦ (H.heat u).value (1, x)) := contDiff_background_slice (H.start_mem u).2 _

theorem outerSlowStart_contDiff_rate (H : SeedTaperHistory hN hΛ aStar d r) (u : H.Index) :
    ContDiff ℝ ∞ (fun x : Space ↦ fderiv ℝ (H.heat u).value (1, x) (1, 0)) :=
  contDiff_background_velocity (H.start_mem u).2 _

private theorem away_nhds (u : H.Index) {y : UnitSphere}
    (hy : ∀ i q, q ∈ (H.packet u).packets i → (d / u.radius) / 10 < dist y q) :
    ∀ᶠ z : UnitSphere in 𝓝 y, ∀ i q, q ∈ (H.packet u).packets i → (d / u.radius) / 10 < dist z q := by
  apply Filter.eventually_all.mpr
  intro i
  apply (Filter.eventually_all_finset ((H.packet u).packets i)).mpr
  intro q hq
  exact (isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds (hy i q hq)

/-- Lemma 4.7(i): at the directions with chord distance more than `d / 10` from all packets, on the
sphere of radius `u.radius`, the words of the Laplacian and of the radial derivative of the first
slow coefficient at `κ = 1` minus constants are at most `C j ε ^ (1 / 256)`. The constant is `A_* =
aStar / (Λ² N)`. -/
theorem OuterSlowStartHeat.away (h : H.OuterSlowStartHeat C) (u : H.Index) {y : UnitSphere}
    (hy : ∀ i q, q ∈ (H.packet u).packets i → (d / u.radius) / 10 < dist y q) {j : ℕ} {w : Word} (hw : w.length ≤ j) :
    |scaledAngularWord u.radius w (fun x ↦ -(u.radius ^ 2)⁻¹ *
        sphericalLaplaceAt (fun z ↦ (H.heat u).value (1, z)) x / 2 - aStar / ((Λ : ℝ) ^ 2 * N)) y| ≤
          C j * u.eps ^ (1 / 256 : ℝ) ∧
      |scaledAngularWord u.radius w (fun x ↦ 2 * fderiv ℝ (H.heat u).value (1, x) (1, 0) +
        aStar / ((Λ : ℝ) ^ 2 * N)) y| ≤ C j * u.eps ^ (1 / 256 : ℝ) := by
  set A := aStar / ((Λ : ℝ) ^ 2 * N)
  have hs := H.outerSlowStart_contDiff_heat u
  have hD : 1 ≤ u.packetScale := le_trans (by norm_num) (H.scales u).twenty_le
  let Q (x : Space) := -(u.radius ^ 2)⁻¹ * sphericalLaplaceAt (fun z ↦ (H.heat u).value (1, z)) x / 2 - A
  let V (x : Space) := 2 * fderiv ℝ (H.heat u).value (1, x) (1, 0) + A
  have hQ : ContDiff ℝ ∞ Q := ((contDiff_const.mul (contDiff_sphericalLaplaceAt hs)).div_const 2).sub contDiff_const
  have hV : ContDiff ℝ ∞ V := (contDiff_const.mul (H.outerSlowStart_contDiff_rate u)).add contDiff_const
  let g : UnitSphere → ℝ := fun z ↦ (H.packet u).correction z - (u.radius ^ 2)⁻¹ *
    sphereLaplacian (fun x : UnitSphere ↦ (H.heat u).value (1, x)) z
  have hQg : (fun z : UnitSphere ↦ Q z) =ᶠ[𝓝 y] fun z ↦ (1 / 2 : ℝ) * g z := by
    filter_upwards [away_nhds u hy] with z hz
    have h₁ := ((H.packet u).outside_packets z fun i q hq ↦ (hz i q hq).le).1
    change _ = (1 / 2 : ℝ) * ((H.packet u).correction z - _)
    rw [h₁, sphereLaplacian_restrict hs z]
    simp only [Q, A]
    ring
  have hVg : (fun z : UnitSphere ↦ V z) =ᶠ[𝓝 y] fun z ↦ (-1 / 2 : ℝ) * g z := by
    filter_upwards [away_nhds u hy] with z hz
    have h₁ := ((H.packet u).outside_packets z fun i q hq ↦ (hz i q hq).le).1
    have h₂ := background_heat_velocity_eq (H.packet u) hD (H.start_mem u).2 (H.heat u) (H.first_heat u hD) z
      fun i q hq ↦ (hz i q hq).le
    change 2 * fderiv ℝ (H.heat u).value (1, (z : Space)) (1, 0) + A = (-1 / 2 : ℝ) * ((H.packet u).correction z - _)
    rw [h₂, h₁, sphereLaplacian_restrict hs z]
    simp only [A]
    ring
  have key {F : Space → ℝ} (hF : ContDiff ℝ ∞ F) {c : ℝ} (hc : |c| ≤ 1)
      (he : (fun z : UnitSphere ↦ F z) =ᶠ[𝓝 y] fun z ↦ c * g z) :
      |scaledAngularWord u.radius w F y| ≤ C j * u.eps ^ (1 / 256 : ℝ) := by
    rw [← congrFun (scaledSphereWord_restrict u.radius w hF) y, (scaledSphereWord_congr_nhds he u.radius w).self_of_nhds,
      scaledSphereWord_const_mul, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans (h.trace j u w hw y)
  exact ⟨key hQ (by norm_num [abs_of_pos]) hQg, key hV (by norm_num [abs_div]) hVg⟩

end SeedTaperHistory

end NLW
