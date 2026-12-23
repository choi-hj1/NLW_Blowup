module

public import NLW.Acoustic.OuterSlowCore
public import NLW.Acoustic.OuterSlowMass
import NLW.Angular.MixedLaplacian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Regular solutions of the slow leading equation

Lemma 4.7 (Section 4.5). `OuterSlowSolution` is the statement that a velocity `V` and a potential
`P`, as functions of the evolution parameter and of the ambient spatial variable, solve the leading
equation on a part of the sphere of radius `J`: `A ∂_s V + Δ_y P / 2 = -2 ℓ ε²`, `∂_s P = -V / 2`,
`A = 1 / V - 1 + s - ε² c₀`, with the prescribed data at the initial time and finite joint
regularity up to both ends of the time interval.
-/

public section

open Filter MeasureTheory Set intervalIntegral
open scoped ContDiff Topology

namespace NLW

local notation "Word" => List (Fin 3 × Fin 3)

/-- A solution of the leading equation on the graph `κ = 1 - s + ε² c₀`, independent of
the torus, on the part `D` of the sphere of radius `J` and for `a ≤ s ≤ b`. The
velocity has `k` joint derivatives and the potential has `k + 1`. -/
structure OuterSlowSolution (ε c₀ ℓ J a b : ℝ) (k : ℕ) (D : Set UnitSphere)
    (Ri Gi : Space → ℝ) (V P : ℝ × Space → ℝ) : Prop where
  velocity_radial : ∀ t x, V (t, (sphereNormalize x : Space)) = V (t, x)
  potential_radial : ∀ t x, P (t, (sphereNormalize x : Space)) = P (t, x)
  velocity_smooth : ContDiffOn ℝ k V (Icc a b ×ˢ outerSlowCone D)
  potential_smooth : ContDiffOn ℝ (k + 1 : ℕ) P (Icc a b ×ˢ outerSlowCone D)
  velocity_initial : ∀ y ∈ D, V (a, (y : Space)) = Ri y
  potential_initial : ∀ y ∈ D, P (a, (y : Space)) = Gi y
  velocity_lower : ∀ t ∈ Icc a b, ∀ y ∈ D, 1 / 2 ≤ V (t, (y : Space))
  mass_lower : ∀ t ∈ Icc a b, ∀ y ∈ D, t / 2 ≤ outgoingSlowA ε c₀ t (V (t, (y : Space)))
  mass_upper : ∀ t ∈ Icc a b, ∀ y ∈ D, outgoingSlowA ε c₀ t (V (t, (y : Space))) ≤ 2 * t
  potential_rate : ∀ t ∈ Icc a b, ∀ y ∈ D,
    HasDerivWithinAt (fun s => P (s, (y : Space))) (-(1 / 2 : ℝ) * V (t, (y : Space))) (Icc a b) t
  equation : ∀ t ∈ Icc a b, ∀ y ∈ D, ∃ q : ℝ,
    HasDerivWithinAt (fun s => V (s, (y : Space))) q (Icc a b) t ∧
    outgoingSlowA ε c₀ t (V (t, (y : Space))) * q +
      (J ^ 2)⁻¹ * sphereLaplacian (fun z => P (t, (z : Space))) y / 2 = -(2 * ε ^ 2 * ℓ)

/-- The estimates of Lemma 4.7 for a solution on `D`, with `L = 1 + log (s / a)` replaced by the
larger `1 + log R₀ + log (s / a)`, and the resulting estimates of the time coefficient `A = 1 / V -
1 + s - ε² c₀`, which are (6.9) (Section 6.3) on the slow disks. The number of derivatives is at
most `n`. -/
structure OuterSlowBounds (ε Γ c₀ C R₀ J a b : ℝ) (n : ℕ) (D : Set UnitSphere)
    (V P : ℝ × Space → ℝ) : Prop where
  velocity_sub_one_le : ∀ t ∈ Icc a b, ∀ y ∈ D,
    |V (t, (y : Space)) - 1| ≤ C * ε ^ 2 * (1 + Real.log R₀ + Real.log (t / a))
  rate : ∀ t ∈ Icc a b, ∀ y ∈ D, ∀ q : ℝ,
    HasDerivWithinAt (fun s => V (s, (y : Space))) q (Icc a b) t →
      Γ / 4 * ε ^ 2 / t ≤ q ∧ q ≤ 9 * Γ / 4 * ε ^ 2 / t
  velocity_word_le : ∀ w : Word, 0 < w.length → w.length ≤ n → ∀ t ∈ Icc a b, ∀ y ∈ D,
    |scaledSphereWord J w (fun z => V (t, (z : Space))) y| ≤ C * ε ^ (2 + (1 / 256 : ℝ) / 2)
  potential_word_le : ∀ w : Word, 0 < w.length → w.length ≤ n → ∀ t ∈ Icc a b, ∀ y ∈ D,
    |scaledSphereWord J w (fun z => P (t, (z : Space))) y| ≤ C * ε ^ 2 * (ε ^ (-1 / 128 : ℝ)) ^ 2
  mixed_le : ∀ j (w : Word), 0 < j + w.length → j + w.length ≤ n → ∀ t ∈ Icc a b, ∀ y ∈ D,
    |iteratedDerivWithin j (fun s => scaledSphereWord J w (fun z => V (s, (z : Space))) y)
      (Icc a b) t| ≤ C * ε ^ 2 / t ^ j
  mass_mixed_le : ∀ j (w : Word), 0 < j + w.length → j + w.length ≤ n → ∀ t ∈ Icc a b, ∀ y ∈ D,
    |iteratedDerivWithin j (fun s => scaledSphereWord J w
        (fun z => outgoingSlowA ε c₀ s (V (s, (z : Space)))) y) (Icc a b) t -
      (if w.isEmpty ∧ j = 1 then 1 else 0)| ≤ C * ε ^ 2 / t ^ j

section Read

variable {ε Γ c₀ C R₀ J a b : ℝ} {m : ℕ} {D : Set UnitSphere} {Ri Gi : Space → ℝ}
  {S : UnitSphere → ℝ} {r : ℝ → ℝ} {W G : ℝ → C(UnitSphere, ℝ)} {S₀ : Space → ℝ}

/-- The velocity of the slow solution as a function on spacetime. -/
@[expose] noncomputable def outerSlowVelocity (r : ℝ → ℝ) (W : ℝ → C(UnitSphere, ℝ))
    (p : ℝ × Space) : ℝ :=
  r p.1 + W p.1 (sphereNormalize p.2)

/-- The potential of the slow solution as a function on spacetime. -/
@[expose] noncomputable def outerSlowPotential (a : ℝ) (r : ℝ → ℝ) (Gi : Space → ℝ)
    (G : ℝ → C(UnitSphere, ℝ)) (p : ℝ × Space) : ℝ :=
  Gi (sphereNormalize p.2 : Space) + -(∫ u in a..p.1, r u) / 2 + G p.1 (sphereNormalize p.2)

private theorem velocity_coe (t : ℝ) (y : UnitSphere) :
    outerSlowVelocity r W (t, (y : Space)) = r t + W t y := by
  simp only [outerSlowVelocity, sphereNormalize_coe]

private theorem potential_coe (t : ℝ) (y : UnitSphere) :
    outerSlowPotential a r Gi G (t, (y : Space)) =
      Gi y + -(∫ u in a..t, r u) / 2 + G t y := by
  simp only [outerSlowPotential, sphereNormalize_coe]

private theorem natCast_le_smooth (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := by
  exact_mod_cast le_top

private theorem contDiff_primitive (hr : ContDiff ℝ ∞ r) (a : ℝ) :
    ContDiff ℝ ∞ (fun t => ∫ u in a..t, r u) := by
  have hd (t : ℝ) : HasDerivAt (fun t => ∫ u in a..t, r u) (r t) t :=
    integral_hasDerivAt_right (hr.continuous.intervalIntegrable a t)
      hr.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hr.continuous.continuousAt
  rw [contDiff_infty_iff_deriv]
  exact ⟨fun t => (hd t).differentiableAt, by rwa [funext fun t => (hd t).deriv]⟩

/-- The Laplacian of the potential is the Laplacian of the trace plus that of
the evolved part. -/
theorem OuterSlowDisk.laplacian_potential (h : OuterSlowDisk ε Γ c₀ C R₀ J a b m D Ri S r W G S₀)
    (hm : 8 ≤ m) (hJ : 0 < J) (hGi : ContDiff ℝ ∞ Gi) {t : ℝ} (ht : t ∈ Icc a b)
    (y : UnitSphere) :
    (J ^ 2)⁻¹ * sphereLaplacian (fun z => outerSlowPotential a r Gi G (t, (z : Space))) y =
      (J ^ 2)⁻¹ * sphericalLaplaceAt Gi (y : Space) + (J ^ 2)⁻¹ * sphereLaplacian (G t) y := by
  have hw (ij : Fin 3 × Fin 3) := h.potential_word Gi hGi (-(∫ u in a..t, r u) / 2) [ij, ij]
    (by simp only [List.length_cons, List.length_nil]; omega) t ht y
  have h₁ := congrFun (inv_sq_mul_sphereLaplacian_eq_sum_scaledSphereWord J
    (fun z : UnitSphere => outerSlowPotential a r Gi G (t, (z : Space)))) y
  have h₂ := congrFun (inv_sq_mul_sphereLaplacian_eq_sum_scaledSphereWord J (G t)) y
  have h₃ := inv_sq_mul_sphericalLaplaceAt_scaledAngularWord hJ hGi [] y
  simp only [potential_coe, hw, List.isEmpty_cons, Bool.false_eq_true, ite_false, add_zero,
    Finset.sum_add_distrib, mul_add] at h₁
  change (J ^ 2)⁻¹ * sphericalLaplaceAt Gi (y : Space) = _ at h₃
  simp only [potential_coe]
  rw [h₂, h₃]
  exact h₁

/-- Lemma 4.7: for `m ≥ 8`, `J > 0`, `0 < a < b`, `D` open and `Gi` smooth, if `Γ + 2 ℓ = Astar` and
the source of the disk is the one built from `Gi` and `Astar`, then the velocity and potential read
from the word system solve the leading equation on the disk, with `m - 4` and `m - 3` joint
derivatives. -/
theorem OuterSlowDisk.solution (h : OuterSlowDisk ε Γ c₀ C R₀ J a b m D Ri S r W G S₀)
    (hm : 8 ≤ m) (hJ : 0 < J) (ha : 0 < a) (hab : a < b) (hD : IsOpen D)
    (hGi : ContDiff ℝ ∞ Gi) {ℓ Astar : ℝ} (hΓ : Γ + 2 * ℓ = Astar)
    (hS : ∀ x ∈ D, S x = -(J ^ 2)⁻¹ * sphericalLaplaceAt Gi (x : Space) / 2 - Astar * ε ^ 2) :
    OuterSlowSolution ε c₀ ℓ J a b (m - 4) D Ri Gi (outerSlowVelocity r W)
      (outerSlowPotential a r Gi G) := by
  refine ⟨fun t x => by simp only [outerSlowVelocity, sphereNormalize_coe],
    fun t x => by simp only [outerSlowPotential, sphereNormalize_coe], ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · refine ((h.system.contDiffOn_words hab hD h.reference_smooth (m - 4)).1 [] ?_).congr
      fun p _ => ?_
    · simp only [List.length_nil]
      omega
    · simp only [outerSlowLift, outerSlowVelocityWord, List.isEmpty_nil, ite_true, outerSlowVelocity,
        scaledSphereWord]
  · have hG := (h.system.contDiffOn_words hab hD h.reference_smooth (m - 4 + 1)).2 [] (by
      simp only [List.length_nil]; omega)
    have hT : ContDiffOn ℝ (m - 4 + 1 : ℕ) (fun p : ℝ × Space => Gi (sphereNormalize p.2 : Space))
        (Icc a b ×ˢ outerSlowCone D) := fun p hp =>
      (((contDiffAt_comp_sphereNormalize hGi hp.2.1).of_le (natCast_le_smooth _)).comp p
        contDiffAt_snd).contDiffWithinAt
    have hI : ContDiffOn ℝ (m - 4 + 1 : ℕ) (fun p : ℝ × Space => -(∫ u in a..p.1, r u) / 2)
        (Icc a b ×ˢ outerSlowCone D) :=
      ((((contDiff_primitive h.reference_smooth a).neg.div_const 2).of_le
        (natCast_le_smooth _)).comp contDiff_fst).contDiffOn
    exact (hT.add hI).add hG
  · intro y hy
    rw [velocity_coe, h.velocity_initial y hy]
  · intro y _
    rw [potential_coe, integral_same, h.potential_initial, neg_zero, zero_div,
      zero_apply, add_zero, add_zero]
  · intro t ht y hy
    rw [velocity_coe]
    exact (h.equation t ht y hy).1
  · intro t ht y hy
    rw [velocity_coe]
    exact (h.equation t ht y hy).2.1
  · intro t ht y hy
    rw [velocity_coe]
    exact (h.equation t ht y hy).2.2.1
  · intro t ht y hy
    have hG := h.system.potential_rate [] (Nat.zero_le _) t ht y hy
    have hP := integral_hasDerivAt_right (h.reference_smooth.continuous.intervalIntegrable a t)
      h.reference_smooth.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
      (h.reference_smooth.continuous.continuousAt : ContinuousAt r t)
    have hP' := ((hP.fun_neg.div_const 2).const_add (Gi y)).hasDerivWithinAt.add hG
    simp only [potential_coe, velocity_coe]
    refine hP'.congr_deriv ?_
    change -r t / 2 + -(1 / 2 : ℝ) * W t y = -(1 / 2 : ℝ) * (r t + W t y)
    ring
  · intro t ht y hy
    obtain ⟨_, hA, _, hd, _⟩ := h.equation t ht y hy
    have hApos := (half_pos (ha.trans_le ht.1)).trans_le hA
    simp only [velocity_coe]
    refine ⟨_, hd, ?_⟩
    rw [mul_div_cancel₀ _ hApos.ne', h.laplacian_potential hm hJ hGi ht y, h.source_eq y hy, hS y hy,
      ← hΓ]
    ring

/-- The mixed derivatives, of order between `1` and `n`, of the time coefficient
along the slow solution, minus their leading term, are at most `Cm ε² / t ^ j`,
when `m = n + 5 ≥ 8`, `0 < a < b ≤ 3 / 2`, `ε² ≤ a` and `D` is open. The constant
`Cm` depends on the order `n` and on `C` only. -/
theorem exists_outerSlowDisk_mass_le (n : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ Cm ≥ (0 : ℝ), ∀ {ε Γ c₀ R₀ J a b : ℝ} {m : ℕ} {D : Set UnitSphere} {Ri : Space → ℝ}
      {S : UnitSphere → ℝ} {r : ℝ → ℝ} {W G : ℝ → C(UnitSphere, ℝ)} {S₀ : Space → ℝ},
      OuterSlowDisk ε Γ c₀ C R₀ J a b m D Ri S r W G S₀ → m = n + 5 → 8 ≤ m → 0 < a → a < b →
      b ≤ 3 / 2 → ε ^ 2 ≤ a → IsOpen D →
      ∀ j (w : Word), 0 < j + w.length → j + w.length ≤ n → ∀ t ∈ Icc a b, ∀ y ∈ D,
        |iteratedDerivWithin j (fun s => scaledSphereWord J w
            (fun z => outgoingSlowA ε c₀ s (r s + W s z)) y) (Icc a b) t -
          (if w.isEmpty ∧ j = 1 then 1 else 0)| ≤ Cm * ε ^ 2 / t ^ j := by
  obtain ⟨Cm, hCm, h⟩ := exists_outerSlow_mass_bound n hC (show (0 : ℝ) ≤ 3 / 2 by norm_num)
  refine ⟨Cm, hCm, ?_⟩
  intro ε Γ c₀ R₀ J a b m D Ri S r W G S₀ hs hmn hm ha hab hb hεa hD j w hp hw t ht y hy
  have hreg (i : ℕ) (v : Word) (hv : v.length + i ≤ n) : ContDiffOn ℝ i
      (fun s => outerSlowVelocityWord r (fun w t => scaledSphereWord J w (W t)) v s y) (Icc a b) := by
    have hc := (hs.system.contDiffOn_words hab hD hs.reference_smooth i).1 v (by omega)
    refine (hc.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun s hs => ⟨hs, coe_mem_outerSlowCone hy⟩)).congr fun s _ => ?_
    exact (outerSlowLift_coe _ s y).symm
  have hmain := h (uniqueDiffOn_Icc hab)
    (V := fun v s => outerSlowVelocityWord r (fun w t => scaledSphereWord J w (W t)) v s y)
    (c := ε ^ 2 * c₀) (sq_nonneg ε)
    (fun s hs => ⟨ha.trans_le hs.1, hεa.trans hs.1, hs.2.trans hb⟩) hreg
    (fun s hsI => (hs.equation s hsI y hy).1) (fun i v hi₀ hi s hsI => ?_) j w hp hw t ht
  · rw [iteratedDerivWithin_congr (fun s hsI => hs.mass_word w (by omega) s hsI y) ht]
    exact hmain
  · rw [← iteratedDerivWithin_congr (fun s hsI => hs.velocity_word v (by omega) s hsI y) hsI]
    exact hs.mixed_le i v hi₀ (by omega) s hsI y hy

/-- The estimates of Lemma 4.7 when the estimate `hA` of the time coefficient is supplied as a
hypothesis; `exists_outerSlowDisk_bounds` derives it. The bound `P₀` for the trace `Gi` of the
potential is assumed, of size `ε² D₁²`, `D₁ = ε ^ (-1 / 128)`. -/
theorem OuterSlowDisk.bounds (h : OuterSlowDisk ε Γ c₀ C R₀ J a b m D Ri S r W G S₀)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hC : 0 ≤ C) (ha : 0 < a) (hab : a < b) (hGi : ContDiff ℝ ∞ Gi)
    (hR₀ : 1 ≤ R₀) {P₀ Cm : ℝ} (hP₀ : 0 ≤ P₀) (hCm : 0 ≤ Cm)
    (hA : ∀ j (w : Word), 0 < j + w.length → j + w.length ≤ m - 5 → ∀ t ∈ Icc a b, ∀ y ∈ D,
      |iteratedDerivWithin j (fun s => scaledSphereWord J w
          (fun z => outgoingSlowA ε c₀ s (r s + W s z)) y) (Icc a b) t -
        (if w.isEmpty ∧ j = 1 then 1 else 0)| ≤ Cm * ε ^ 2 / t ^ j)
    (hP : ∀ x ∈ D, ∀ w : Word, 0 < w.length → w.length ≤ m - 3 →
      |scaledAngularWord J w Gi (x : Space)| ≤ P₀ * ε ^ 2 * (ε ^ (-1 / 128 : ℝ)) ^ 2) :
    OuterSlowBounds ε Γ c₀ (C + P₀ + 268 + Cm) R₀ J a b (m - 5) D (outerSlowVelocity r W)
      (outerSlowPotential a r Gi G) := by
  have hsmall : ε ^ (2 + (1 / 256 : ℝ) / 2) ≤ ε ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
  have hD₁ : 1 ≤ (ε ^ (-1 / 128 : ℝ)) ^ 2 := one_le_pow₀
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε₁ (by norm_num))
  have hempty {w : Word} (hw : 0 < w.length) : w.isEmpty = false := by
    cases w with
    | nil => exact (Nat.lt_irrefl 0 hw).elim
    | cons _ _ => rfl
  refine ⟨fun t ht y _ => ?_, fun t ht y hy q hq => ?_, fun w hw hwn t ht y _ => ?_,
    fun w hw hwn t ht y hy => ?_, fun j w hp hw t ht y hy => ?_, fun j w hp hw t ht y hy => ?_⟩
  · have hlog : 0 ≤ 1 + Real.log R₀ + Real.log (t / a) := by
      have := Real.log_nonneg hR₀
      have := Real.log_nonneg ((one_le_div ha).mpr ht.1)
      positivity
    rw [velocity_coe]
    exact (h.velocity_sub_one_le t ht y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hP₀, hCm]) (sq_nonneg _)) hlog)
  · obtain ⟨_, _, _, hd, hlo, hhi⟩ := h.equation t ht y hy
    simp only [velocity_coe] at hq
    rw [((uniqueDiffOn_Icc hab) t ht).eq_deriv _ hq hd]
    exact ⟨hlo, hhi⟩
  · simp only [velocity_coe]
    rw [h.velocity_word w (by omega) t ht y, outerSlowVelocityWord, hempty hw]
    simp only [Bool.false_eq_true, ite_false, zero_add]
    exact ((h.word_le w (by omega) t ht y).1).trans (mul_le_mul_of_nonneg_right
      (by linarith only [hC, hP₀, hCm]) (Real.rpow_nonneg hε.le _))
  · simp only [potential_coe]
    rw [h.potential_word Gi hGi _ w (by omega) t ht y, hempty hw]
    simp only [Bool.false_eq_true, ite_false, add_zero]
    calc
      _ ≤ P₀ * ε ^ 2 * (ε ^ (-1 / 128 : ℝ)) ^ 2 + 268 * ε ^ 2 := by
        refine (abs_add_le _ _).trans (add_le_add (hP y hy w hw (by omega)) ?_)
        exact ((h.word_le w (by omega) t ht y).2).trans
          (mul_le_mul_of_nonneg_left hsmall (by norm_num))
      _ ≤ P₀ * ε ^ 2 * (ε ^ (-1 / 128 : ℝ)) ^ 2 + 268 * ε ^ 2 * (ε ^ (-1 / 128 : ℝ)) ^ 2 :=
        add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hD₁)
      _ = (P₀ + 268) * (ε ^ 2 * (ε ^ (-1 / 128 : ℝ)) ^ 2) := by ring
      _ ≤ (C + P₀ + 268 + Cm) * (ε ^ 2 * (ε ^ (-1 / 128 : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith only [hC, hCm]) (by positivity)
      _ = _ := by ring
  · simp only [velocity_coe]
    exact (h.mixed_le j w hp hw t ht y hy).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hP₀, hCm]) (sq_nonneg _))
      (pow_nonneg (ha.trans_le ht.1).le _))
  · simp only [velocity_coe]
    exact (hA j w hp hw t ht y hy).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hP₀, hC]) (sq_nonneg _))
      (pow_nonneg (ha.trans_le ht.1).le _))

/-- Lemma 4.7: the estimates of the velocity and of the potential on the disk, with at most `n`
derivatives, when `m = n + 5 ≥ 8`, `0 < ε ≤ 1`, `0 < a < b ≤ 3 / 2`, `ε² ≤ a`, `R₀ ≥ 1`, `D` is open
and `Gi` is smooth. The estimate of the time coefficient is derived from
`exists_outerSlowDisk_mass_le`; its constant `Cm` depends on `n` and `C` only. The bound `P₀` for
the rotation words of the trace `Gi` is assumed. -/
theorem exists_outerSlowDisk_bounds (n : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ Cm ≥ (0 : ℝ), ∀ {ε Γ c₀ R₀ J a b : ℝ} {m : ℕ} {D : Set UnitSphere} {Ri Gi : Space → ℝ}
      {S : UnitSphere → ℝ} {r : ℝ → ℝ} {W G : ℝ → C(UnitSphere, ℝ)} {S₀ : Space → ℝ},
      OuterSlowDisk ε Γ c₀ C R₀ J a b m D Ri S r W G S₀ → m = n + 5 → 8 ≤ m → 0 < ε → ε ≤ 1 →
      0 < a → a < b → b ≤ 3 / 2 → ε ^ 2 ≤ a → IsOpen D → ContDiff ℝ ∞ Gi → 1 ≤ R₀ →
      ∀ {P₀ : ℝ}, 0 ≤ P₀ →
      (∀ x ∈ D, ∀ w : Word, 0 < w.length → w.length ≤ m - 3 →
        |scaledAngularWord J w Gi (x : Space)| ≤ P₀ * ε ^ 2 * (ε ^ (-1 / 128 : ℝ)) ^ 2) →
      OuterSlowBounds ε Γ c₀ (C + P₀ + 268 + Cm) R₀ J a b (m - 5) D (outerSlowVelocity r W)
        (outerSlowPotential a r Gi G) := by
  obtain ⟨Cm, hCm, h⟩ := exists_outerSlowDisk_mass_le n hC
  refine ⟨Cm, hCm, ?_⟩
  intro ε Γ c₀ R₀ J a b m D Ri Gi S r W G S₀ hs hmn hm hε hε₁ ha hab hb hεa hD hGi hR₀ P₀ hP₀ hP
  exact hs.bounds hε hε₁ hC ha hab hGi hR₀ hP₀ hCm
    (fun j w hp hw ↦ h hs hmn hm ha hab hb hεa hD j w hp (by omega)) hP

end Read

end NLW
