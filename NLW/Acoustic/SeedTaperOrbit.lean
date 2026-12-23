module

public import NLW.Acoustic.ScaledModelEstimate
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Bounds along the clock orbit

Section 3.5. A bound of a continuous periodic function of the two angles along the orbit of the
clock through zero holds for all angles. The model equation is invariant under translations of the
time.
-/

public section

noncomputable section

open Set

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Chart" => ℝ × ℝ × Space

/-- A bound of a continuous periodic function along the orbit of the clock holds on the
whole torus of the angles. -/
theorem seedTaper_abs_le_of_orbit {m : Angles → ℝ} (hm : Continuous m)
    (h₁ : ∀ t, Function.Periodic (fun s ↦ m (s, t)) (2 * Real.pi))
    (h₂ : ∀ s, Function.Periodic (fun t ↦ m (s, t)) (2 * Real.pi)) {P : ℕ} (hP : 0 < P) {b : ℝ}
    (hb : ∀ t : ℝ, |m (t • (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)))| ≤ b) (θ : Angles) :
    |m θ| ≤ b := by
  have hP' : (0 : ℝ) < P := Nat.cast_pos.mpr hP
  have horbit (s : ℝ) : |m (s, Real.sqrt 2 * s)| ≤ b := by
    have h := hb (s * P)
    have h3 : (s * P) • ((1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)) : Angles) = (s, Real.sqrt 2 * s) := by
      refine Prod.ext ?_ ?_
      · change s * P * (1 / P) = s
        field_simp
      · change s * P * (Real.sqrt 2 / P) = Real.sqrt 2 * s
        field_simp
    rwa [h3] at h
  let S : AddSubgroup ℝ := AddSubgroup.closure {2 * Real.pi * Real.sqrt 2, 2 * Real.pi}
  have hS : Dense (S : Set ℝ) := by
    refine dense_addSubgroupClosure_pair_iff.mpr ?_
    rw [mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
    exact irrational_sqrt_two
  let T : Set ℝ := {x | |m (θ.1, Real.sqrt 2 * θ.1 + x)| ≤ b}
  have hT : IsClosed T := isClosed_le (hm.comp (by fun_prop)).abs continuous_const
  have hST : (S : Set ℝ) ⊆ T := by
    intro s hs
    obtain ⟨i, j, rfl⟩ := AddSubgroup.mem_closure_pair.1 hs
    change |m _| ≤ b
    have h3 : m (θ.1, Real.sqrt 2 * θ.1 + (i • (2 * Real.pi * Real.sqrt 2) + j • (2 * Real.pi))) =
        m (θ.1 + i • (2 * Real.pi), Real.sqrt 2 * (θ.1 + i • (2 * Real.pi))) := by
      have h4 := (h₂ θ.1).zsmul j (Real.sqrt 2 * θ.1 + i • (2 * Real.pi * Real.sqrt 2))
      have h5 := (h₁ (Real.sqrt 2 * θ.1 + i • (2 * Real.pi * Real.sqrt 2))).zsmul i θ.1
      beta_reduce at h4 h5
      rw [← add_assoc, h4, ← h5]
      refine congrArg (fun x : ℝ ↦ m (θ.1 + i • (2 * Real.pi), x)) ?_
      simp only [zsmul_eq_mul]
      ring
    rw [h3]
    exact horbit _
  have h3 : θ.2 - Real.sqrt 2 * θ.1 ∈ T := hT.closure_subset_iff.2 hST (hS _)
  change |m (θ.1, Real.sqrt 2 * θ.1 + (θ.2 - Real.sqrt 2 * θ.1))| ≤ b at h3
  rwa [add_sub_cancel] at h3

/-- The model equation does not depend on the origin of the time. -/
theorem seedTaper_acousticModelGraphRhs_translate (J L : ℝ) (G : Chart → ℝ) (t κ : ℝ)
    (y : UnitSphere) : acousticModelGraphRhs J L 0 (fun q ↦ G (q.1 + t, q.2)) 0 κ y =
      acousticModelGraphRhs J L 0 G t κ y := by
  have hadd (q : Chart) : ((q.1 + t, q.2) : Chart) = q + (t, 0) :=
    Prod.ext rfl (add_zero q.2).symm
  have h1 (F : Chart → ℝ) (q : Chart) :
      fderiv ℝ (fun q : Chart ↦ F (q.1 + t, q.2)) q = fderiv ℝ F (q.1 + t, q.2) := by
    have h2 : (fun q : Chart ↦ F (q.1 + t, q.2)) = fun q ↦ F (q + (t, 0)) :=
      funext fun q ↦ congrArg F (hadd q)
    rw [h2, fderiv_comp_add_right, hadd]
  have h3 : phaseGraphRadial (fun q ↦ G (q.1 + t, q.2)) =
      fun q ↦ phaseGraphRadial G (q.1 + t, q.2) := by
    funext q
    rw [phaseGraphRadial, phaseGraphRadial, h1]
  simp only [acousticModelGraphRhs, h3, h1, zero_add]

end NLW
