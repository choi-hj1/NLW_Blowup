module

public import NLW.Acoustic.VanishCloseRayGeomPhase
public import NLW.Acoustic.VanishCloseSymbolsDescent
import all NLW.Acoustic.VanishCloseSymbolsDescent

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The function `Z_*` on the time torus

Section 6.4, (2.11), and Section 7.7, the region near the cone: `Z_*` is a function of the two time
angles on their torus, extended by zero into the core. The profile `Zs` is cut off outside `-1/4 < κ
< K` and descends to the ambient torus coordinates. Its regularity is needed only near the points
with `κ > -1/4`, so the descent is used locally.

* `contDiffAt_torusDescent`: the descent of a doubly periodic function, locally in the other
  variables.
* `rayGeomPrimitive`: the function on the base.
* `contDiffAt_rayGeomPrimitive`: it is `C¹` where `κ > -1/4`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Base" => TorusPhase × Space
local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space
local notation "Seed" => Angles × ℝ × Space

section Descent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The descent of a function of an angle is regular at a point if the function is regular at all
angles over it. -/
theorem contDiffAt_circleDescent {n : ℕ∞ω} (hn : n ≤ ∞) {f : ℝ × E → ℝ} {e : E}
    (hf : ∀ t, ContDiffAt ℝ n f (t, e)) (hper : ∀ t e, f (t + 2 * Real.pi, e) = f (t, e))
    (p : ℝ × ℝ) : ContDiffAt ℝ n (circleDescent f) (p, e) := by
  have hrad : ContDiff ℝ n (fun q : (ℝ × ℝ) × E ↦ 4 * (q.1.1 ^ 2 + q.1.2 ^ 2) - 1) :=
    (contDiff_const.mul ((contDiff_fst.fst.pow 2).add (contDiff_fst.snd.pow 2))).sub contDiff_const
  by_cases hp : p = 0
  · subst p
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    have h : ∀ᶠ q : (ℝ × ℝ) × E in 𝓝 (0, e), 4 * (q.1.1 ^ 2 + q.1.2 ^ 2) - 1 < 0 :=
      hrad.continuous.continuousAt.eventually_lt continuousAt_const (by simp)
    filter_upwards [h] with q hq
    simp only [circleDescent, Real.smoothTransition.zero_of_nonpos hq.le, zero_mul]
  · have hz : (⟨p.2, p.1⟩ : ℂ) ≠ 0 := by
      intro h
      apply hp
      exact Prod.ext (by simpa using congrArg Complex.im h) (by simpa using congrArg Complex.re h)
    have hcut : ContDiffAt ℝ n (fun q : (ℝ × ℝ) × E ↦
        Real.smoothTransition (4 * (q.1.1 ^ 2 + q.1.2 ^ 2) - 1)) (p, e) :=
      (((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).of_le hn).comp hrad).contDiffAt
    refine hcut.mul ?_
    by_cases hs : (⟨p.2, p.1⟩ : ℂ) ∈ Complex.slitPlane
    · exact (hf _).comp (p, e)
        (((contDiffAt_arg_pair hs).comp (p, e) contDiffAt_fst).prodMk contDiffAt_snd)
    · have hneg : (⟨(-p).2, (-p).1⟩ : ℂ) ∈ Complex.slitPlane := by
        have he : (⟨(-p).2, (-p).1⟩ : ℂ) = -⟨p.2, p.1⟩ := by
          apply Complex.ext <;> simp
        rw [he]
        exact (Complex.mem_slitPlane_or_neg_mem_slitPlane hz).resolve_left hs
      have ha : ContDiffAt ℝ n
          (fun q : (ℝ × ℝ) × E ↦ Complex.arg ⟨(-q.1).2, (-q.1).1⟩ + Real.pi) (p, e) :=
        ((contDiffAt_arg_pair hneg).comp (p, e) contDiffAt_fst.neg).add contDiffAt_const
      refine ((hf _).comp (p, e) (ha.prodMk contDiffAt_snd)).congr_of_eventuallyEq ?_
      have hne : ∀ᶠ q : (ℝ × ℝ) × E in 𝓝 (p, e), q.1 ≠ 0 :=
        continuousAt_fst.eventually_ne hp
      filter_upwards [hne] with q hq
      have hqz : (⟨q.1.2, q.1.1⟩ : ℂ) ≠ 0 := by
        intro h
        apply hq
        exact Prod.ext (by simpa using congrArg Complex.im h) (by simpa using congrArg Complex.re h)
      refine eq_of_angle_eq hper ?_ q.2
      have he : (⟨(-q.1).2, (-q.1).1⟩ : ℂ) = -⟨q.1.2, q.1.1⟩ := by
        apply Complex.ext <;> simp
      rw [he, Real.Angle.coe_add, Complex.arg_neg_coe_angle hqz, add_assoc,
        Real.Angle.coe_pi_add_coe_pi, add_zero]

/-- The descent of a doubly periodic function is regular over the points at which the function is
regular for all angles. -/
theorem contDiffAt_torusDescent {n : ℕ∞ω} (hn : n ≤ ∞) {g : (ℝ × ℝ) × E → ℝ} {x : E}
    (hg : ∀ θ, ContDiffAt ℝ n g (θ, x))
    (h₁ : ∀ s t x, g ((s + 2 * Real.pi, t), x) = g ((s, t), x))
    (h₂ : ∀ s t x, g ((s, t + 2 * Real.pi), x) = g ((s, t), x)) (p : TorusPhase) :
    ContDiffAt ℝ n (torusDescent g) (p, x) := by
  have hin (s : ℝ) (r : ℝ × ℝ) : ContDiffAt ℝ n
      (circleDescent (fun w : ℝ × (ℝ × E) ↦ g ((w.2.1, w.1), w.2.2))) (r, (s, x)) :=
    contDiffAt_circleDescent hn (fun t ↦
      ContDiffAt.comp (g := g) (f := fun w : ℝ × (ℝ × E) ↦ ((w.2.1, w.1), w.2.2)) (t, (s, x))
        (hg (s, t)) ((contDiffAt_snd.fst.prodMk contDiffAt_fst).prodMk contDiffAt_snd.snd))
      (fun t e ↦ h₂ e.1 t e.2) r
  have hout := contDiffAt_circleDescent hn
    (f := fun s : ℝ × ((ℝ × ℝ) × E) ↦
      circleDescent (fun w : ℝ × (ℝ × E) ↦ g ((w.2.1, w.1), w.2.2)) (s.2.1, (s.1, s.2.2)))
    (e := (p.2, x))
    (fun t ↦ ContDiffAt.comp
      (f := fun s : ℝ × ((ℝ × ℝ) × E) ↦ (s.2.1, (s.1, s.2.2))) (t, (p.2, x)) (hin t p.2)
        (contDiffAt_snd.fst.prodMk (contDiffAt_fst.prodMk contDiffAt_snd.snd)))
    (fun t e ↦ circleDescent_congr_snd (fun s ↦ h₁ t s e.2) e.1) p.1
  exact ContDiffAt.comp (f := fun q : TorusPhase × E ↦ (q.1.1, (q.1.2, q.2))) (p, x) hout
    (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd))

end Descent

/-- The profile `Z_*` as a function of the angles and the position, extended by zero. -/
@[expose] def rayGeomCut (α L K : ℝ) (Zs : Seed → ℝ) (z : Angles × Space) : ℝ :=
  open scoped Classical in
  if rayGeomKappa α L z.2 ∈ Ioo (-(1 / 4 : ℝ)) K then
    Zs (z.1, rayGeomKappa α L z.2, (sphereNormalize z.2 : Space)) else 0

theorem rayGeomCut_of_mem {α L K : ℝ} {Zs : Seed → ℝ} {z : Angles × Space}
    (h : rayGeomKappa α L z.2 ∈ Ioo (-(1 / 4 : ℝ)) K) :
    rayGeomCut α L K Zs z = Zs (z.1, rayGeomKappa α L z.2, (sphereNormalize z.2 : Space)) :=
  ite_eq_left h

theorem rayGeomCut_of_notMem {α L K : ℝ} {Zs : Seed → ℝ} {z : Angles × Space}
    (h : rayGeomKappa α L z.2 ∉ Ioo (-(1 / 4 : ℝ)) K) : rayGeomCut α L K Zs z = 0 :=
  ite_eq_right h

/-- The function `Z_*` on the base. -/
@[expose] def rayGeomPrimitive (L₁ L₂ α L K : ℝ) (Zs : Seed → ℝ) : Base → ℝ :=
  torusDescent fun q : (ℝ × ℝ) × Space ↦
    rayGeomCut α L K Zs ((L₁ / (2 * Real.pi) * q.1.1, L₂ / (2 * Real.pi) * q.1.2), q.2)

variable {J K ε η C C₁ L₁ L₂ α L : ℝ} {rate : Angles} {Gc Zs : Seed → ℝ}

/-- The cut-off profile has the two periods. -/
theorem rayGeomCut_periodic (hZ : RayPhasePrimitive J K ε η C C₁ L₁ L₂ rate Gc Zs)
    (z : Angles × Space) :
    rayGeomCut α L K Zs (z.1 + (L₁, 0), z.2) = rayGeomCut α L K Zs z ∧
      rayGeomCut α L K Zs (z.1 + (0, L₂), z.2) = rayGeomCut α L K Zs z := by
  by_cases h : rayGeomKappa α L z.2 ∈ Ioo (-(1 / 4 : ℝ)) K
  · rw [rayGeomCut_of_mem (z := (z.1 + (L₁, 0), z.2)) h,
      rayGeomCut_of_mem (z := (z.1 + (0, L₂), z.2)) h, rayGeomCut_of_mem h]
    exact ⟨hZ.periodic_fst _ _ (Ioo_subset_Icc_self h) _,
      hZ.periodic_snd _ _ (Ioo_subset_Icc_self h) _⟩
  · rw [rayGeomCut_of_notMem (z := (z.1 + (L₁, 0), z.2)) h,
      rayGeomCut_of_notMem (z := (z.1 + (0, L₂), z.2)) h, rayGeomCut_of_notMem h]
    exact ⟨rfl, rfl⟩

/-- The null coordinate is regular off the center. -/
theorem contDiffAt_rayGeomKappa (hα : 0 < α) (hL : 0 < L) {y : Space} (hy : y ≠ 0) {n : ℕ∞ω} :
    ContDiffAt ℝ n (rayGeomKappa α L) y := by
  have e : rayGeomKappa α L = fun y ↦ (1 - ‖y‖) / (α * L * (1 + ‖y‖)) :=
    funext fun y ↦ rayGeomKappa_eq α L y
  rw [e]
  exact (contDiffAt_const.sub (contDiffAt_norm ℝ hy)).div
    (contDiffAt_const.mul (contDiffAt_const.add (contDiffAt_norm ℝ hy))) (by positivity)

/-- The cut-off profile is `C¹` where `κ > -1/4`. -/
theorem contDiffAt_rayGeomCut (hZ : RayPhasePrimitive J K ε η C C₁ L₁ L₂ rate Gc Zs) (hα : 0 < α)
    (hL : 0 < L) (hK : 0 ≤ K) (hαLK : α * L * K < 1) (θ : Angles) {y : Space}
    (hy : -(1 / 4 : ℝ) < rayGeomKappa α L y) :
    ContDiffAt ℝ 1 (rayGeomCut α L K Zs) (θ, y) := by
  have hcont : Continuous (rayGeomKappa α L) := by
    have e : rayGeomKappa α L = fun y ↦ (1 - ‖y‖) / (α * L * (1 + ‖y‖)) :=
      funext fun y ↦ rayGeomKappa_eq α L y
    rw [e]
    exact (continuous_const.sub continuous_norm).div
      (continuous_const.mul (continuous_const.add continuous_norm)) fun y ↦ by positivity
  have hc₂ : ContinuousAt (fun z : Angles × Space ↦ rayGeomKappa α L z.2) (θ, y) :=
    (hcont.comp continuous_snd).continuousAt
  obtain ⟨K', hK', hv⟩ := hZ.vanish
  rcases lt_or_ge (rayGeomKappa α L y) K with h | h
  · have hy₀ : y ≠ 0 := ne_zero_of_rayGeomKappa_le hα hL hK hαLK h.le
    have hev : rayGeomCut α L K Zs =ᶠ[𝓝 (θ, y)] fun z ↦
        Zs (z.1, rayGeomKappa α L z.2, (sphereNormalize z.2 : Space)) := by
      filter_upwards [hc₂.eventually (Ioo_mem_nhds hy h)] with z hz
      exact rayGeomCut_of_mem hz
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have hn : ContDiffAt ℝ 1 (fun y : Space ↦ (sphereNormalize y : Space)) y := by
      have h₁ : ContDiffAt ℝ 1 (fun y : Space ↦ ‖y‖⁻¹ • y) y :=
        ((contDiffAt_norm ℝ hy₀).inv (norm_ne_zero_iff.mpr hy₀)).smul contDiffAt_id
      refine h₁.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hy₀] with z hz
      exact coe_sphereNormalize_of_ne_zero hz
    exact ContDiffAt.comp (g := Zs) (f := fun z : Angles × Space ↦
        ((z.1, rayGeomKappa α L z.2, (sphereNormalize z.2 : Space)) : Seed)) (θ, y)
      (hZ.regular θ _ ⟨hy.le, h.le⟩ _) (contDiffAt_fst.prodMk
        (((contDiffAt_rayGeomKappa hα hL hy₀).comp (θ, y) contDiffAt_snd).prodMk
          (hn.comp (θ, y) contDiffAt_snd)))
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hc₂.eventually (lt_mem_nhds (hK'.trans_le h)), hc₂.eventually (lt_mem_nhds hy)]
      with z h₁ h₂
    by_cases hz : rayGeomKappa α L z.2 ∈ Ioo (-(1 / 4 : ℝ)) K
    · rw [rayGeomCut_of_mem hz]
      exact hv z.1 _ ⟨h₁.le, hz.2.le⟩ _
    · exact rayGeomCut_of_notMem hz

/-- **The function `Z_*` on the base** is `C¹` over the torus where `κ > -1/4`. -/
theorem contDiffAt_rayGeomPrimitive (hZ : RayPhasePrimitive J K ε η C C₁ L₁ L₂ rate Gc Zs)
    (hα : 0 < α) (hL : 0 < L) (hK : 0 ≤ K) (hαLK : α * L * K < 1) (p : TorusPhase) {y : Space}
    (hy : -(1 / 4 : ℝ) < rayGeomKappa α L y) :
    ContDiffAt ℝ 1 (rayGeomPrimitive L₁ L₂ α L K Zs) (p, y) := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  refine contDiffAt_torusDescent (by simp) (fun θ ↦ ?_) (fun s t x ↦ ?_) (fun s t x ↦ ?_) p
  · exact ContDiffAt.comp (g := rayGeomCut α L K Zs) (f := fun q : (ℝ × ℝ) × Space ↦
      (((L₁ / (2 * Real.pi) * q.1.1, L₂ / (2 * Real.pi) * q.1.2), q.2) : Angles × Space)) (θ, y)
      (contDiffAt_rayGeomCut hZ hα hL hK hαLK _ hy)
      (((contDiffAt_const.mul contDiffAt_fst.fst).prodMk
        (contDiffAt_const.mul contDiffAt_fst.snd)).prodMk contDiffAt_snd)
  · have h := (rayGeomCut_periodic (α := α) (L := L) hZ
      ((L₁ / (2 * Real.pi) * s, L₂ / (2 * Real.pi) * t), x)).1
    rw [← h]
    congr 1
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · change L₁ / (2 * Real.pi) * (s + 2 * Real.pi) = L₁ / (2 * Real.pi) * s + L₁
      field_simp
    · exact (add_zero _).symm
  · have h := (rayGeomCut_periodic (α := α) (L := L) hZ
      ((L₁ / (2 * Real.pi) * s, L₂ / (2 * Real.pi) * t), x)).2
    rw [← h]
    congr 1
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · exact (add_zero _).symm
    · change L₂ / (2 * Real.pi) * (t + 2 * Real.pi) = L₂ / (2 * Real.pi) * t + L₂
      field_simp

end NLW
