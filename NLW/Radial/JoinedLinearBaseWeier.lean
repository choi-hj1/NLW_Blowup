module

public import NLW.Radial.JoinedLinearBaseSeparate
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Trigonometric and ordinary polynomials are dense with all derivatives

Proposition 5.3, step 1 of the proof (density of the sources). In a space with finitely many
coordinates, a smooth function of period one in some of the coordinates is a limit, uniformly with
all derivatives on compact sets, of polynomials in the remaining coordinates and in the cosines and
sines of the periodic ones. The proof removes one variable at a time by separated averages.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bounds of the derivatives at a point depend only on the function near the point. -/
theorem BallPointJetLe.congr_nhds {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    {f g : E → F} {x : E} {Λ : ℝ} (h : BallPointJetLe n f x Λ) (hfg : g =ᶠ[𝓝 x] f) :
    BallPointJetLe n g x Λ := fun i hi => by
  rw [(hfg.iteratedFDeriv ℝ i).self_of_nhds]
  exact h i hi

section Step

variable {P : Subalgebra ℝ (joinedSmoothAlgebra E)} {φ : E →L[ℝ] ℝ} {e : E}

local notation "I₀" => Icc (-(1 / 2) : ℝ) (1 / 2)

/-- One separated average is in the closure of the algebra, if the functions which do not
depend on the coordinate are. -/
private theorem exists_average_mem {c : ℝ → ℝ} {a b : Fin 3 → ℝ → ℝ}
    (h : IsJoinedLinearBaseSplit c a b) (hφ : φ e = 1) {A : Fin 3 → joinedSmoothAlgebra E}
    (hA : ∀ j z, (A j : E → ℝ) z = a j (φ z)) (hAP : ∀ j, A j ∈ P) (f : joinedSmoothAlgebra E)
    (hP : ∀ g : joinedSmoothAlgebra E, (∀ (t : ℝ) z, (g : E → ℝ) (z + t • e) = (g : E → ℝ) z) →
      (∀ w, φ w = 0 → (∀ z, (f : E → ℝ) (z + w) = (f : E → ℝ) z) →
        ∀ z, (g : E → ℝ) (z + w) = (g : E → ℝ) z) →
      g ∈ joinedLinearBaseClosure (Subalgebra.toSubmodule P)) (p q C : ℝ) (n : ℕ) :
    ∃ s ∈ joinedLinearBaseClosure (Subalgebra.toSubmodule P), ∀ z, (s : E → ℝ) z =
      C * ∫ s in Icc p q, c (φ z - s) ^ n * (f : E → ℝ) (z - φ z • e + s • e) := by
  obtain ⟨g, h₁, h₂, h₃⟩ := h.exists_sum hφ hA f p q C n
  refine ⟨_, Submodule.sum_mem _ fun i _ => ?_, h₃⟩
  exact mul_mem_joinedLinearBaseClosure (P.prod_mem fun k _ => hAP (i k)) (hP (g i) (h₁ i) (h₂ i))

/-- The step for a periodic coordinate. -/
private theorem mem_closure_periodic (hφ : φ e = 1) {C S : joinedSmoothAlgebra E} (hC : C ∈ P)
    (hS : S ∈ P) (hC' : ∀ z, (C : E → ℝ) z = Real.cos (2 * Real.pi * φ z))
    (hS' : ∀ z, (S : E → ℝ) z = Real.sin (2 * Real.pi * φ z)) {f : joinedSmoothAlgebra E}
    (hf : ∀ z, (f : E → ℝ) (z + e) = (f : E → ℝ) z)
    (hP : ∀ g : joinedSmoothAlgebra E, (∀ (t : ℝ) z, (g : E → ℝ) (z + t • e) = (g : E → ℝ) z) →
      (∀ w, φ w = 0 → (∀ z, (f : E → ℝ) (z + w) = (f : E → ℝ) z) →
        ∀ z, (g : E → ℝ) (z + w) = (g : E → ℝ) z) →
      g ∈ joinedLinearBaseClosure (Subalgebra.toSubmodule P)) :
    f ∈ joinedLinearBaseClosure (Subalgebra.toSubmodule P) := by
  refine joinedLinearBaseClosure_le le_rfl fun K hK m δ hδ => ?_
  obtain ⟨n, hn⟩ := isJoinedLinearBasePeak_cosine.exists_average e
    (joinedSmoothAlgebra_contDiff f) hK m hδ
  obtain ⟨s, hs, h⟩ := exists_average_mem isJoinedLinearBaseSplit_cosine hφ (A := ![1, C, S])
    (fun j z => by
      fin_cases j
      · rfl
      · exact hC' z
      · exact hS' z)
    (fun j => by
      fin_cases j
      · exact P.one_mem
      · exact hC
      · exact hS) f hP 0 1 (∫ t in I₀, joinedLinearBaseCosine t ^ n)⁻¹ n
  refine ⟨s, hs, fun x hx => (hn x hx).congr_nhds (Eventually.of_forall fun y => ?_)⟩
  change (f : E → ℝ) y - (s : E → ℝ) y = (f : E → ℝ) y - _
  rw [h, joinedLinearBaseAverage_periodic periodic_joinedLinearBaseCosine n hf]

/-- A cutoff in one coordinate. -/
private noncomputable def slab (t : ℝ) : ℝ := Real.smoothTransition (2 - 256 * t ^ 2)

private theorem contDiff_slab : ContDiff ℝ ∞ slab :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))

private theorem slab_eq_one {t : ℝ} (h : |t| ≤ 1 / 16) : slab t = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [← sq_abs t]
  nlinarith [abs_nonneg t]

private theorem slab_eq_zero {t : ℝ} (h : 1 / 8 ≤ |t|) : slab t = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  rw [← sq_abs t]
  nlinarith [abs_nonneg t]

/-- The step for a coordinate on the line, on a compact set where the coordinate is small. -/
private theorem exists_near_line (hφ : φ e = 1) {A : joinedSmoothAlgebra E} (hA : A ∈ P)
    (hA' : ∀ z, (A : E → ℝ) z = φ z) (f : joinedSmoothAlgebra E)
    (hP : ∀ g : joinedSmoothAlgebra E, (∀ (t : ℝ) z, (g : E → ℝ) (z + t • e) = (g : E → ℝ) z) →
      (∀ w, φ w = 0 → (∀ z, (f : E → ℝ) (z + w) = (f : E → ℝ) z) →
        ∀ z, (g : E → ℝ) (z + w) = (g : E → ℝ) z) →
      g ∈ joinedLinearBaseClosure (Subalgebra.toSubmodule P)) {K : Set E} (hK : IsCompact K)
    (hKφ : ∀ z ∈ K, |φ z| < 1 / 16) (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s ∈ joinedLinearBaseClosure (Subalgebra.toSubmodule P), ∀ x ∈ K,
      BallPointJetLe m (fun y => (f : E → ℝ) y - (s : E → ℝ) y) x δ := by
  let f' : joinedSmoothAlgebra E := ⟨fun z => slab (φ z) * (f : E → ℝ) z,
    mem_joinedSmoothAlgebra ((contDiff_slab.comp φ.contDiff).mul (joinedSmoothAlgebra_contDiff f))⟩
  obtain ⟨n, hn⟩ := isJoinedLinearBasePeak_parabola.exists_average e
    (joinedSmoothAlgebra_contDiff f') hK m hδ
  obtain ⟨s, hs, h⟩ := exists_average_mem isJoinedLinearBaseSplit_parabola hφ (A := ![1, A, A ^ 2])
    (fun j z => by
      fin_cases j
      · rfl
      · exact hA' z
      · exact congrArg (· ^ 2) (hA' z))
    (fun j => by
      fin_cases j
      · exact P.one_mem
      · exact hA
      · exact P.pow_mem hA 2) f'
    (fun g h₁ h₂ => hP g h₁ fun w hw hfw => h₂ w hw fun z => by
      change slab (φ (z + w)) * (f : E → ℝ) (z + w) = slab (φ z) * (f : E → ℝ) z
      rw [map_add, hw, add_zero, hfw])
    (-(1 / 4)) (1 / 4) (∫ t in I₀, joinedLinearBaseParabola t ^ n)⁻¹ n
  refine ⟨s, hs, fun x hx => (hn x hx).congr_nhds ?_⟩
  have hopen : ∀ᶠ y in 𝓝 x, |φ y| < 1 / 16 :=
    (φ.continuous.abs.continuousAt).eventually (gt_mem_nhds (hKφ x hx))
  filter_upwards [hopen] with y hy
  have h₁ : (f' : E → ℝ) y = (f : E → ℝ) y := by
    change slab (φ y) * (f : E → ℝ) y = _
    rw [slab_eq_one hy.le, one_mul]
  rw [h₁, h, joinedLinearBaseAverage_support hφ n (fun z hz => ?_) (hy.trans (by norm_num))]
  change slab (φ z) * (f : E → ℝ) z = 0
  rw [slab_eq_zero hz, zero_mul]

/-- The step for a coordinate on the line. -/
private theorem mem_closure_line (hφ : φ e = 1) {A : joinedSmoothAlgebra E} (hA : A ∈ P)
    (hA' : ∀ z, (A : E → ℝ) z = φ z) {f : joinedSmoothAlgebra E}
    (hP : ∀ g : joinedSmoothAlgebra E, (∀ (t : ℝ) z, (g : E → ℝ) (z + t • e) = (g : E → ℝ) z) →
      (∀ w, φ w = 0 → (∀ z, (f : E → ℝ) (z + w) = (f : E → ℝ) z) →
        ∀ z, (g : E → ℝ) (z + w) = (g : E → ℝ) z) →
      g ∈ joinedLinearBaseClosure (Subalgebra.toSubmodule P)) :
    f ∈ joinedLinearBaseClosure (Subalgebra.toSubmodule P) := by
  refine joinedLinearBaseClosure_le le_rfl fun K hK m δ hδ => ?_
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn φ.continuous.continuousOn
  let r : ℝ := 32 * (|M| + 1)
  have hr : 0 < r := by positivity
  refine exists_near_line (φ := r⁻¹ • φ) (e := r • e) (A := r⁻¹ • A) ?_ (P.smul_mem hA _)
    (fun z => ?_) f (fun g h₁ h₂ => hP g (fun t z => ?_) fun w hw => h₂ w ?_) hK (fun z hz => ?_) m
        hδ
  · change r⁻¹ * φ (r • e) = 1
    rw [map_smul, hφ, smul_eq_mul, mul_one, inv_mul_cancel₀ hr.ne']
  · change r⁻¹ * (A : E → ℝ) z = r⁻¹ * φ z
    rw [hA']
  · have h₃ := h₁ (t * r⁻¹) z
    rwa [smul_smul, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one] at h₃
  · change r⁻¹ * φ w = 0
    rw [hw, mul_zero]
  · change |r⁻¹ * φ z| < 1 / 16
    have h₃ : |φ z| ≤ |M| := (hM z hz).trans (le_abs_self M)
    rw [abs_mul, abs_of_pos (inv_pos.2 hr), inv_mul_lt_iff₀ hr]
    change |φ z| < 32 * (|M| + 1) * (1 / 16)
    linarith [abs_nonneg M]

end Step

/-- Proposition 5.3, step 1 of the proof (density of the sources): smooth functions with period one
in some coordinates are limits, with all derivatives on compact sets, of elements of every algebra
which contains the other coordinates and the cosines and sines of the periodic coordinates. -/
theorem mem_joinedLinearBaseClosure_of_periodic {J : Type*} [Fintype J] [DecidableEq J]
    {P : Subalgebra ℝ (joinedSmoothAlgebra E)} (φ : J → E →L[ℝ] ℝ) (e : J → E)
    (hdual : ∀ i j, φ i (e j) = if i = j then 1 else 0) (htotal : ∀ z, z = ∑ j, φ j z • e j)
    (per : J → Prop) (hper : ∀ j, per j → ∃ C ∈ P, ∃ S ∈ P,
      (∀ z, (C : E → ℝ) z = Real.cos (2 * Real.pi * φ j z)) ∧
        ∀ z, (S : E → ℝ) z = Real.sin (2 * Real.pi * φ j z))
    (hline : ∀ j, ¬ per j → ∃ A ∈ P, ∀ z, (A : E → ℝ) z = φ j z) {f : joinedSmoothAlgebra E}
    (hf : ∀ j, per j → ∀ z, (f : E → ℝ) (z + e j) = (f : E → ℝ) z) :
    f ∈ joinedLinearBaseClosure (Subalgebra.toSubmodule P) := by
  suffices h : ∀ (A : Finset J) (f : joinedSmoothAlgebra E),
      (∀ j, per j → ∀ z, (f : E → ℝ) (z + e j) = (f : E → ℝ) z) →
      (∀ j, j ∉ A → ∀ (t : ℝ) z, (f : E → ℝ) (z + t • e j) = (f : E → ℝ) z) →
      f ∈ joinedLinearBaseClosure (Subalgebra.toSubmodule P) from
    h Finset.univ f hf fun j hj => absurd (Finset.mem_univ j) hj
  intro A
  induction A using Finset.induction_on with
  | empty =>
    intro f _ hinv
    have hconst (z : E) : (f : E → ℝ) z = (f : E → ℝ) 0 := by
      have h (s : Finset J) : (f : E → ℝ) (0 + ∑ j ∈ s, φ j z • e j) = (f : E → ℝ) 0 := by
        induction s using Finset.induction_on with
        | empty => rw [Finset.sum_empty, add_zero]
        | insert i s hi ih =>
          rw [Finset.sum_insert hi, add_comm (φ i z • e i), ← add_assoc,
            hinv i (Finset.notMem_empty i), ih]
      rw [htotal z, ← h Finset.univ, zero_add]
    have h : f = algebraMap ℝ (joinedSmoothAlgebra E) ((f : E → ℝ) 0) := Subtype.ext (funext hconst)
    rw [h]
    exact le_joinedLinearBaseClosure _ (P.algebraMap_mem _)
  | insert i A hi ih =>
    intro f hf hinv
    have hφ : φ i (e i) = 1 := by rw [hdual, ite_eq_left rfl]
    have hP (g : joinedSmoothAlgebra E)
        (h₁ : ∀ (t : ℝ) z, (g : E → ℝ) (z + t • e i) = (g : E → ℝ) z)
        (h₂ : ∀ w, φ i w = 0 → (∀ z, (f : E → ℝ) (z + w) = (f : E → ℝ) z) →
          ∀ z, (g : E → ℝ) (z + w) = (g : E → ℝ) z) :
        g ∈ joinedLinearBaseClosure (Subalgebra.toSubmodule P) := by
      refine ih g (fun j hj z => ?_) fun j hj t z => ?_
      · by_cases hij : i = j
        · have h₃ := h₁ 1 z
          rwa [one_smul, hij] at h₃
        · exact h₂ (e j) (by rw [hdual, ite_eq_right hij]) (hf j hj) z
      · by_cases hij : i = j
        · rw [← hij]
          exact h₁ t z
        · refine h₂ (t • e j) (by rw [map_smul, hdual, ite_eq_right hij, smul_zero])
            (hinv j (fun h => ?_) t) z
          rcases Finset.mem_insert.1 h with h | h
          · exact hij h.symm
          · exact hj h
    by_cases hj : per i
    · obtain ⟨C, hC, S, hS, hC', hS'⟩ := hper i hj
      exact mem_closure_periodic hφ hC hS hC' hS' (hf i hj) hP
    · obtain ⟨B, hB, hB'⟩ := hline i hj
      exact mem_closure_line hφ hB hB' hP

end NLW
