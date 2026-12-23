module

public import NLW.Angular.TraceAtOne
public import NLW.Angular.AdjustedUniform

import Mathlib.Tactic.Positivity

/-! # Uniform endpoint bounds for the adjusted spherical heat equation -/

public section

open Function MeasureTheory Set
open scoped ContDiff

namespace NLW

/-- Lemma 3.8 at the scales of the paper: a smooth rapidly decaying source and a smooth
cell-balanced target give an adjusted heat solution whose trace discrepancy at time one is bounded
uniformly by the specified finite source and target word bounds. The same estimate holds at the base
time. -/
theorem exists_angularHeatAdjusted_trace_bound :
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
              (∀ v : List (Fin 3 × Fin 3), v.length ≤ w.length + 2 → ∀ z : UnitSphere,
                |scaledSphereWord J v (fun y => F (y : Space)) z| ≤ M) →
              (∀ v : List (Fin 3 × Fin 3), v.length ≤ w.length + 4 → ∀ t ≥ a, ∀ z : UnitSphere,
                |scaledSphereWord J v (fun y => f t (y : Space)) z| ≤ M * ((1 + t) ^ 2)⁻¹) →
              ∀ y : UnitSphere,
                let E := fun t => scaledSphereWord J w
                  (fun z => F (z : Space) - (J ^ 2)⁻¹ * sphereLaplacian (H t) z) y
                |E a| ≤ C * M * ε ^ (1 / 256 : ℝ) ∧ |E 1| ≤ C * M * ε ^ (1 / 256 : ℝ) := by
  obtain ⟨C, hC, htrace⟩ := exists_angularHeatAdjusted_trace_at_one
  obtain ⟨K₁, _, hinv⟩ := exists_abs_scaledSphereWord_heat_solution_le 0
  obtain ⟨K₂, _, htime⟩ := exists_abs_time_deriv_angularHeatAdjusted_word_le_of_scaledSphereSourceDecay_on_Icc
  let K := max 1 (max K₁ K₂)
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C * K, mul_pos hC hK, ?_⟩
  intro ε J r hε hε₁ D D₁ a hD₁ hJ n hn p S hgeom f F hf hF hdec hmean
  obtain ⟨U, hU, hext, hsolve, hrot, hbound⟩ :=
    htrace (ε := ε) hε hε₁ hD₁ hJ hn hgeom hf hF hdec hmean
  refine ⟨U, hU, hext, hsolve, hrot, ?_⟩
  intro w M hM htarget hsource y E
  obtain ⟨hD, _, ha, ha₁, hb⟩ := trace_scales_bounds hε hε₁
  have hD' : 1 ≤ D := hD
  have hJpos : 0 < J := by linarith only [hD', hD₁, hJ]
  have hM' : 0 ≤ K * M := mul_nonneg hK.le hM
  have hMK : M ≤ K * M := le_mul_of_one_le_left hM (le_max_left _ _)
  have hsourceAmbient (v : List (Fin 3 × Fin 3)) (hv : v.length ≤ w.length + 4)
      (t : ℝ) (ht : a ≤ t) (z : UnitSphere) :
      |scaledAngularWord J v (f t) (z : Space)| ≤ M * ((1 + t) ^ 2)⁻¹ := by
    have hslice : ContDiff ℝ ∞ (f t) := hf.comp (contDiff_const.prodMk contDiff_id)
    simpa only [scaledSphereWord_restrict J v hslice] using hsource v hv t ht z
  have htargetAmbient (v : List (Fin 3 × Fin 3)) (hv : v.length ≤ w.length + 2) (z : UnitSphere) :
      |scaledAngularWord J v F (z : Space)| ≤ M := by
    simpa only [scaledSphereWord_restrict J v hF] using htarget v hv z
  have htarget₀ (z : UnitSphere) : |F (z : Space)| ≤ K * M :=
    (htarget [] (by simp) z).trans hMK
  have htail : w.tail.length ≤ w.length + 2 := by
    cases w with
    | nil => simp
    | cons ij v =>
      change v.length ≤ v.length + 1 + 2
      omega
  have htargetTail (z : UnitSphere) :
      |scaledSphereWord J w.tail (fun u => F (u : Space)) z| ≤ K * M :=
    (htarget w.tail htail z).trans hMK
  have hbase (z : UnitSphere) :
      |scaledSphereWord J w (angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a f a) z| ≤ K * M := by
    have hh := hinv hf hJpos ha hb zero_lt_one hb hdec le_rfl w
      (by simpa only [div_one, Nat.zero_add] using hsource w (Nat.le_add_right _ _)) z
    have h' : |scaledSphereWord J w (angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a f a) z| ≤ K₁ * M := by
      simpa only [mul_one, pow_zero, inv_one] using hh
    exact h'.trans (mul_le_mul_of_nonneg_right ((le_max_left K₁ K₂).trans (le_max_right _ _)) hM)
  have hd (ij : Fin 3 × Fin 3) := htime hf hF hU hJpos ha ha₁ hb hM hdec hext
    (w ++ [ij, ij])
    (htargetAmbient (w ++ [ij, ij]) (by simp))
    (fun v hv => hsourceAmbient v (by simpa only [List.length_append, List.length_cons, List.length_nil,
      Nat.zero_add, Nat.add_assoc, Nat.reduceAdd] using hv)) y
  choose d hd hdb using hd
  have hdb' (ij : Fin 3 × Fin 3) (t : ℝ) (ht : t ∈ Icc a 1) : |d ij t| ≤ K * M :=
    (hdb ij t ht).trans (mul_le_mul_of_nonneg_right ((le_max_right K₁ K₂).trans (le_max_right _ _)) hM)
  obtain ⟨hinit, hend⟩ := hbound w hM' htarget₀ htargetTail hbase y
  exact ⟨by simpa only [mul_assoc] using hinit, by simpa only [mul_assoc] using hend hd hdb'⟩

end NLW
