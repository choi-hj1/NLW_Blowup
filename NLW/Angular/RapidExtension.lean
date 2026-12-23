module

public import NLW.Angular.AdaptiveIteration
public import NLW.Angular.TimeWordDecay

import NLW.Angular.RotationJets
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.OfFn

/-! # Rapid ambient extensions of spherical backgrounds

Mixed time and rotation bounds on the sphere give rapid joint jets for a
single ambient representative, which can be restricted to every cutoff chart.
-/

public section

open Set
open scoped BigOperators ContDiff

namespace NLW

/-- A background with rapid joint jets at unit vectors gives a cutoff profile
of polynomial time growth in every projection chart. -/
theorem InwardSmoothBackground.hasPolynomialTimeGrowth_chart_of_rapid {a J B C : ℝ}
    {G : InwardSmoothBackground a}
    (hG : HasRapidTimeJets a (Metric.sphere 0 1) (fun z ↦ (G.value z : ℂ)))
    (p : UnitSphere) (hB : 0 < B) (hBC : B < C) (hCJ : C < J) :
    SlowProfile.HasPolynomialTimeGrowth (G.chart p hB hBC hCJ) := by
  classical
  change SlowProfile.HasPolynomialTimeGrowth
    (inwardBackgroundProfile p hB hBC hCJ G.value G.smooth)
  apply hasPolynomialTimeGrowth_inwardBackgroundProfile
  intro n
  choose M hM hjet using (hG 0).2
  let A := ∑ i ∈ Finset.range (n + 1), M i
  refine ⟨A, 0, Finset.sum_nonneg (fun i _ ↦ hM i), ?_⟩
  intro i hi z hz
  have hJ : 0 < J := (hB.trans hBC).trans hCJ
  have hx : J⁻¹ • frameChart p J z.val.2 ∈ Metric.sphere (0 : Space) 1 := by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hJ),
      norm_frameChart p (hz.trans hCJ.le), inv_mul_cancel₀ hJ.ne']
  have hs : UniqueDiffOn ℝ (Ici a ×ˢ (univ : Set Space)) :=
    (uniqueDiffOn_Ici a).prod uniqueDiffOn_univ
  have hmem : (z.val.1, J⁻¹ • frameChart p J z.val.2) ∈ Ici a ×ˢ (univ : Set Space) :=
    ⟨z.property.1, mem_univ _⟩
  have hbnd := hjet i z.val.1 z.property.1 _ hx
  change ‖iteratedFDerivWithin ℝ i (Complex.ofRealLI ∘ G.value) _ _‖ ≤ _ at hbnd
  rw [Complex.ofRealLI.norm_iteratedFDerivWithin_comp_left (G.smooth _ hmem)
    hs hmem (by simp)] at hbnd
  simp only [zpow_zero, pow_zero, mul_one] at hbnd ⊢
  exact hbnd.trans (Finset.single_le_sum (fun k _ ↦ hM k)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))

private theorem scaled_time_weight_le {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) (j : ℕ) :
    ((1 + t / b) ^ j)⁻¹ ≤ (max 1 b) ^ j * ((1 + t) ^ j)⁻¹ := by
  have hD : 1 ≤ max 1 b := le_max_left _ _
  have ht' : 0 ≤ t / b := div_nonneg ht hb.le
  have hbase : 1 + t ≤ max 1 b * (1 + t / b) := by
    rw [mul_add, mul_one]
    apply add_le_add hD
    calc
      t = b * (t / b) := by rw [mul_comm, div_mul_cancel₀ _ hb.ne']
      _ ≤ max 1 b * (t / b) := mul_le_mul_of_nonneg_right (le_max_right _ _) ht'
  have hpow := pow_le_pow_left₀ (add_nonneg zero_le_one ht) hbase j
  rw [mul_pow] at hpow
  apply (le_mul_inv_iff₀ (pow_pos (zero_lt_one.trans_le
    (le_add_of_nonneg_right ht)) j)).2
  rw [mul_comm ((1 + t / b) ^ j)⁻¹]
  exact (mul_inv_le_iff₀ (pow_pos (zero_lt_one.trans_le
    (le_add_of_nonneg_right ht')) j)).2 hpow

/-- A smooth spherical datum with rapid bounds on its mixed time and scaled
rotation derivatives has an ambient representative with rapid joint jets at
unit vectors. The same representative gives polynomial growth in all cutoff
charts. The original smooth representative is used only through its trace
and smoothness on the closed slab. -/
theorem exists_inwardSmoothBackground_of_mixed_rotation_jet_decay
    {a R b : ℝ} {u : ℝ → UnitSphere → ℝ} {F : ℝ × Space → ℝ}
    (ha : 0 ≤ a) (hR : 1 ≤ R) (hb : 0 < b)
    (hF : ContDiffOn ℝ ∞ F (Ici a ×ˢ (univ : Set Space)))
    (htrace : ∀ t ≥ a, ∀ x : UnitSphere, F (t, x) = u t x)
    (hdec : ∀ (m j : ℕ) (w : List (Fin 3 × Fin 3)),
      ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ a, ∀ x : UnitSphere,
        |iteratedDerivWithin m (fun s ↦ scaledSphereWord R w (u s) x) (Ici a) t| ≤
          M * ((1 + t / b) ^ j)⁻¹) :
    ∃ G : InwardSmoothBackground a,
      (∀ t ≥ a, ∀ x : UnitSphere, G.value (t, x) = u t x) ∧
      HasRapidTimeJets a (Metric.sphere 0 1) (fun z ↦ (G.value z : ℂ)) ∧
      ∀ {J B C : ℝ} (p : UnitSphere) (hB : 0 < B) (hBC : B < C) (hCJ : C < J),
        SlowProfile.HasPolynomialTimeGrowth (G.chart p hB hBC hCJ) := by
  classical
  obtain ⟨C, hC, hExt⟩ := exists_sphere_extension_with_mixed_rotation_jet_bounds
  obtain ⟨E, hE, he, hjet⟩ := hExt hR hF htrace
  let G : InwardSmoothBackground a := ⟨E, hE⟩
  have hs : UniqueDiffOn ℝ (Ici a ×ˢ (univ : Set Space)) :=
    (uniqueDiffOn_Ici a).prod uniqueDiffOn_univ
  have hrapid (n j : ℕ) :
      ∃ A : ℝ, 0 ≤ A ∧ ∀ t ≥ a, ∀ x ∈ Metric.sphere (0 : Space) 1,
        ‖iteratedFDerivWithin ℝ n (fun z ↦ (G.value z : ℂ)) (Ici a ×ˢ univ) (t, x)‖ ≤
          A * ((1 + t) ^ j)⁻¹ := by
    choose M hM hbound using fun m w ↦ hdec m j w
    let ι := Fin (n + 1) × (Σ k : Fin (n + 1), Fin k.val → Fin 3 × Fin 3)
    let K : ι → ℝ := fun q ↦ M q.1.val (List.ofFn q.2.2)
    let A := ∑ q : ι, K q
    have hK (q : ι) : 0 ≤ K q := hM _ _
    have hA : 0 ≤ A := Finset.sum_nonneg (fun q _ ↦ hK q)
    let L := A * (max 1 b) ^ j
    have hL : 0 ≤ L :=
      mul_nonneg hA (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
    have hCR : 0 ≤ C n * R ^ n := mul_nonneg (hC n) (pow_nonneg (zero_le_one.trans hR) _)
    refine ⟨C n * R ^ n * L, mul_nonneg hCR hL, fun t ht x hx ↦ ?_⟩
    have ht₀ := ha.trans ht
    have hW : 0 ≤ ((1 + t) ^ j)⁻¹ :=
      inv_nonneg.mpr (pow_nonneg (add_nonneg zero_le_one ht₀) _)
    have hmem : (t, x) ∈ Ici a ×ˢ (univ : Set Space) := ⟨ht, mem_univ _⟩
    change ‖iteratedFDerivWithin ℝ n (Complex.ofRealLI ∘ E) _ _‖ ≤ _
    rw [Complex.ofRealLI.norm_iteratedFDerivWithin_comp_left (hE _ hmem) hs hmem (by simp)]
    have hwords (m : ℕ) (w : List (Fin 3 × Fin 3)) (hw : m + w.length ≤ n) :
        |iteratedDerivWithin m (fun s ↦ scaledSphereWord R w (u s) ⟨x, hx⟩) (Ici a) t| ≤
          L * ((1 + t) ^ j)⁻¹ := by
      let q : ι := (⟨m, Nat.lt_succ_of_le ((Nat.le_add_right m w.length).trans hw)⟩,
        ⟨⟨w.length, Nat.lt_succ_of_le ((Nat.le_add_left w.length m).trans hw)⟩, w.get⟩)
      have hq : K q = M m w := by
        change M m (List.ofFn w.get) = M m w
        rw [List.ofFn_get]
      have hm : M m w ≤ A := hq ▸ Finset.single_le_sum (fun p _ ↦ hK p) (Finset.mem_univ q)
      calc
        _ ≤ M m w * ((1 + t / b) ^ j)⁻¹ := hbound m w t ht ⟨x, hx⟩
        _ ≤ M m w * ((max 1 b) ^ j * ((1 + t) ^ j)⁻¹) :=
          mul_le_mul_of_nonneg_left (scaled_time_weight_le hb ht₀ j) (hM m w)
        _ ≤ A * ((max 1 b) ^ j * ((1 + t) ^ j)⁻¹) :=
          mul_le_mul_of_nonneg_right hm
            (mul_nonneg (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _) hW)
        _ = _ := (mul_assoc _ _ _).symm
    exact (hjet n t ht ⟨x, hx⟩ (mul_nonneg hL hW) hwords).trans_eq
      (by ac_rfl)
  have hG : HasRapidTimeJets a (Metric.sphere 0 1) (fun z ↦ (G.value z : ℂ)) := by
    intro k
    refine ⟨Complex.ofRealCLM.contDiff.comp_contDiffOn hE, fun n ↦ ?_⟩
    cases k with
    | ofNat k =>
      obtain ⟨A, hA, hjet₀⟩ := hrapid n 0
      refine ⟨A, hA, fun t ht x hx ↦ (hjet₀ t ht x hx).trans ?_⟩
      simp only [pow_zero, inv_one, mul_one, Int.ofNat_eq_natCast, zpow_natCast]
      exact le_mul_of_one_le_right hA (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _)))
    | negSucc k =>
      obtain ⟨A, hA, hj⟩ := hrapid n (k + 1)
      exact ⟨A, hA, fun t ht x hx ↦ by
        simpa only [zpow_negSucc, abs_of_nonneg (ha.trans ht)] using hj t ht x hx⟩
  exact ⟨G, he, hG, fun p hB hBC hCJ ↦ G.hasPolynomialTimeGrowth_chart_of_rapid hG p hB hBC hCJ⟩

/-- A smooth real source with rapid joint jets has a spherical heat inverse
whose trace is realized by a rapid ambient background. Its cutoff
restrictions satisfy polynomial time growth in every projection chart. -/
theorem HasRapidTimeJets.exists_inwardSmoothBackground_angularHeatInverse
    {a J b : ℝ} {f : ℝ → Space → ℝ}
    (h : HasRapidTimeJets a (Metric.sphere 0 1) (fun z ↦ (f z.1 z.2 : ℂ)))
    (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (ha : 0 ≤ a) (hJ : 1 ≤ J) (hb : 1 ≤ b) :
    ∃ G : InwardSmoothBackground a,
      (∀ t ≥ a, ∀ x : UnitSphere, G.value (t, x) =
        angularHeatInverse (1 / (2 * J)) b a f t x) ∧
      HasRapidTimeJets a (Metric.sphere 0 1) (fun z ↦ (G.value z : ℂ)) ∧
      ∀ {J' B C : ℝ} (p : UnitSphere) (hB : 0 < B) (hBC : B < C) (hCJ : C < J'),
        SlowProfile.HasPolynomialTimeGrowth (G.chart p hB hBC hCJ) := by
  have hJ₀ := zero_lt_one.trans_le hJ
  have hb₀ := zero_lt_one.trans_le hb
  have hdec : HasScaledSphereSourceDecay J a b f := by
    simpa only [Complex.reCLM_apply, Complex.ofReal_re] using
      h.hasScaledSphereSourceDecay hJ₀ ha hb₀ Complex.reCLM
  obtain ⟨F, hF, htrace⟩ :=
    exists_contDiffOn_angularHeatInverse_joint_extension hf hJ₀ ha hb hb₀ le_rfl hdec
  exact exists_inwardSmoothBackground_of_mixed_rotation_jet_decay ha hJ hb₀ hF htrace
    (h.exists_abs_iteratedDerivWithin_scaledSphereWord_angularHeatInverse_le hf hJ₀ ha hb)

end NLW
