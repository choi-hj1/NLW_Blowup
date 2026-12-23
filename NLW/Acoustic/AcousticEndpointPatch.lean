module

public import NLW.Acoustic.AcousticEndpointLinearization
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cutoffs for the corrected acoustic endpoint

The radial blend and the departure taper are fixed before taking the endpoint
variation. The estimates below use coordinate graph derivatives through two
orders above the coefficient order.
-/

public section

open Set Filter
open scoped Topology ContDiff BigOperators

namespace NLW

/-- A smooth increasing transition from zero through `a` to one from `b` on. -/
@[expose] noncomputable def acousticRamp (a b t : ℝ) : ℝ :=
  Real.smoothTransition ((t - a) / (b - a))

/-- The transition is zero on its lower plateau. -/
theorem acousticRamp_eq_zero {a b t : ℝ} (hab : a < b) (ht : t ≤ a) :
    acousticRamp a b t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ht) (sub_pos.mpr hab).le)

/-- The transition is one on its upper plateau. -/
theorem acousticRamp_eq_one {a b t : ℝ} (hab : a < b) (ht : b ≤ t) :
    acousticRamp a b t = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr hab)).2 (by linarith))

/-- Smoothness on the entire radial line, including both ends of the transition. -/
theorem contDiff_acousticRamp (a b : ℝ) : ContDiff ℝ ∞ (acousticRamp a b) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The interior prescription has full weight from `1.3 K` on and zero
weight through `1.1 K`. The outer prescription uses the complementary weight. -/
@[expose] noncomputable def acousticInteriorBlend (K κ : ℝ) : ℝ :=
  acousticRamp (11 * K / 10) (13 * K / 10) κ

/-- Cutoff for the change of linearization. It tapers to zero within the
artificial interval, preserving a neighborhood of the departure graph. -/
@[expose] noncomputable def acousticDepartureCutoff (r₁ r : ℝ) : ℝ :=
  1 - acousticRamp (r₁ + 1 / 8) (r₁ + 1 / 4) r

/-- The cutoff leaves the endpoint correction exact through a positive
distance past the initial graph. -/
theorem acousticDepartureCutoff_eq_one {r₁ r : ℝ} (h : r ≤ r₁ + 1 / 8) :
    acousticDepartureCutoff r₁ r = 1 := by
  rw [acousticDepartureCutoff, acousticRamp_eq_zero (by linarith) h, sub_zero]

/-- The endpoint correction vanishes at and past the end of the original
interval of exactness. -/
theorem acousticDepartureCutoff_eq_zero {r₁ r : ℝ} (h : r₁ + 1 / 4 ≤ r) :
    acousticDepartureCutoff r₁ r = 0 := by
  rw [acousticDepartureCutoff, acousticRamp_eq_one (by linarith) h, sub_self]

/-- The fixed departure cutoff is smooth through both plateaus. -/
theorem contDiff_acousticDepartureCutoff (r₁ : ℝ) :
    ContDiff ℝ ∞ (acousticDepartureCutoff r₁) :=
  contDiff_const.sub (contDiff_acousticRamp _ _)

/-- On the overlap, the interior weight vanishes on the outer side. -/
theorem acousticInteriorBlend_eq_zero {K κ : ℝ} (hK : 0 < K) (h : κ ≤ 11 * K / 10) :
    acousticInteriorBlend K κ = 0 :=
  acousticRamp_eq_zero (by linarith) h

/-- On the overlap, the interior weight equals one on the ball side. -/
theorem acousticInteriorBlend_eq_one {K κ : ℝ} (hK : 0 < K) (h : 13 * K / 10 ≤ κ) :
    acousticInteriorBlend K κ = 1 :=
  acousticRamp_eq_one (by linarith) h

/-- The interior and outer weights lie in the unit interval and sum to one. -/
theorem acousticInteriorBlend_partition (K κ : ℝ) :
    acousticInteriorBlend K κ ∈ Icc (0 : ℝ) 1 ∧
    1 - acousticInteriorBlend K κ ∈ Icc (0 : ℝ) 1 ∧
    acousticInteriorBlend K κ + (1 - acousticInteriorBlend K κ) = 1 := by
  have h₀ : 0 ≤ acousticInteriorBlend K κ := Real.smoothTransition.nonneg _
  have h₁ : acousticInteriorBlend K κ ≤ 1 := Real.smoothTransition.le_one _
  exact ⟨⟨h₀, h₁⟩, ⟨sub_nonneg.mpr h₁, sub_le_self _ h₀⟩, by ring⟩

/-- The large radial coefficient uses the original incident cutoff. -/
@[expose] noncomputable def acousticIncidentCutoff (ε κ : ℝ) : ℝ :=
  acousticRamp (1 - ε ^ (1 / 8 : ℝ)) (1 - ε ^ (1 / 8 : ℝ) / 2) κ

/-- The large radial coefficient stays fixed when the endpoint changes. -/
@[expose] noncomputable def acousticIncidentPrincipal (ε κ Rb Ra : ℝ) : ℝ :=
  acousticIncidentCutoff ε κ * (Rb⁻¹ - Ra⁻¹)

section Chart

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The coordinate graph jet, with the product norm on the operator spaces. -/
abbrev AcousticRawJet (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (E →L[ℝ] ℝ) × (E →L[ℝ] (E →L[ℝ] ℝ))

/-- A linear frame map, formed using the normed topologies on its two spaces. -/
abbrev AcousticJetFrame (J P : Type) [NormedAddCommGroup J] [NormedSpace ℝ J]
    [NormedAddCommGroup P] [NormedSpace ℝ P] := J →L[ℝ] P

/-- Read the coordinate derivatives in a prescribed frame. Connection terms
and the fixed doubling of the scaled radial derivatives are linear in the jet. -/
@[expose] noncomputable def acousticFramedJet
    (A : E → AcousticJetFrame (AcousticRawJet E) P) (g : E → ℝ) (x : E) : P :=
  A x (fderiv ℝ g x, fderiv ℝ (fderiv ℝ g) x)

/-- Simultaneous bounds for a fixed smooth chart function on a compact chart
set, in all orders through `k`. -/
theorem exists_uniform_acoustic_chart_bound (k : ℕ) {U S : Set E}
    (hU : IsOpen U) (hS : IsCompact S) (hSU : S ⊆ U)
    {f : E → P} (hf : ContDiffOn ℝ ∞ f U) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ S, ∀ j ≤ k, ‖iteratedFDeriv ℝ j f x‖ ≤ B := by
  have ho : ∀ j ≤ k, ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ S,
      ‖iteratedFDeriv ℝ j f x‖ ≤ B := by
    intro j _
    have hcont : ContinuousOn (fun x => ‖iteratedFDeriv ℝ j f x‖) S := by
      have he : Set.EqOn (iteratedFDerivWithin ℝ j f U) (iteratedFDeriv ℝ j f) U :=
        fun x hx => iteratedFDerivWithin_of_isOpen _ hU hx
      exact ((hf.continuousOn_iteratedFDerivWithin (m := j) (by simp) hU.uniqueDiffOn).congr
        he.symm).norm.mono hSU
    obtain ⟨b, hb⟩ := (hS.image_of_continuousOn hcont).bddAbove
    exact ⟨max b 0, le_max_right _ _, fun x hx =>
      (hb ⟨x, hx, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨B, hB, hb⟩ := exists_uniform_acoustic_jet_bound ho
    (fun _ _ _ _ hCC' hj x hx => (hj x hx).trans hCC')
  exact ⟨B, hB, fun x hx j hj => hb j hj x hx⟩

private theorem contDiffOn_acousticRawJet {U : Set E} (hU : IsOpen U)
    {g : E → ℝ} {k : ℕ} (hg : ContDiffOn ℝ (k + 2 : ℕ) g U) :
    ContDiffOn ℝ (k : ℕ) (fun y => (fderiv ℝ g y, fderiv ℝ (fderiv ℝ g) y)) U := by
  have h₁ : ContDiffOn ℝ (k + 1 : ℕ) (fderiv ℝ g) U :=
    hg.fderiv_of_isOpen hU (by exact_mod_cast (le_rfl : k + 1 + 1 ≤ k + 2))
  have h₂ : ContDiffOn ℝ (k : ℕ) (fderiv ℝ (fderiv ℝ g)) U :=
    h₁.fderiv_of_isOpen hU (by exact_mod_cast (le_rfl : k + 1 ≤ k + 1))
  exact (h₁.of_le (Nat.cast_le.mpr (Nat.le_succ k))).prodMk h₂

private theorem contDiffOn_acousticFramedJet {U : Set E} (hU : IsOpen U)
    {A : E → AcousticJetFrame (AcousticRawJet E) P} {g : E → ℝ} {k : ℕ}
    (hA : ContDiffOn ℝ ∞ A U) (hg : ContDiffOn ℝ (k + 2 : ℕ) g U) :
    ContDiffOn ℝ (k : ℕ) (acousticFramedJet A g) U :=
  (hA.of_le (by simp)).clm_apply (contDiffOn_acousticRawJet hU hg)

/-- A bound for all derivatives of the frame through order `k` transfers
coordinate graph bounds to frame bounds, with explicit factor `2 ^ k * M`. -/
theorem norm_iteratedFDeriv_acousticFramedJet_le {U : Set E} (hU : IsOpen U)
    {x : E} (hx : x ∈ U) {A : E → AcousticJetFrame (AcousticRawJet E) P} {g : E → ℝ}
    {k : ℕ} (hA : ContDiffOn ℝ ∞ A U) (hg : ContDiffOn ℝ (k + 2 : ℕ) g U)
    {M D : ℝ} (hD : 0 ≤ D)
    (hM : ∀ j ≤ k, ‖iteratedFDeriv ℝ j A x‖ ≤ M)
    (hjet : ∀ j ≤ k + 2, ‖iteratedFDeriv ℝ j g x‖ ≤ D) :
    ‖iteratedFDeriv ℝ k (acousticFramedJet A g) x‖ ≤ (2 : ℝ) ^ k * M * D := by
  have hraw := contDiffOn_acousticRawJet hU hg
  have he := norm_iteratedFDerivWithin_clm_apply
    (hA.of_le (by simp : (k : ℕ∞ω) ≤ ∞)) hraw hU.uniqueDiffOn hx le_rfl
  simp only [iteratedFDerivWithin_of_isOpen _ hU hx] at he
  refine he.trans ?_
  have hle : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
      ‖iteratedFDeriv ℝ i A x‖ * ‖iteratedFDeriv ℝ (k - i)
        (fun y => (fderiv ℝ g y, fderiv ℝ (fderiv ℝ g) y)) x‖) ≤
      (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i A x‖) * D := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have hj : k - i ≤ k := Nat.sub_le _ _
    have hrawj := norm_iteratedFDeriv_acoustic_graph_jet (k - i)
      ((hg.contDiffAt (hU.mem_nhds hx)).of_le
        (Nat.cast_le.mpr (Nat.add_le_add_right hj 2)))
    rw [hrawj]
    exact mul_le_mul_of_nonneg_left (max_le (hjet _ (by omega)) (hjet _ (by omega)))
      (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
  refine hle.trans ?_
  apply mul_le_mul_of_nonneg_right _ hD
  calc
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * M :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        (hM i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (Nat.cast_nonneg _)
    _ = (2 : ℝ) ^ k * M := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]
      norm_num

/-- The difference estimate uses derivatives of the graph difference, with
the same fixed frame and the same loss of two graph derivatives. -/
theorem norm_iteratedFDeriv_acousticFramedJet_sub_le {U : Set E} (hU : IsOpen U)
    {x : E} (hx : x ∈ U) {A : E → AcousticJetFrame (AcousticRawJet E) P} {g g₀ : E → ℝ}
    {k : ℕ} (hA : ContDiffOn ℝ ∞ A U)
    (hg : ContDiffOn ℝ (k + 2 : ℕ) g U) (hg₀ : ContDiffOn ℝ (k + 2 : ℕ) g₀ U)
    {M D : ℝ} (hD : 0 ≤ D)
    (hM : ∀ j ≤ k, ‖iteratedFDeriv ℝ j A x‖ ≤ M)
    (hjet : ∀ j ≤ k + 2, ‖iteratedFDeriv ℝ j (g - g₀) x‖ ≤ D) :
    ‖iteratedFDeriv ℝ k (acousticFramedJet A g - acousticFramedJet A g₀) x‖ ≤
      (2 : ℝ) ^ k * M * D := by
  have hh := acoustic_graph_frame_sub_eventuallyEq
    ((hg.contDiffAt (hU.mem_nhds hx)).of_le (by exact_mod_cast (show 2 ≤ k + 2 by omega)))
    ((hg₀.contDiffAt (hU.mem_nhds hx)).of_le (by exact_mod_cast (show 2 ≤ k + 2 by omega))) A
  have he : (acousticFramedJet A g - acousticFramedJet A g₀) =ᶠ[𝓝 x]
      acousticFramedJet A (g - g₀) := hh
  rw [(he.iteratedFDeriv ℝ k).self_of_nhds]
  exact norm_iteratedFDeriv_acousticFramedJet_le hU hx hA (hg.sub hg₀) hD hM hjet

private theorem pair_chart_bound {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {f : E → P} {g : E → Q} {x : E} {j : ℕ} {B : ℝ}
    (hf : ContDiffAt ℝ (j : ℕ) f x) (hg : ContDiffAt ℝ (j : ℕ) g x)
    (hfb : ‖iteratedFDeriv ℝ j f x‖ ≤ B) (hgb : ‖iteratedFDeriv ℝ j g x‖ ≤ B) :
    ‖iteratedFDeriv ℝ j (fun y => (f y, g y)) x‖ ≤ B := by
  rw [iteratedFDeriv_prodMk hf hg le_rfl, ContinuousMultilinearMap.opNorm_prod]
  exact max_le hfb hgb

private theorem zero_chart_bound {x : E} {j : ℕ} {D : ℝ} (hD : 0 ≤ D) :
    ‖iteratedFDeriv ℝ j (0 : E → ℝ) x‖ ≤ D := by
  by_cases hj : j = 0
  · subst j
    simpa only [norm_iteratedFDeriv_zero, Pi.zero_apply, norm_zero] using hD
  · simpa only [show (0 : E → ℝ) = fun _ => 0 from rfl, iteratedFDeriv_const_of_ne hj,
      Pi.zero_apply, norm_zero] using hD

private theorem chart_transfer {U : Set E} (hU : IsOpen U)
    {x : E} (hx : x ∈ U) {A : E → AcousticJetFrame (AcousticRawJet E) P} {g g₀ : E → ℝ}
    {k : ℕ} (hA : ContDiffOn ℝ ∞ A U)
    (hg : ContDiffOn ℝ (k + 2 : ℕ) g U) (hg₀ : ContDiffOn ℝ (k + 2 : ℕ) g₀ U)
    {M B D : ℝ} (hM₀ : 0 ≤ M) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hM : ∀ j ≤ k, ‖iteratedFDeriv ℝ j A x‖ ≤ M)
    (hjet : ∀ j ≤ k + 2, ‖iteratedFDeriv ℝ j g x‖ ≤ B)
    (hjet₀ : ∀ j ≤ k + 2, ‖iteratedFDeriv ℝ j g₀ x‖ ≤ B)
    (hdiff : ∀ j ≤ k + 2, ‖iteratedFDeriv ℝ j (g - g₀) x‖ ≤ D) :
    ∀ j ≤ k,
      ‖iteratedFDeriv ℝ j (acousticFramedJet A g) x‖ ≤ (2 : ℝ) ^ k * M * B ∧
      ‖iteratedFDeriv ℝ j (acousticFramedJet A g₀) x‖ ≤ (2 : ℝ) ^ k * M * B ∧
      ‖iteratedFDeriv ℝ j (acousticFramedJet A g - acousticFramedJet A g₀) x‖ ≤
        (2 : ℝ) ^ k * M * D := by
  intro j hj
  have hm : (2 : ℝ) ^ j * M ≤ (2 : ℝ) ^ k * M :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hM₀
  have hframe i (hi : i ≤ j) := hM i (hi.trans hj)
  have hgraph i (hi : i ≤ j + 2) := hjet i (hi.trans (Nat.add_le_add_right hj 2))
  have hgraph₀ i (hi : i ≤ j + 2) := hjet₀ i (hi.trans (Nat.add_le_add_right hj 2))
  have hgraphd i (hi : i ≤ j + 2) := hdiff i (hi.trans (Nat.add_le_add_right hj 2))
  have hkj : ((j + 2 : ℕ) : ℕ∞ω) ≤ (k + 2 : ℕ) :=
    Nat.cast_le.mpr (Nat.add_le_add_right hj 2)
  have hgj := hg.of_le hkj
  have hg₀j := hg₀.of_le hkj
  exact ⟨(norm_iteratedFDeriv_acousticFramedJet_le hU hx hA hgj hB hframe hgraph).trans
      (mul_le_mul_of_nonneg_right hm hB),
    (norm_iteratedFDeriv_acousticFramedJet_le hU hx hA hg₀j hB hframe hgraph₀).trans
      (mul_le_mul_of_nonneg_right hm hB),
    (norm_iteratedFDeriv_acousticFramedJet_sub_le hU hx hA hgj hg₀j hD hframe hgraphd).trans
      (mul_le_mul_of_nonneg_right hm hD)⟩

end Chart

private theorem exists_uniform_fintype_order_bound {ι : Type} [Fintype ι] (k : ℕ)
    {Q : ι → ℕ → ℝ → Prop} (h : ∀ i j, j ≤ k → ∃ C, 0 ≤ C ∧ Q i j C)
    (hmono : ∀ i j C C', C ≤ C' → Q i j C → Q i j C') :
    ∃ C, 0 ≤ C ∧ ∀ i j, j ≤ k → Q i j C := by
  have hi (i : ι) : ∃ C, 0 ≤ C ∧ ∀ j ≤ k, Q i j C :=
    exists_uniform_acoustic_jet_bound (h i) (fun j _ => hmono i j)
  classical
  choose c hc hb using hi
  refine ⟨∑ i, c i, Finset.sum_nonneg (fun i _ => hc i), ?_⟩
  intro i j hj
  exact hmono i j _ _ (Finset.single_le_sum (fun t _ => hc t) (Finset.mem_univ i)) (hb i j hj)

/-- From `C^(k+2)` control of the two corrected graphs, obtain one interior
coefficient estimate through order `k`. The frame and cutoff are fixed on
the compact chart set. One constant works for every graph pair, point,
coefficient slot, damping and shift in the displayed ranges. -/
theorem exists_acoustic_interior_patch_bound {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ} (k : ℕ) (α : ℝ)
    {U S : Set E} (hU : IsOpen U) (hS : IsCompact S) (hSU : S ⊆ U)
    {A : E → AcousticJetFrame (AcousticRawJet E) (SeedFirstJet n × SeedHessianJet n)}
    (hA : ContDiffOn ℝ ∞ A U) {χ : E → ℝ} (hχ : ContDiffOn ℝ ∞ χ U)
    {B η : ℝ} (hB : 0 ≤ B) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g g₀ : E → ℝ} {D δ γ : ℝ},
      ContDiffOn ℝ (k + 2 : ℕ) g U → ContDiffOn ℝ (k + 2 : ℕ) g₀ U → 0 ≤ D → |δ| ≤ B → |γ| ≤ B →
      ∀ x ∈ S,
      let q := acousticFramedJet A g
      let q₀ := acousticFramedJet A g₀
      η ≤ seedSpacelike (q x).1 → η ≤ seedSpacelike (q₀ x).1 →
      η ≤ seedSlope (q x).1 → η ≤ seedSlope (q₀ x).1 →
      (∀ j ≤ k + 2, ‖iteratedFDeriv ℝ j g x‖ ≤ B) →
      (∀ j ≤ k + 2, ‖iteratedFDeriv ℝ j g₀ x‖ ≤ B) →
      (∀ j ≤ k + 2, ‖iteratedFDeriv ℝ j (g - g₀) x‖ ≤ D) →
      ∀ j ≤ k, ∀ slot,
        ‖iteratedFDeriv ℝ j (fun y => χ y *
          (((acousticInteriorCoefficients α δ (fun z => (q z).1) (fun z => (q z).2)).shift
            acousticClockRate γ).coefficient y slot -
            (acousticInteriorCoefficients α 0 (fun z => (q₀ z).1)
              (fun z => (q₀ z).2)).coefficient y slot)) x‖ ≤
          C * (D + |δ| + |γ| + γ ^ 2) := by
  obtain ⟨M, hM, hMb⟩ := exists_uniform_acoustic_chart_bound k hU hS hSU hA
  obtain ⟨N, _, hNb⟩ := exists_uniform_acoustic_chart_bound k hU hS hSU hχ
  let R : ℝ := (2 : ℝ) ^ k * M
  have hR : 0 ≤ R := mul_nonneg (by positivity) hM
  let T := max B (max (R * B) N)
  have hBT : B ≤ T := le_max_left _ _
  have hRT : R * B ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hNT : N ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨C, hC, hb⟩ := exists_uniform_fintype_order_bound k
    (fun (slot : AcousticCoefficientSlot (Option (Fin n))) j _ =>
      exists_acoustic_interior_coefficient_perturbation (E := E) j α slot (hB.trans hBT) hη)
    (by
      intro slot j C C' hle h p p₀ H H₀ χ' x D δ γ u u₀ hD hδ hγ hu hu₀ hW hW₀ hw hw₀ hbu hbu₀ hd
      exact (h hD hδ hγ hu hu₀ hW hW₀ hw hw₀ hbu hbu₀ hd).trans
        (mul_le_mul_of_nonneg_right hle
          (by linarith only [hD, abs_nonneg δ, abs_nonneg γ, sq_nonneg γ])))
  refine ⟨C * max R 1, mul_nonneg hC (zero_le_one.trans (le_max_right _ _)), ?_⟩
  intro g g₀ D δ γ hg hg₀ hD hδ hγ x hx q q₀ hW hW₀ hw hw₀ hgb hgb₀ hd j hj slot
  have hxU := hU.mem_nhds (hSU hx)
  have hq := (contDiffOn_acousticFramedJet hU hA hg).contDiffAt hxU
  have hq₀ := (contDiffOn_acousticFramedJet hU hA hg₀).contDiffAt hxU
  have ht := chart_transfer hU (hSU hx) hA hg hg₀ hM hB hD (hMb x hx) hgb hgb₀ hd
  have hc := hχ.contDiffAt hxU
  have hpack : ∀ i ≤ j, ‖iteratedFDeriv ℝ i (fun y => (q y, χ y)) x‖ ≤ T :=
    fun i hi => pair_chart_bound (hq.of_le (Nat.cast_le.mpr (hi.trans hj))) (hc.of_le (by simp))
      ((ht i (hi.trans hj)).1.trans hRT) ((hNb x hx i (hi.trans hj)).trans hNT)
  have hpack₀ : ∀ i ≤ j, ‖iteratedFDeriv ℝ i (fun y => (q₀ y, χ y)) x‖ ≤ T :=
    fun i hi => pair_chart_bound (hq₀.of_le (Nat.cast_le.mpr (hi.trans hj))) (hc.of_le (by simp))
      ((ht i (hi.trans hj)).2.1.trans hRT) ((hNb x hx i (hi.trans hj)).trans hNT)
  have hdiff : ∀ i ≤ j, ‖iteratedFDeriv ℝ i
      ((fun y => (q y, χ y)) - (fun y => (q₀ y, χ y))) x‖ ≤ R * D := by
    intro i hi
    rw [show ((fun y => (q y, χ y)) - (fun y => (q₀ y, χ y))) =
      (fun y => ((q - q₀) y, (0 : E → ℝ) y)) by
        funext y; simp only [Pi.sub_apply, Prod.mk_sub_mk, sub_self, Pi.zero_apply]]
    exact pair_chart_bound ((hq.sub hq₀).of_le (Nat.cast_le.mpr (hi.trans hj))) (contDiffAt_const (c := 0))
      (ht i (hi.trans hj)).2.2 (zero_chart_bound (mul_nonneg hR hD))
  have he := hb slot j hj (p := fun y => (q y).1) (p₀ := fun y => (q₀ y).1)
    (H := fun y => (q y).2) (H₀ := fun y => (q₀ y).2) (χ := χ)
    (mul_nonneg hR hD) (hδ.trans hBT) (hγ.trans hBT)
    ((hq.of_le (Nat.cast_le.mpr hj)).prodMk (hc.of_le (by simp)))
    ((hq₀.of_le (Nat.cast_le.mpr hj)).prodMk (hc.of_le (by simp)))
    hW hW₀ hw hw₀ hpack hpack₀ hdiff
  refine he.trans ?_
  rw [mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ hC
  have h₁ := mul_le_mul_of_nonneg_right (le_max_left R 1) hD
  have h₂ := mul_le_mul_of_nonneg_right (le_max_right R 1)
    (show 0 ≤ |δ| + |γ| + γ ^ 2 by positivity)
  linarith only [h₁, h₂]

/-- The slots of the scaled outer operator in the value, first-jet and
second-jet variables of the scaled residual. -/
abbrev AcousticOuterSlot := Option (Fin 4 ⊕ Fin 10)

/-- The first-jet coordinate direction in the order radial, time, angular. -/
@[expose] def acousticOuterFirstDirection (i : Fin 4) : AcousticOuterFirstJet :=
  (if i = 0 then 1 else 0, if i = 1 then 1 else 0,
    if i = 2 then 1 else 0, if i = 3 then 1 else 0)

/-- Read the actual shifted endpoint differential on a scaled coordinate
jet direction, with the doubled radial entries as in the residual. -/
@[expose] noncomputable def acousticOuterSlotCoefficient (α L κ δ γ : ℝ)
    (q : AcousticOuterFirstJet × AcousticOuterSecondJet) : AcousticOuterSlot → ℝ
  | none => acousticOuterShiftedCoefficient α L κ δ γ 1 q.1 0 q.2 0
  | some (.inl i) => acousticOuterShiftedCoefficient α L κ δ γ 0 q.1
      (acousticOuterFirstDirection i) q.2 0
  | some (.inr i) => acousticOuterShiftedCoefficient α L κ δ γ 0 q.1 0 q.2
      (fun j => if j = i then 1 else 0)

/-- One constant for every scaled outer coefficient slot, derivative order,
point, graph pair and parameter pair. The radial label is fixed during
variation, and its derivatives enter the common chart constant. -/
theorem exists_acoustic_outer_patch_bound {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) (α L : ℝ)
    {U S : Set E} (hU : IsOpen U) (hS : IsCompact S) (hSU : S ⊆ U)
    {A : E → AcousticJetFrame (AcousticRawJet E) (AcousticOuterFirstJet × AcousticOuterSecondJet)}
    (hA : ContDiffOn ℝ ∞ A U) {κ χ : E → ℝ}
    (hκ : ContDiffOn ℝ ∞ κ U) (hχ : ContDiffOn ℝ ∞ χ U)
    {B η : ℝ} (hB : 0 ≤ B) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g g₀ : E → ℝ} {D δ γ : ℝ},
      ContDiffOn ℝ (k + 2 : ℕ) g U → ContDiffOn ℝ (k + 2 : ℕ) g₀ U → 0 ≤ D → |δ| ≤ B → |γ| ≤ B →
      ∀ x ∈ S,
      let q := acousticFramedJet A g
      let q₀ := acousticFramedJet A g₀
      η ≤ ScaledAcousticJet.chartDenom α L (κ x) →
      η ≤ acousticOuterNumerator α L (κ x) (q x).1 →
      η ≤ acousticOuterNumerator α L (κ x) (q₀ x).1 →
      η ≤ acousticOuterSlope α (q x).1 → η ≤ acousticOuterSlope α (q₀ x).1 →
      (∀ j ≤ k + 2, ‖iteratedFDeriv ℝ j g x‖ ≤ B) →
      (∀ j ≤ k + 2, ‖iteratedFDeriv ℝ j g₀ x‖ ≤ B) →
      (∀ j ≤ k + 2, ‖iteratedFDeriv ℝ j (g - g₀) x‖ ≤ D) →
      ∀ j ≤ k, ∀ slot,
        ‖iteratedFDeriv ℝ j (fun y => χ y *
          (acousticOuterSlotCoefficient α L (κ y) δ γ (q y) slot -
           acousticOuterSlotCoefficient α L (κ y) 0 0 (q₀ y) slot)) x‖ ≤
            C * (D + |δ| + |γ| + γ ^ 2) := by
  obtain ⟨M, hM, hMb⟩ := exists_uniform_acoustic_chart_bound k hU hS hSU hA
  obtain ⟨N, _, hNb⟩ := exists_uniform_acoustic_chart_bound k hU hS hSU hχ
  obtain ⟨V, _, hVb⟩ := exists_uniform_acoustic_chart_bound k hU hS hSU hκ
  let R : ℝ := (2 : ℝ) ^ k * M
  have hR : 0 ≤ R := mul_nonneg (by positivity) hM
  let T := max (max B (R * B)) (max N V)
  have hBT : B ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hRT : R * B ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hNT : N ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hVT : V ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have ho (slot : AcousticOuterSlot) : ∀ j ≤ k, ∃ C : ℝ, 0 ≤ C ∧
      ∀ {p p₀ : E → AcousticOuterFirstJet} {H H₀ : E → AcousticOuterSecondJet}
        {x : E} {D δ γ : ℝ},
        let u := fun y => ((κ y, p y, H y), χ y)
        let u₀ := fun y => ((κ y, p₀ y, H₀ y), χ y)
        0 ≤ D → |δ| ≤ T → |γ| ≤ T →
        ContDiffAt ℝ (j : ℕ) u x → ContDiffAt ℝ (j : ℕ) u₀ x →
        η ≤ ScaledAcousticJet.chartDenom α L (κ x) →
        η ≤ acousticOuterNumerator α L (κ x) (p x) →
        η ≤ acousticOuterNumerator α L (κ x) (p₀ x) →
        η ≤ acousticOuterSlope α (p x) → η ≤ acousticOuterSlope α (p₀ x) →
        (∀ i ≤ j, ‖iteratedFDeriv ℝ i u x‖ ≤ T) →
        (∀ i ≤ j, ‖iteratedFDeriv ℝ i u₀ x‖ ≤ T) →
        (∀ i ≤ j, ‖iteratedFDeriv ℝ i (u - u₀) x‖ ≤ D) →
        ‖iteratedFDeriv ℝ j (fun y => χ y *
          (acousticOuterSlotCoefficient α L (κ y) δ γ (p y, H y) slot -
           acousticOuterSlotCoefficient α L (κ y) 0 0 (p₀ y, H₀ y) slot)) x‖ ≤
          C * (D + |δ| + |γ| + γ ^ 2) := by
    intro j _
    cases slot with
    | none =>
      obtain ⟨C, hC, hc⟩ := exists_acoustic_outer_coefficient_perturbation (E := E)
        j α L 1 0 0 (hB.trans hBT) hη
      exact ⟨C, hC, hc (κ := κ) (χ := χ)⟩
    | some ij =>
      rcases ij with i | i
      · obtain ⟨C, hC, hc⟩ := exists_acoustic_outer_coefficient_perturbation (E := E)
          j α L 0 (acousticOuterFirstDirection i) 0 (hB.trans hBT) hη
        exact ⟨C, hC, hc (κ := κ) (χ := χ)⟩
      · obtain ⟨C, hC, hc⟩ := exists_acoustic_outer_coefficient_perturbation (E := E)
          j α L 0 0 (fun j => if j = i then 1 else 0) (hB.trans hBT) hη
        exact ⟨C, hC, hc (κ := κ) (χ := χ)⟩
  obtain ⟨C, hC, hb⟩ := exists_uniform_fintype_order_bound k ho (by
    intro slot j C C' hle h p p₀ H H₀ x D δ γ u u₀ hD hδ hγ hu hu₀ hc hN hN₀ hw hw₀ hbu hbu₀ hd
    exact (h hD hδ hγ hu hu₀ hc hN hN₀ hw hw₀ hbu hbu₀ hd).trans
      (mul_le_mul_of_nonneg_right hle
        (by linarith only [hD, abs_nonneg δ, abs_nonneg γ, sq_nonneg γ])))
  refine ⟨C * max R 1, mul_nonneg hC (zero_le_one.trans (le_max_right _ _)), ?_⟩
  intro g g₀ D δ γ hg hg₀ hD hδ hγ x hx q q₀ hcd hN hN₀ hw hw₀ hgb hgb₀ hd j hj slot
  have hxU := hU.mem_nhds (hSU hx)
  have hq := (contDiffOn_acousticFramedJet hU hA hg).contDiffAt hxU
  have hq₀ := (contDiffOn_acousticFramedJet hU hA hg₀).contDiffAt hxU
  have ht := chart_transfer hU (hSU hx) hA hg hg₀ hM hB hD (hMb x hx) hgb hgb₀ hd
  have hc := hχ.contDiffAt hxU
  have hk := hκ.contDiffAt hxU
  have hpack : ∀ i ≤ j, ‖iteratedFDeriv ℝ i (fun y => ((κ y, q y), χ y)) x‖ ≤ T :=
    fun i hi => pair_chart_bound ((hk.of_le (by simp)).prodMk (hq.of_le (Nat.cast_le.mpr (hi.trans hj)))) (hc.of_le (by simp))
      (pair_chart_bound (hk.of_le (by simp)) (hq.of_le (Nat.cast_le.mpr (hi.trans hj)))
        ((hVb x hx i (hi.trans hj)).trans hVT) ((ht i (hi.trans hj)).1.trans hRT))
      ((hNb x hx i (hi.trans hj)).trans hNT)
  have hpack₀ : ∀ i ≤ j, ‖iteratedFDeriv ℝ i (fun y => ((κ y, q₀ y), χ y)) x‖ ≤ T :=
    fun i hi => pair_chart_bound ((hk.of_le (by simp)).prodMk (hq₀.of_le (Nat.cast_le.mpr (hi.trans hj)))) (hc.of_le (by simp))
      (pair_chart_bound (hk.of_le (by simp)) (hq₀.of_le (Nat.cast_le.mpr (hi.trans hj)))
        ((hVb x hx i (hi.trans hj)).trans hVT) ((ht i (hi.trans hj)).2.1.trans hRT))
      ((hNb x hx i (hi.trans hj)).trans hNT)
  have hdiff : ∀ i ≤ j, ‖iteratedFDeriv ℝ i
      ((fun y => ((κ y, q y), χ y)) - (fun y => ((κ y, q₀ y), χ y))) x‖ ≤ R * D := by
    intro i hi
    rw [show ((fun y => ((κ y, q y), χ y)) - (fun y => ((κ y, q₀ y), χ y))) =
      (fun y => (((0 : E → ℝ) y, (q - q₀) y), (0 : E → ℝ) y)) by
        funext y; simp only [Pi.sub_apply, Prod.mk_sub_mk, sub_self, Pi.zero_apply]]
    have hz := zero_chart_bound (x := x) (j := i) (mul_nonneg hR hD)
    exact pair_chart_bound (contDiffAt_const.prodMk ((hq.sub hq₀).of_le (Nat.cast_le.mpr (hi.trans hj))))
      contDiffAt_const
      (pair_chart_bound contDiffAt_const ((hq.sub hq₀).of_le (Nat.cast_le.mpr (hi.trans hj)))
        hz (ht i (hi.trans hj)).2.2) hz
  have he := hb slot j hj (p := fun y => (q y).1) (p₀ := fun y => (q₀ y).1)
    (H := fun y => (q y).2) (H₀ := fun y => (q₀ y).2)
    (mul_nonneg hR hD) (hδ.trans hBT) (hγ.trans hBT)
    (((hk.of_le (by simp)).prodMk (hq.of_le (Nat.cast_le.mpr hj))).prodMk (hc.of_le (by simp)))
    (((hk.of_le (by simp)).prodMk (hq₀.of_le (Nat.cast_le.mpr hj))).prodMk (hc.of_le (by simp)))
    hcd hN hN₀ hw hw₀ hpack hpack₀ hdiff
  refine he.trans ?_
  rw [mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ hC
  have h₁ := mul_le_mul_of_nonneg_right (le_max_left R 1) hD
  have h₂ := mul_le_mul_of_nonneg_right (le_max_right R 1)
    (show 0 ≤ |δ| + |γ| + γ ^ 2 by positivity)
  linarith only [h₁, h₂]

/-- The transition expressed as a pullback from the outer lift to the ball
lift. Only the direction `Ω` is translated. The functions `ξ` and `H`
are respectively the ball radius and the radial time translation in the
outer radial variable. -/
@[expose] noncomputable def acousticOuterToBallChart {A : Type}
    (Ω : ℝ × ℝ) (ε : ℝ) (ξ H : ℝ → ℝ)
    (z : (ℝ × ℝ) × ℝ × A) : (ℝ × ℝ) × ℝ × A :=
  (z.1 - (H z.2.1 / ε) • Ω, ξ z.2.1, z.2.2)

/-- The source rule uses the inverse translation and the factor
`d_b ε² / (4 κ)` from the two radial normalizations. -/
@[expose] noncomputable def acousticBallToOuterSource {A : Type}
    (Ω : ℝ × ℝ) (ε : ℝ) (ξ H d κ : ℝ → ℝ)
    (S : ((ℝ × ℝ) × ℝ × A) → ℝ) (z : (ℝ × ℝ) × ℝ × A) : ℝ :=
  (d z.2.1 * ε ^ 2 / (4 * κ z.2.1)) * S (acousticOuterToBallChart Ω ε ξ H z)

/-- The radial translation preserves any transverse linear coordinate. -/
theorem acousticOuterToBallChart_transverse {A : Type}
    (Ω : ℝ × ℝ) (ε : ℝ) (ξ H : ℝ → ℝ)
    (ℓ : (ℝ × ℝ) →L[ℝ] ℝ) (hℓ : ℓ Ω = 0)
    (z : (ℝ × ℝ) × ℝ × A) :
    ℓ (acousticOuterToBallChart Ω ε ξ H z).1 = ℓ z.1 := by
  simp only [acousticOuterToBallChart, map_sub, map_smul, hℓ, smul_zero, sub_zero]

/-- Apply the two radial cutoffs to the change in a common coefficient slot.
The original extended operator, including the large principal term, is
passed in as the baseline. The multiplication is in nondivergence form. -/
@[expose] noncomputable def acousticPatchedCoefficient (K r₁ κ r base ball outer : ℝ) : ℝ :=
  base + acousticDepartureCutoff r₁ r *
    (acousticInteriorBlend K κ * ball + (1 - acousticInteriorBlend K κ) * outer)

/-- The perturbation vanishes where the departure taper has ended. -/
theorem acousticPatchedCoefficient_eq_base {K r₁ κ r base ball outer : ℝ}
    (h : r₁ + 1 / 4 ≤ r) : acousticPatchedCoefficient K r₁ κ r base ball outer = base := by
  rw [acousticPatchedCoefficient, acousticDepartureCutoff_eq_zero h, zero_mul, add_zero]

/-- On the common interval of exactness two representations of the same
coefficient give that coefficient, independently of the blend. -/
theorem acousticPatchedCoefficient_eq_of_overlap {K r₁ κ r base ball outer : ℝ}
    (hr : r ≤ r₁ + 1 / 8) (h : ball = outer) :
    acousticPatchedCoefficient K r₁ κ r base ball outer = base + outer := by
  rw [acousticPatchedCoefficient, acousticDepartureCutoff_eq_one hr, h, one_mul]
  ring

/-- All derivatives of the added coefficient vanish locally on the
artificial side. This uses a plateau and needs no jet bounds there. -/
theorem iteratedFDeriv_acousticPatchedCoefficient_sub_eq_zero {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r κ base ball outer : E → ℝ}
    {x : E} {K r₁ : ℝ} (hr : ContinuousAt r x) (hx : r₁ + 1 / 4 < r x)
    (j : ℕ) :
    iteratedFDeriv ℝ j (fun y =>
      acousticPatchedCoefficient K r₁ (κ y) (r y) (base y) (ball y) (outer y) - base y) x = 0 := by
  have he : (fun y =>
      acousticPatchedCoefficient K r₁ (κ y) (r y) (base y) (ball y) (outer y) - base y) =ᶠ[𝓝 x]
      (0 : E → ℝ) := by
    filter_upwards [hr (Ioi_mem_nhds hx)] with y hy
    rw [acousticPatchedCoefficient_eq_base (le_of_lt hy), sub_self, Pi.zero_apply]
  rw [(he.iteratedFDeriv ℝ j).self_of_nhds, iteratedFDeriv_zero, Pi.zero_apply]

/-- The correction factor in the seed construction scales all coordinate
graph derivatives by its absolute value. -/
theorem norm_iteratedFDeriv_acoustic_corrected_graph_sub {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g₀ f : E → ℝ}
    {x : E} (j : ℕ) (α ε : ℝ) (hf : ContDiffAt ℝ (j : ℕ) f x) :
    ‖iteratedFDeriv ℝ j ((g₀ + (α * ε / 2) • f) - g₀) x‖ =
      |α * ε / 2| * ‖iteratedFDeriv ℝ j f x‖ := by
  rw [add_sub_cancel_left, iteratedFDeriv_const_smul_apply hf, norm_smul, Real.norm_eq_abs]

/-- The seed correction budget in every derivative order used by the
coefficient comparison follows directly from a bound for the correction. -/
theorem acoustic_corrected_graph_derivative_budget {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g₀ f : E → ℝ}
    {x : E} (k : ℕ) (α ε : ℝ) {B : ℝ}
    (hf : ContDiffAt ℝ (k + 2 : ℕ) f x)
    (hB : ∀ j ≤ k + 2, ‖iteratedFDeriv ℝ j f x‖ ≤ B) :
    ∀ j ≤ k + 2, ‖iteratedFDeriv ℝ j ((g₀ + (α * ε / 2) • f) - g₀) x‖ ≤
      |α * ε / 2| * B := by
  intro j hj
  rw [norm_iteratedFDeriv_acoustic_corrected_graph_sub j α ε (hf.of_le (Nat.cast_le.mpr hj))]
  exact mul_le_mul_of_nonneg_left (hB j hj) (abs_nonneg _)

/-- A single pair of smallness thresholds spends the same available slack
for every point, slot and order to which the coefficient estimate applies. -/
theorem exists_acoustic_endpoint_budget {C B s : ℝ} (hC : 0 ≤ C)
    (hB : 0 < B) (hs : 0 < s) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ B ∧ ∀ {D δ γ : ℝ},
      0 ≤ D → D ≤ τ → |δ| ≤ τ → |γ| ≤ τ →
      C * (D + |δ| + |γ| + γ ^ 2) ≤ s := by
  let τ := min B (min 1 (s / (4 * (C + 1))))
  have hCp : 0 < C + 1 := by linarith
  have hτ : 0 < τ := lt_min hB (lt_min zero_lt_one (div_pos hs (mul_pos (by norm_num) hCp)))
  have hτ₁ : τ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hτs : τ ≤ s / (4 * (C + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨τ, hτ, min_le_left _ _, ?_⟩
  intro D δ γ _ hD hδ hγ
  have hsq : γ ^ 2 ≤ τ := by
    rw [← sq_abs, pow_two]
    exact (mul_le_mul_of_nonneg_left (hγ.trans hτ₁) (abs_nonneg γ)).trans
      (by simpa only [pow_two, mul_one] using hγ)
  calc
    C * (D + |δ| + |γ| + γ ^ 2) ≤ C * (4 * τ) :=
      mul_le_mul_of_nonneg_left (by linarith only [hD, hδ, hγ, hsq]) hC
    _ ≤ (C + 1) * (4 * τ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ s := by
      have hh := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hCp)).1 hτs
      linarith only [hh]

/-- A fixed smooth multiplication and pullback transfer a scalar coefficient
budget across a compact overlap. In particular this applies to the source
normalization with the radial time translation. -/
theorem exists_acoustic_transition_bound {E F : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) {U S : Set E} {V : Set F} (hU : IsOpen U) (hV : IsOpen V)
    (hS : IsCompact S) (hSU : S ⊆ U) {T : E → F} {w : E → ℝ}
    (hT : ContDiffOn ℝ ∞ T U) (hTV : MapsTo T U V) (hw : ContDiffOn ℝ ∞ w U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : F → ℝ} {D : ℝ}, ContDiffOn ℝ (k : ℕ) f V → 0 ≤ D →
      ∀ x ∈ S, (∀ j ≤ k, ‖iteratedFDeriv ℝ j f (T x)‖ ≤ D) →
      ∀ j ≤ k, ‖iteratedFDeriv ℝ j (fun y => w y * f (T y)) x‖ ≤ C * D := by
  obtain ⟨M, hM, hm⟩ := exists_uniform_acoustic_chart_bound k hU hS hSU hT
  obtain ⟨N, hN, hn⟩ := exists_uniform_acoustic_chart_bound k hU hS hSU hw
  let A : ℝ := max M 1
  have hA₁ : 1 ≤ A := le_max_right _ _
  have hA : 0 ≤ A := zero_le_one.trans hA₁
  let B : ℝ := (k.factorial : ℝ) * A ^ k
  have hB : 0 ≤ B := by positivity
  refine ⟨(2 : ℝ) ^ k * N * B, by positivity, ?_⟩
  intro f D hf hD x hx hd j hj
  have hxU := hSU hx
  have hTx := hTV hxU
  have hcomp (i : ℕ) (hi : i ≤ k) :
      ‖iteratedFDeriv ℝ i (f ∘ T) x‖ ≤ B * D := by
    have he := norm_iteratedFDerivWithin_comp_le hf
      (hT.of_le (by simp)) (Nat.cast_le.mpr hi) hV.uniqueDiffOn hU.uniqueDiffOn hTV hxU
      (C := D) (D := A)
      (fun l hl => by simpa only [iteratedFDerivWithin_of_isOpen _ hV hTx] using hd l (hl.trans hi))
      (fun l hl hl' => by
        rw [iteratedFDerivWithin_of_isOpen _ hU hxU]
        exact ((hm x hx l (hl'.trans hi)).trans (le_max_left _ _)).trans
          (by simpa only [pow_one] using pow_le_pow_right₀ hA₁ hl))
    rw [iteratedFDerivWithin_of_isOpen _ hU hxU] at he
    refine he.trans ?_
    calc
      _ = (i.factorial : ℝ) * A ^ i * D := by ring
      _ ≤ B * D := mul_le_mul_of_nonneg_right
        (mul_le_mul (by exact_mod_cast Nat.factorial_le hi)
          (pow_le_pow_right₀ hA₁ hi) (pow_nonneg hA _) (Nat.cast_nonneg _)) hD
  have he := norm_iteratedFDerivWithin_mul_le
    (hw.of_le (by simp : (k : ℕ∞ω) ≤ ∞)) (hf.comp (hT.of_le (by simp)) hTV)
    hU.uniqueDiffOn hxU (Nat.cast_le.mpr hj)
  simp only [iteratedFDerivWithin_of_isOpen _ hU hxU, Function.comp_apply] at he
  refine he.trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * N * (B * D) := by
      apply Finset.sum_le_sum
      intro i hi
      have hii := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hn x hx i (hii.trans hj)) (Nat.cast_nonneg _))
        (hcomp (j - i) ((Nat.sub_le _ _).trans hj)) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) hN)
    _ = (2 : ℝ) ^ j * N * B * D := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]
      push_cast
      ring
    _ ≤ (2 : ℝ) ^ k * N * B * D :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hN) hB) hD

/-- The actual two cutoff weights on a common chart preserve simultaneous
coefficient bounds through order `k`. Coordinate transfer is applied to
the variation before evaluating this blend. -/
theorem exists_acoustic_blended_coefficient_bound {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (k : ℕ) (K r₁ : ℝ) {U S : Set E}
    (hU : IsOpen U) (hS : IsCompact S) (hSU : S ⊆ U)
    {κ r : E → ℝ} (hκ : ContDiffOn ℝ ∞ κ U) (hr : ContDiffOn ℝ ∞ r U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ball outer base : E → ℝ} {D : ℝ},
      ContDiffOn ℝ (k : ℕ) ball U → ContDiffOn ℝ (k : ℕ) outer U → 0 ≤ D →
      ∀ x ∈ S, (∀ i ≤ k, ‖iteratedFDeriv ℝ i ball x‖ ≤ D) →
      (∀ i ≤ k, ‖iteratedFDeriv ℝ i outer x‖ ≤ D) →
      ∀ j ≤ k, ‖iteratedFDeriv ℝ j (fun y =>
        acousticPatchedCoefficient K r₁ (κ y) (r y) (base y) (ball y) (outer y) - base y) x‖ ≤
          C * D := by
  let w : E → ℝ := fun y => acousticDepartureCutoff r₁ (r y)
  let b : E → ℝ := fun y => acousticInteriorBlend K (κ y)
  have hw : ContDiffOn ℝ ∞ w U := (contDiff_acousticDepartureCutoff r₁).comp_contDiffOn hr
  have hb : ContDiffOn ℝ ∞ b U := (contDiff_acousticRamp _ _).comp_contDiffOn hκ
  have hi : MapsTo (id : E → E) U U := fun _ h => h
  have h₁ := hw.mul hb
  have h₂ := hw.mul ((contDiffOn_const (c := (1 : ℝ))).sub hb)
  obtain ⟨C₁, hC₁, hc₁⟩ := exists_acoustic_transition_bound k hU hU hS hSU
    contDiff_id.contDiffOn hi h₁
  obtain ⟨C₂, hC₂, hc₂⟩ := exists_acoustic_transition_bound k hU hU hS hSU
    contDiff_id.contDiffOn hi h₂
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, ?_⟩
  intro ball outer base D hb' ho hD x hx hball houter j hj
  let f := fun y => w y * b y * ball y
  let g := fun y => w y * (1 - b y) * outer y
  have hfg : (fun y =>
      acousticPatchedCoefficient K r₁ (κ y) (r y) (base y) (ball y) (outer y) - base y) = f + g := by
    funext y
    simp only [acousticPatchedCoefficient, Pi.add_apply, f, g, w, b]
    ring
  have hxU := hU.mem_nhds (hSU hx)
  have hf : ContDiffAt ℝ (j : ℕ) f x :=
    (((h₁.of_le (by simp)).mul hb').contDiffAt hxU).of_le (Nat.cast_le.mpr hj)
  have hg : ContDiffAt ℝ (j : ℕ) g x :=
    (((h₂.of_le (by simp)).mul ho).contDiffAt hxU).of_le (Nat.cast_le.mpr hj)
  rw [hfg, iteratedFDeriv_add_apply hf hg]
  exact (norm_add_le _ _).trans ((add_le_add
    (hc₁ hb' hD x hx hball j hj) (hc₂ ho hD x hx houter j hj)).trans_eq (add_mul _ _ _).symm)

/-- The ball-to-outer source comparison with the actual scaled multiplier
and inverse translation, uniformly on a compact overlap. -/
theorem exists_acoustic_ball_to_outer_source_bound {A : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] (k : ℕ)
    (Ω : ℝ × ℝ) (ε : ℝ) {ξ H d κ : ℝ → ℝ}
    (hξ : ContDiff ℝ ∞ ξ) (hH : ContDiff ℝ ∞ H) (hd : ContDiff ℝ ∞ d)
    (hκ : ContDiff ℝ ∞ κ)
    {U V S : Set ((ℝ × ℝ) × ℝ × A)} (hU : IsOpen U) (hV : IsOpen V)
    (hS : IsCompact S) (hSU : S ⊆ U)
    (hκ₀ : ∀ z ∈ U, κ z.2.1 ≠ 0)
    (hTV : MapsTo (acousticOuterToBallChart Ω ε ξ H) U V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : ((ℝ × ℝ) × ℝ × A) → ℝ} {D : ℝ},
      ContDiffOn ℝ (k : ℕ) f V → 0 ≤ D → ∀ x ∈ S,
      (∀ j ≤ k, ‖iteratedFDeriv ℝ j f (acousticOuterToBallChart Ω ε ξ H x)‖ ≤ D) →
      ∀ j ≤ k, ‖iteratedFDeriv ℝ j (acousticBallToOuterSource Ω ε ξ H d κ f) x‖ ≤ C * D := by
  have hT : ContDiff ℝ ∞ (acousticOuterToBallChart (A := A) Ω ε ξ H) := by
    unfold acousticOuterToBallChart
    fun_prop
  have hw : ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × ℝ × A =>
      d z.2.1 * ε ^ 2 / (4 * κ z.2.1)) U := by
    apply ContDiffOn.div
    · exact ContDiff.contDiffOn (by fun_prop)
    · exact ContDiff.contDiffOn (by fun_prop)
    · intro z hz
      exact mul_ne_zero (by norm_num) (hκ₀ z hz)
  exact exists_acoustic_transition_bound k hU hV hS hSU hT.contDiffOn hTV hw

/-- Write the outer unknown as the ball unknown, using the forward time
translation and inverse radial conjugation. The radial coordinate map
`x` is the inverse of `ξ` on the overlap. -/
@[expose] noncomputable def acousticOuterFieldToBall {A : Type}
    (Ω : ℝ × ℝ) (ε : ℝ) (x H d : ℝ → ℝ)
    (F : ((ℝ × ℝ) × ℝ × A) → ℝ) (z : (ℝ × ℝ) × ℝ × A) : ℝ :=
  (d (x z.2.1))⁻¹ *
    F (z.1 + (H (x z.2.1) / ε) • Ω, x z.2.1, z.2.2)

/-- The translations in the unknown and source rules cancel exactly on the
overlap, leaving precisely the inverse scalar conjugation on the unknown. -/
theorem acousticOuterFieldToBall_apply_outerToBallChart {A : Type}
    (Ω : ℝ × ℝ) (ε : ℝ) (x ξ H d : ℝ → ℝ)
    (F : ((ℝ × ℝ) × ℝ × A) → ℝ) (z : (ℝ × ℝ) × ℝ × A)
    (hx : x (ξ z.2.1) = z.2.1) :
    acousticOuterFieldToBall Ω ε x H d F (acousticOuterToBallChart Ω ε ξ H z) =
      (d z.2.1)⁻¹ * F z := by
  rcases z with ⟨Θ, t, a⟩
  simp only [acousticOuterFieldToBall, acousticOuterToBallChart] at hx ⊢
  rw [hx, sub_add_cancel]

/-- The operator's unknown transformation preserves all chart derivative
bounds through a fixed order, with the actual inverse conjugation and
forward time translation. -/
theorem exists_acoustic_outer_field_to_ball_bound {A : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] (k : ℕ)
    (Ω : ℝ × ℝ) (ε : ℝ) {x H d : ℝ → ℝ}
    (hx : ContDiff ℝ ∞ x) (hH : ContDiff ℝ ∞ H) (hd : ContDiff ℝ ∞ d)
    {U V S : Set ((ℝ × ℝ) × ℝ × A)} (hU : IsOpen U) (hV : IsOpen V)
    (hS : IsCompact S) (hSU : S ⊆ U)
    (hd₀ : ∀ z ∈ U, d (x z.2.1) ≠ 0) :
    let T : ((ℝ × ℝ) × ℝ × A) → ((ℝ × ℝ) × ℝ × A) :=
      fun z => (z.1 + (H (x z.2.1) / ε) • Ω, x z.2.1, z.2.2)
    MapsTo T U V →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : ((ℝ × ℝ) × ℝ × A) → ℝ} {D : ℝ},
      ContDiffOn ℝ (k : ℕ) f V → 0 ≤ D → ∀ z ∈ S,
      (∀ j ≤ k, ‖iteratedFDeriv ℝ j f (T z)‖ ≤ D) →
      ∀ j ≤ k, ‖iteratedFDeriv ℝ j (acousticOuterFieldToBall Ω ε x H d f) z‖ ≤ C * D := by
  intro T hTV
  have hT : ContDiff ℝ ∞ T := by dsimp only [T]; fun_prop
  have hweight : ContDiffOn ℝ ∞ (fun z : (ℝ × ℝ) × ℝ × A =>
      (d (x z.2.1))⁻¹) U :=
    (ContDiff.contDiffOn (by fun_prop : ContDiff ℝ ∞
      (fun z : (ℝ × ℝ) × ℝ × A => d (x z.2.1)))).inv hd₀
  exact exists_acoustic_transition_bound k hU hV hS hSU hT.contDiffOn hTV hweight

end NLW
