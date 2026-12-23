module

public import NLW.Acoustic.GraphTrialSeedOuterActual
public import NLW.Acoustic.SeedLocalFrameContinuation

/-! # Fixed-height readout for capwise seed evolution

The similarity section has uniformly bounded positive-order derivatives on
each annulus separated from the axis. This gives one readout constant for
all damping comparisons at fixed geometric parameters. The full-sphere
background in the current seed assembly prevents use of a capwise evolution
in its outer field.
-/

public section

noncomputable section

open Set MeasureTheory
open scoped BigOperators ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Cover" => Angles × ℝ × Space

private theorem seedCapwiseSection_contDiffAt
    {α L ε : ℝ} {Ω : Angles} {z : ST} (hαL : α * L ≠ 0) (hz : z.2 ≠ 0) :
    ContDiffAt ℝ ∞ (seedOuterSimilaritySection α L ε Ω) z := by
  have hn : ContDiffAt ℝ ∞ (fun q : ST ↦ ‖q.2‖) z :=
    (contDiffAt_norm ℝ hz).comp z contDiffAt_snd
  have hinput : ContDiffAt ℝ ∞ (fun q : ST ↦ ((1 : ℝ), ‖q.2‖)) z :=
    contDiffAt_const.prodMk hn
  have hnull : ContDiffAt ℝ ∞
      (fun q : ℝ × ℝ ↦ nullPlaneCoords (α * L) q.1 q.2) (1, ‖z.2‖) :=
    contDiffAt_nullPlaneCoords hαL
      (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg z.2)))
  have hcomp : ContDiffAt ℝ ∞
      ((fun q : ℝ × ℝ ↦ nullPlaneCoords (α * L) q.1 q.2) ∘
        (fun q : ST ↦ ((1 : ℝ), ‖q.2‖))) z :=
    hnull.comp z hinput
  have hk : ContDiffAt ℝ ∞
      (fun q : ST ↦ (nullPlaneCoords (α * L) 1 ‖q.2‖).2) z := by
    simpa only [Function.comp_apply] using hcomp.snd
  exact (contDiffAt_fst.smul contDiffAt_const).prodMk
    (hk.prodMk ((contDiffAt_sphereNormalize hz).comp z contDiffAt_snd))

private theorem exists_seedCapwiseSection_deriv_bound
    {α L ε ρ r : ℝ} {Ω : Angles} (hαL : α * L ≠ 0) (hρ : 0 < ρ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (z : ST), ρ ≤ ‖z.2‖ → ‖z.2‖ ≤ r →
      ∀ i : ℕ, 1 ≤ i → i ≤ 48 →
        ‖iteratedFDeriv ℝ i (seedOuterSimilaritySection α L ε Ω) z‖ ≤ D ^ i := by
  classical
  let Q := seedOuterSimilaritySection α L ε Ω
  let O : Set ST := {z | z.2 ≠ 0}
  let A : Set Space := Metric.closedBall 0 r ∩ {y | ρ ≤ ‖y‖}
  let S : Set ST := ({0} : Set ℝ) ×ˢ A
  have hO : IsOpen O := isOpen_ne.preimage continuous_snd
  have hQ : ContDiffOn ℝ ∞ Q O := by
    intro z hz
    exact (seedCapwiseSection_contDiffAt hαL hz).contDiffWithinAt
  have hA : IsCompact A :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hS : IsCompact S := isCompact_singleton.prod hA
  have hSO : S ⊆ O := by
    intro z hz
    have hzρ : ρ ≤ ‖z.2‖ := hz.2.2
    exact norm_ne_zero_iff.mp (hρ.trans_le hzρ).ne'
  have hbound (i : ℕ) : ∃ B : ℝ, ∀ z ∈ S, ‖iteratedFDeriv ℝ i Q z‖ ≤ B :=
    hS.exists_bound_of_continuousOn
      ((ContinuousOn.continuousOn_iteratedFDeriv (k := i) hQ hO (by simp)).mono hSO)
  choose B hB using hbound
  let D : ℝ := 1 + ∑ i ∈ Finset.range 49, max 0 (B i)
  have hD : 1 ≤ D :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ le_max_left 0 (B i))
  refine ⟨D, hD, ?_⟩
  rintro ⟨t, y⟩ hy hyr i hi hi48
  have hzS : ((0 : ℝ), y) ∈ S := by
    refine ⟨by simp, ?_⟩
    exact ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hyr, hy⟩
  have hshift : (fun q : ST ↦ Q ((t, 0) + q)) = fun q ↦ Q q + (t • (ε⁻¹ • Ω), 0, 0) := by
    funext q
    rcases q with ⟨s, x⟩
    simp only [Q, seedOuterSimilaritySection, Prod.mk_add_mk, zero_add, add_zero, add_smul]
    rw [add_comm (t • (ε⁻¹ • Ω))]
  have heq : iteratedFDeriv ℝ i Q (t, y) = iteratedFDeriv ℝ i Q (0, y) := by
    calc
      _ = iteratedFDeriv ℝ i (fun q : ST ↦ Q ((t, 0) + q)) (0, y) := by
        rw [iteratedFDeriv_comp_add_left, Prod.mk_add_mk, add_zero, zero_add]
      _ = _ := by rw [hshift, iteratedFDeriv_add_const_apply hi]
  have hBi : max 0 (B i) ≤ ∑ j ∈ Finset.range 49, max 0 (B j) :=
    Finset.single_le_sum (fun j _ ↦ le_max_left 0 (B j))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi48))
  change ‖iteratedFDeriv ℝ i Q (t, y)‖ ≤ D ^ i
  rw [heq]
  calc
    _ ≤ B i := hB i (0, y) hzS
    _ ≤ max 0 (B i) := le_max_right _ _
    _ ≤ ∑ j ∈ Finset.range 49, max 0 (B j) := hBi
    _ ≤ D := le_add_of_nonneg_left zero_le_one
    _ ≤ D ^ i := by simpa only [pow_one] using pow_le_pow_right₀ hD hi

/-- Corollary 6.4, the limit `δ → 0`. A single similarity readout constant works for every order
through 48 and every damping comparison on the outer annulus. It is obtained from the chart on the
zero-time slice and from translation invariance of its positive-order derivatives. -/
theorem exists_seedAssemblyOuterTrace_readGain
    {α L K ε r : ℝ} {Ω : Angles}
    (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) (hcut : α * L * K ≤ 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U V : Cover → ℝ) (τ : ℝ), 0 ≤ τ →
      ∀ z : ST, interiorSimilarityRadius α L K < ‖z.2‖ → ‖z.2‖ < r →
        ContDiffAt ℝ 48 (U - V) (seedOuterSimilaritySection α L ε Ω z) →
        (∀ i ≤ (48 : ℕ),
          ‖iteratedFDeriv ℝ i (U - V) (seedOuterSimilaritySection α L ε Ω z)‖ ≤ τ) →
        ∀ j ≤ (48 : ℕ),
          ‖iteratedFDeriv ℝ j
            (seedAssemblyOuterTrace α L ε Ω U - seedAssemblyOuterTrace α L ε Ω V) z‖ ≤
              C * τ := by
  have hαL : 0 < α * L := mul_pos hα hL
  have hρ : 0 < interiorSimilarityRadius α L K := by
    unfold interiorSimilarityRadius
    exact div_pos (sub_pos.mpr (hcut.trans_lt (by norm_num)))
      (add_pos zero_lt_one (mul_pos hαL hK))
  obtain ⟨D, hD, hchart⟩ :=
    exists_seedCapwiseSection_deriv_bound (ε := ε) (Ω := Ω) (r := r) hαL.ne' hρ
  refine ⟨‖α‖ * ((48 : ℕ).factorial : ℝ) * D ^ 48, ?_, ?_⟩
  · exact mul_nonneg (mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
      (pow_nonneg (zero_le_one.trans hD) _)
  · intro U V τ hτ z hlo hhi hs hjet
    exact seedAssemblyOuterTrace_deriv_le_of_fixedHeight hαL.ne'
      (norm_ne_zero_iff.mp (hρ.trans hlo).ne') hD hτ hs hjet
      (hchart z hlo.le hhi.le)

section Assembly

variable {S I T Lo G Q : Type*} [Fintype S] {X : S → Type*} {E : S → Type*}
  [∀ i, MeasurableSpace (X i)] [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] {μ : (i : S) → Measure (X i)}
  {ν : I → (i : S) → Measure (X i)}
  [NormedAddCommGroup Lo] [NormedSpace ℝ Lo]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [∀ i, CompleteSpace (E i)] [CompleteSpace Lo] [CompleteSpace Q]

/-- The fixed points at small damping (Proposition 6.1) force the existing outer field to produce a
full-sphere frame at zero damping. The positive-cut obstruction applies there. -/
theorem SeedDampingAnalyticInputs.false_of_outer
    {α L K ε B c₀ C₀ A L₁ L₂ r : ℝ}
    {Ω : Angles} {g : ℝ → ℝ} {H d : ℝ → ℝ → ℝ}
    {shell : ℝ → (AddCircle L₁ × AddCircle L₂) × ℝ × Space → ℝ}
    {f : SeedAssemblyFrozenInverse E μ ν T Lo G Q}
    (h : SeedDampingAnalyticInputs f α L K ε B c₀ C₀ A L₁ L₂ r Ω g H d shell) :
    False := by
  obtain ⟨cap, hcap, u, _, _, hfix, _⟩ := f.exists_fixedPoints
  obtain ⟨cap', hcap', _, ⟨o⟩⟩ := h.outer cap hcap u hfix
  exact o.false_of_pos_cut h.cut_pos (δ := 0) ⟨le_rfl, hcap'.le⟩

end Assembly

end NLW
