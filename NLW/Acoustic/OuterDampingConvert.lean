module

public import NLW.Acoustic.OuterDampingExact
public import NLW.Acoustic.OuterDampingSeedBase
public import NLW.Acoustic.OuterDampingShift
import NLW.Acoustic.OuterDampingExtend
import NLW.Acoustic.OuterDampingCaps
import all NLW.Acoustic.OuterDampingUndamped
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.FiniteNonlinearGalerkin
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith

/-! # The undamped outer solution from the exact phase

Section 6.3 and the limit `δ → 0` in Corollary 6.4. The exact phase from the interior graphs to `s =
3 / 2` gives the undamped outer solution which is used for the damping family. The slab starts at a
graph on which the interior seed is still exact, and it ends beyond the light cone. The seed is the
interior phase, so the solution continues it.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Cover" => Angles × ℝ × Space
local notation "P" => AcousticPhysicalSectionPoint

/-- An upper bound of the heights on one graph holds on the graphs with close
parameters. -/
private theorem eventually_damping_height_lt {height : P → ℝ} (hh : Continuous height)
    (hhp : AcousticPhysicalPeriodic height) {s₀ κ₀ : ℝ}
    (h : ∀ (θ : Angles) (y : UnitSphere), height (s₀, θ, (y : Space)) < κ₀) :
    ∀ᶠ s in 𝓝 s₀, ∀ (θ : Angles) (y : UnitSphere), height (s, θ, (y : Space)) < κ₀ := by
  have hcs : CompactSpace UnitSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  let K : Set (Angles × UnitSphere) := (Icc 0 1 ×ˢ Icc 0 1) ×ˢ univ
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod isCompact_univ
  have hc : Continuous fun q : ℝ × (Angles × UnitSphere) ↦
      height (q.1, q.2.1, (q.2.2 : Space)) :=
    hh.comp (continuous_fst.prodMk
      (continuous_snd.fst.prodMk (continuous_subtypeVal.comp continuous_snd.snd)))
  have hev : ∀ᶠ s in 𝓝 s₀, ∀ q ∈ K, height (s, q.1, (q.2 : Space)) < κ₀ :=
    hK.eventually_forall_of_forall_eventually fun q _ ↦
      hc.continuousAt.eventually (Iio_mem_nhds (h q.1 q.2))
  filter_upwards [hev] with s hs θ y
  obtain ⟨θ', hθ', he⟩ := exists_angle_representative
    (g := fun θ : ℝ × ℝ ↦ height (s, θ, (y : Space)))
    (fun r ↦ acousticPhysicalPeriodic_firstAngle hhp s r y)
    (fun r ↦ acousticPhysicalPeriodic_secondAngle hhp s r y) θ
  rw [show height (s, θ, (y : Space)) = height (s, θ', (y : Space)) from he]
  exact hs (θ', y) ⟨hθ', mem_univ _⟩

/-- A nondegenerate zero point has a nonzero chart denominator and a nonzero
slope of the phase. -/
theorem DampingZeroBounds.nondegenerate {ε α L J c F r : ℝ} {Ω : Angles} {height U : P → ℝ}
    {pole y : UnitSphere} {t : ℝ} {θ : Angles}
    (h : DampingZeroBounds ε α L J c F Ω height U pole y t θ)
    (hR : nullSphereRadius (α * L) = ε * J) (hcap : (y : Space) ∈ acousticSphericalCap pole r)
    (hU : DifferentiableAt ℝ U (height (t, θ, (y : Space)), θ, (y : Space))) :
    ScaledAcousticJet.chartDenom α L (height (t, θ, (y : Space))) ≠ 0 ∧
      phaseGraphSlope α (fun s ↦ U (dampingOrbit ε Ω θ s))
        (((0 : ℝ), height (t, θ, (y : Space)), (y : Space)) : ℝ × ℝ × Space) ≠ 0 := by
  let p := dampingZeroPoint ε J Ω height U pole y t θ
  have hseg : p.speed ≠ 0 ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      ScaledAcousticJet.chartDenom α L p.height ≠ 0 ∧
      acousticOuterNumerator α L p.height
        (AffineMap.lineMap p.prevFirst (finiteAcousticPointJet .outgoing ε 0 p) s) ≠ 0 ∧
      acousticOuterSlope α
        (AffineMap.lineMap p.prevFirst (finiteAcousticPointJet .outgoing ε 0 p) s) ≠ 0 := h.1
  obtain ⟨h₁, -, h₃⟩ := hseg.2 0 (left_mem_Icc.mpr zero_le_one)
  have hprev : p.prevFirst = _ :=
    acousticCapComparisonFirst_eq_scaledAcousticGraphJet hR Ω θ y pole hcap U hU
  rw [AffineMap.lineMap_apply_zero, hprev] at h₃
  exact ⟨h₁, h₃⟩

/-- Section 6.3 and the limit `δ → 0` in Corollary 6.4: the undamped outer solution from an exact
phase. The interior phase is the seed `S₀`, which is regular for `κ > low` off the polar axis. The
graph `s = s₀` lies between the heights `low` and `K / 2`, and the graph `s = ε² a₂`, up to which
the seed is exact, lies below `low`. The pointwise bounds of the two comparisons hold at the heights
`κ ≥ -1/4` with a gap `ς`, and those of the seed for `low < κ ≤ K` with the gap `ς / 2`. The heights
of the solution are those of the exact phase with the parameter translated by `s₀ - 1`, and the
graph `s = ε² R₀` lies in the slab. The exact phase `hE` is an input, and `4 ≤ J` and `2 ^ 18 * F *
(3 / 2 - s₀) ≤ c * J` are assumed. -/
theorem DampingExactPhase.exists_continues {ε α L J K low c₀ C₀ A : ℝ} {Ω : Angles}
    {height ref₁ ref₂ : P → ℝ} {S₀ : Cover → ℝ} {k B₀ : ℕ} {t₀ a a₂ R₀ c F ς s₀ : ℝ} {U : P → ℝ}
    (hE : DampingExactPhase ε α L J Ω height (fun q ↦ S₀ (q.2.1, q.1, q.2.2)) ref₁ ref₂ k
      t₀ a a₂ R₀ c F ς B₀ U)
    (hε : 0 < ε) (hJ : 4 ≤ J) (hR : nullSphereRadius (α * L) = ε * J) (hk : 2 ≤ k)
    (hh : ContDiff ℝ ∞ height) (hhp : AcousticPhysicalPeriodic height)
    (hrate : ∀ x : P, fderiv ℝ height x (1, (0, 0), 0) < 0)
    (hstop : ∀ (θ : Angles) (y : UnitSphere), height (3 / 2, θ, (y : Space)) < -(1 / 4 : ℝ))
    (ht₀ : t₀ ≤ ε ^ 2 * a) (ha₂ : a₂ ≤ R₀) (hRD : ε ^ 2 * R₀ < 3 / 2)
    (hS : ∀ q : Cover, low < q.2.1 → q.2.2 ≠ 0 → ContDiffAt ℝ k S₀ q)
    (hSp : AcousticPhysicalPeriodic fun q : P ↦ S₀ (q.2.1, q.1, q.2.2))
    (hs₀ : s₀ ∈ Ioo (ε ^ 2 * a) (ε ^ 2 * a₂))
    (hlow : ∀ (θ : Angles) (y : UnitSphere), low < height (s₀, θ, (y : Space)))
    (hhigh : ∀ (θ : Angles) (y : UnitSphere), height (s₀, θ, (y : Space)) < K / 2)
    (hsep : ∀ (θ : Angles) (y : UnitSphere), height (ε ^ 2 * a₂, θ, (y : Space)) ≤ low)
    (hc : 0 < c) (hF : 0 < F) (hreach : 2 ^ 18 * F * (3 / 2 - s₀) ≤ c * J) (hς : 0 < ς)
    (hb₁ : ∀ t ∈ Ioc (ε ^ 2 * a) (ε ^ 2 * R₀), ∀ (θ : Angles) (y : UnitSphere),
      -(1 / 4) ≤ height (t, θ, (y : Space)) →
        DampingBudget ε α L c₀ C₀ A ς Ω ref₁ θ (height (t, θ, (y : Space))) y)
    (hb₂ : ∀ t ∈ Ioo (ε ^ 2 * R₀) (3 / 2), ∀ (θ : Angles) (y : UnitSphere),
      -(1 / 4) ≤ height (t, θ, (y : Space)) →
        DampingBudget ε α L c₀ C₀ A ς Ω ref₂ θ (height (t, θ, (y : Space))) y)
    (hbS : ∀ θ : Angles, ∀ κ ∈ Ioc low K, ∀ y : UnitSphere,
      DampingBudget ε α L c₀ C₀ A (ς / 2) Ω (fun q ↦ S₀ (q.2.1, q.1, q.2.2)) θ κ y) :
    ∃ (D : ℝ) (v : OuterDampingUndamped k ε α L J 1 D Ω),
      v.height = dampingShiftHeight height (s₀ - 1) ∧ ε ^ 2 * R₀ - s₀ + 1 < D ∧
        OuterDampingContinues v K low c₀ C₀ A (ς / 2) S₀ ∧
        ∀ (θ : Angles) (y : UnitSphere) (κ : ℝ), -(1 / 4 : ℝ) ≤ κ → κ ≤ height (s₀, θ, (y : Space)) →
          ∃ t ∈ Ico s₀ (3 / 2), height (t, θ, (y : Space)) = κ ∧
            ∀ᶠ q in 𝓝 ((κ, θ, (y : Space)) : P), ‖q.2.2‖ = 1 → v.graph q = U q := by
  let U₀ : P → ℝ := fun q ↦ S₀ (q.2.1, q.1, q.2.2)
  have hanti (e : Angles × Space) := strictAnti_damping_height hh hrate e
  have hε₂ : 0 < ε ^ 2 := pow_pos hε 2
  have ha₂R : ε ^ 2 * a₂ ≤ ε ^ 2 * R₀ := mul_le_mul_of_nonneg_left ha₂ hε₂.le
  -- The last graph and the interval of the cutoff.
  obtain ⟨D, hD, hDI⟩ := (((eventually_damping_height_lt hh.continuous hhp hstop).filter_mono
    nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hRD)).exists
  let e := (3 / 2 - D) / 4
  have he : 0 < e := by
    change 0 < (3 / 2 - D) / 4
    linarith only [hDI.2]
  have hsD : s₀ < D := (hs₀.2.trans_le ha₂R).trans hDI.1
  let tm := (ε ^ 2 * a + s₀) / 2
  have htm : ε ^ 2 * a < tm ∧ tm < s₀ := by
    constructor <;> simp only [tm] <;> linarith only [hs₀.1]
  have hreg {t : ℝ} (ht : t ∈ Ioo (ε ^ 2 * a) (3 / 2)) (θ : Angles) (y : UnitSphere) :
      ContDiffAt ℝ k U (height (t, θ, (y : Space)), θ, (y : Space)) :=
    hE.phase.smooth t ⟨ht₀.trans ht.1.le, ht.2⟩ θ y
  have hy0 (y : UnitSphere) : (y : Space) ≠ 0 := norm_ne_zero_iff.mp (by
    rw [mem_sphere_zero_iff_norm.mp y.property]
    exact one_ne_zero)
  have hU₀ (θ : Angles) (y : UnitSphere) {κ : ℝ} (hκ : low < κ) :
      ContDiffAt ℝ k U₀ (κ, θ, (y : Space)) :=
    ContDiffAt.comp (g := S₀) ((κ, θ, (y : Space)) : P) (hS (θ, κ, (y : Space)) hκ (hy0 y))
      (contDiffAt_snd.fst.prodMk (contDiffAt_fst.prodMk contDiffAt_snd.snd))
  have hD₂ : D + 3 * e < 3 / 2 := by
    have : e = (3 / 2 - D) / 4 := rfl
    linarith only [this, he]
  have hX : DampingExtension height U U₀ (ε ^ 2 * a) tm (ε ^ 2 * a₂) (D + e) (D + 2 * e)
      (D + 3 * e) k :=
    { height_smooth := hh
      height_rate := hrate
      start_lt := htm.1
      lt_overlap := htm.2.trans hs₀.2
      overlap_le := by linarith only [ha₂R, hDI.1, he]
      cut_lt := by linarith only [he]
      lt_stop := by linarith only [he]
      phase_smooth := fun t ht θ y ↦ hreg ⟨ht.1, ht.2.trans hD₂⟩ θ y
      interior_smooth := fun θ y κ hκ ↦ hU₀ θ y
        (((hlow θ y).trans (hanti (θ, (y : Space)) htm.2)).trans hκ)
      overlap := fun t ht θ y ↦ hE.seed t ht.2.le θ y }
  let g := dampingExtendGraph height U U₀ tm (D + e) (D + 2 * e) (D + 3 * e)
  have hg : ContDiff ℝ k g := hX.contDiff_graph
  have hk₂ : (2 : ℕ∞ω) ≤ k := by exact_mod_cast hk
  have hgU {t : ℝ} (ht : t ∈ Icc s₀ D) (θ : Angles) (y : UnitSphere) :
      ∀ᶠ q in 𝓝 ((height (t, θ, (y : Space)), θ, (y : Space)) : P), ‖q.2.2‖ = 1 → g q = U q :=
    hX.eventually_eq_phase ⟨hs₀.1.trans_le ht.1, ht.2.trans_lt (by linarith only [he])⟩ θ y
  have hin {t : ℝ} (ht : t ∈ Icc s₀ D) : t ∈ Ioo (ε ^ 2 * a) (3 / 2) :=
    ⟨hs₀.1.trans_le ht.1, ht.2.trans_lt hDI.2⟩
  have hzero : ∀ t ∈ Icc s₀ D, ∀ (θ : Angles) (pole y : UnitSphere),
      (y : Space) ∈ acousticSphericalCap pole (1 / 2) →
        DampingZeroBounds ε α L J c F Ω height g pole y t θ := by
    intro t ht θ pole y hy
    have h := hE.zero t (hin ht) θ pole y hy
    unfold DampingZeroBounds at h ⊢
    rwa [dampingZeroPoint_congr_sphere hR Ω height hy t θ (hg.of_le hk₂).contDiffAt
      ((hreg (hin ht) θ y).of_le hk₂) (hgU ht θ y)]
  have heq : ∀ t ∈ Icc s₀ D, ∀ (θ : Angles) (y : UnitSphere),
      scaledAcousticGraphRhs α L 0 (fun s ↦ g (dampingOrbit ε Ω θ s)) 0
        (height (t, θ, (y : Space))) y = 0 := by
    intro t ht θ y
    have hcap := pole_mem_acousticSphericalCap y (r := 1 / 2) (by norm_num)
    obtain ⟨hden, hsl⟩ := (hzero t ht θ y y hcap).nondegenerate hR hcap
      ((hg.of_le hk₂).contDiffAt.differentiableAt (by simp))
    obtain ⟨b, hb⟩ := exists_acoustic_orthonormalBasis_radial y
    rw [scaledAcousticGraphRhs_congr_sphere (α := α) (L := L) (δ := 0)
      (contDiffAt_dampingOrbit_comp (ε := ε) (Ω := Ω) (hg.of_le hk₂).contDiffAt (by simp))
      (contDiffAt_dampingOrbit_comp (ε := ε) (Ω := Ω) ((hreg (hin ht) θ y).of_le hk₂) (by simp))
      (eventually_dampingOrbit_sphere (hgU ht θ y)) b hb hden hsl]
    exact hE.phase.equation t ⟨ht₀.trans (hin ht).1.le, (hin ht).2⟩ θ y
  have hreach' : 2 ^ 18 * F * (D - s₀) ≤ c * J := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hreach
    linarith only [hDI.2]
  obtain ⟨v, hvh, hvg⟩ := exists_outerDampingUndamped hε hsD hJ hR hh hhp hrate hg
    (hX.graph_periodic hhp hE.phase.periodic hSp) heq hc hF hzero hreach'
  have hv₁ (θ : Angles) (y : UnitSphere) :
      v.height (1, θ, (y : Space)) = height (s₀, θ, (y : Space)) := by
    rw [hvh]
    change height (1 + (s₀ - 1), θ, (y : Space)) = _
    rw [add_sub_cancel]
  have hint (θ : Angles) (y : UnitSphere) {κ : ℝ} (hκ : low < κ) :
      g (κ, θ, (y : Space)) = U₀ (κ, θ, (y : Space)) :=
    hX.eq_interior ((hsep θ y).trans_lt hκ)
  -- The heights below the first graph are attained on the slab.
  have hslab (θ : Angles) (y : UnitSphere) {κ : ℝ} (h₁ : -(1 / 4 : ℝ) ≤ κ)
      (h₂ : κ ≤ height (s₀, θ, (y : Space))) : ∃ t ∈ Icc s₀ D, height (t, θ, (y : Space)) = κ := by
    have hcont : ContinuousOn (fun t : ℝ ↦ height (t, θ, (y : Space))) (Icc s₀ D) :=
      (hh.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    exact intermediate_value_Icc' hsD.le hcont ⟨(hD θ y).le.trans h₁, h₂⟩
  refine ⟨_, v, hvh, by linarith only [hDI.1], ⟨?_, ?_, ?_, ?_, half_pos hς, ?_⟩, fun θ y κ h₁ h₂ ↦ ?_⟩
  · exact fun θ y ↦ hv₁ θ y ▸ hlow θ y
  · exact fun θ y ↦ hv₁ θ y ▸ hhigh θ y
  · intro θ y
    rw [hvh]
    change height (1 + (D - s₀) + (s₀ - 1), θ, (y : Space)) < _
    rw [show 1 + (D - s₀) + (s₀ - 1) = D by ring]
    exact hD θ y
  · intro θ κ hκ y
    rw [hvg]
    exact hint θ y hκ.1
  · intro θ κ hκ y
    rw [hvg]
    rcases lt_or_ge low κ with hlt | hge
    · refine (hbS θ κ ⟨hlt, hκ.2⟩ y).congr_sphere ((hU₀ θ y hlt).of_le hk₂)
        (hg.of_le hk₂).contDiffAt ?_
      have hev : ∀ᶠ q : P in 𝓝 (κ, θ, (y : Space)), low < q.1 :=
        continuousAt_fst.eventually (Ioi_mem_nhds hlt)
      filter_upwards [hev] with q hq hn
      exact (hint q.2.1 ⟨q.2.2, mem_sphere_zero_iff_norm.mpr hn⟩ hq).symm
    · -- The height is attained on the slab.
      obtain ⟨t, ht, hte⟩ := hslab θ y hκ.1 (hge.trans (hlow θ y).le)
      have hte' : height (t, θ, (y : Space)) = κ := hte
      have hκt : -(1 / 4) ≤ height (t, θ, (y : Space)) := hte'.symm ▸ hκ.1
      have hbU : DampingBudget ε α L c₀ C₀ A (ς / 2) Ω U θ (height (t, θ, (y : Space))) y := by
        rcases le_or_gt t (ε ^ 2 * R₀) with htR | htR
        · exact hE.budget_transition t ⟨(hin ht).1, htR⟩ θ y (hb₁ t ⟨(hin ht).1, htR⟩ θ y hκt)
        · exact hE.budget_outgoing t ⟨htR, (hin ht).2⟩ θ y (hb₂ t ⟨htR, (hin ht).2⟩ θ y hκt)
      rw [← hte']
      exact hbU.congr_sphere ((hreg (hin ht) θ y).of_le hk₂) (hg.of_le hk₂).contDiffAt
        ((hgU ht θ y).mono fun q hq hn ↦ (hq hn).symm)
  · obtain ⟨t, ht, hte⟩ := hslab θ y h₁ h₂
    refine ⟨t, ⟨ht.1, ht.2.trans_lt hDI.2⟩, hte, ?_⟩
    rw [hvg, ← hte]
    exact hgU ht θ y

end NLW
