module

public import NLW.Acoustic.OuterChartDataComparison
public import NLW.Acoustic.OuterChartDataExact
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The Cauchy data of the outgoing problem given by the transition layer

Section 4.3, (4.16) and the first bound of (4.24). On the section `s₀ = ε² R₀` the data are the
differences of the velocity and of the potential of the transition layer to the outgoing ones. They
are multiplied by a cutoff in the slow position. Under the hypotheses of the theorems below they are
smooth and periodic in the angles. At order zero, on the sets `Y₂ i` and for `ε` below a number
depending on `R₀`, the velocity is at most a constant times `ε² (1 + log R₀)`, and the constant does
not depend on `R₀`.
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

variable {P : Type*} {N Λ : ℕ} {ε : P → ℝ} {lam : P → ℝ × ℝ → ℝ}
  {Y₂ Y₁ Y : P → Set (ℝ × ℝ)} {χ χ₂ heat Γ : P → ℝ × ℝ → ℝ} {E : OuterChartEntry P}
  {f Q₀ : P → InwardTraceParameters → ℝ} {c₀ γ₀ Γmax ℓ : ℝ} {X : OuterChartTransition P}
  {e : ℕ → ℝ}

/-- The velocity of the transition layer minus the outgoing velocity on the section
`r = R₀`, cut off in the slow position. -/
@[expose] noncomputable def outerChartStartVelocity (N Λ : ℕ) (ε : P → ℝ)
    (lam : P → ℝ × ℝ → ℝ) (Y₁ : P → Set (ℝ × ℝ)) (χ χ₂ heat Γ : P → ℝ × ℝ → ℝ)
    (E : OuterChartEntry P) (f : P → InwardTraceParameters → ℝ) (ℓ : ℝ)
    (X : OuterChartTransition P) (e : ℕ → ℝ) (p : OuterChartIndexed e ε) :
    InwardTraceParameters → ℝ :=
  outerChartCut (χ₂ p.1.2) fun z ↦ outerChartVelocityGap N Λ ε lam Y₁ χ heat Γ E f ℓ X e p
    (outerChartStart p.1.1, z)

/-- The potential of the transition layer minus the outgoing potential on the section
`r = R₀`, cut off in the slow position. -/
@[expose] noncomputable def outerChartStartPotential (N Λ : ℕ) (ε : P → ℝ)
    (lam : P → ℝ × ℝ → ℝ) (Y₁ : P → Set (ℝ × ℝ)) (χ χ₂ heat : P → ℝ × ℝ → ℝ)
    (E : OuterChartEntry P) (f : P → InwardTraceParameters → ℝ) (ℓ : ℝ)
    (X : OuterChartTransition P) (e : ℕ → ℝ) (p : OuterChartIndexed e ε) :
    InwardTraceParameters → ℝ :=
  outerChartCut (χ₂ p.1.2) fun z ↦ outerChartPotentialGap N Λ ε lam Y₁ χ heat E f ℓ X e p
    (outerChartStart p.1.1, z)

private theorem start_mem {n : ℕ} {Y : Set (ℝ × ℝ)} {z : InwardTraceParameters} (hz : z.1 ∈ Y) :
    ((outerChartStart n, z) : OuterChartPoint) ∈ outerChartBand (outerChartStart n) Y :=
  ⟨⟨by linarith, by linarith⟩, hz⟩

/-- A cut function which is periodic in the angles over the chart is periodic. -/
private theorem cut_periodic {c : ℝ × ℝ → ℝ} {Y : Set (ℝ × ℝ)} {g : InwardTraceParameters → ℝ}
    (hc : ∀ y ∉ Y, c y = 0)
    (hg : ∀ z : InwardTraceParameters, z.1 ∈ Y → ∀ k, g (z + (outerChartTurn k).2) = g z) :
    OuterChartPeriodic fun z ↦ outerChartCut c g z.2 := by
  refine outerChartPeriodic_iff_turn.mpr fun z k ↦ ?_
  have h₁ : (z + outerChartTurn k).2 = z.2 + (outerChartTurn k).2 := rfl
  have h₂ : (z.2 + (outerChartTurn k).2).1 = z.2.1 := add_zero _
  unfold outerChartCut
  rw [h₁, h₂]
  by_cases hz : z.2.1 ∈ Y
  · rw [hg _ hz k]
  · rw [hc _ hz, zero_mul, zero_mul]

namespace OuterChartArrival

variable (H : OuterChartArrival N Λ ε lam Y₁ Y χ heat E f) (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ)
  (hX : OuterChartTransitionBounds ε Y Q₀ c₀ X) (he : ∀ n, e n ≤ X.threshold n)
  (hI : OuterChartInputBounds (fun p : OuterChartIndexed e ε ↦ ε p.1.2)
    (outerChartFull N Λ ε lam Y₁ χ heat E f ℓ X e)) (h₂ : OuterChartCutoffs Y₂ Y₁ χ₂)
include H hN hΛ hX he hI h₂

theorem startPotential_smooth (p : OuterChartIndexed e ε) : ContDiff ℝ ∞
    (outerChartStartPotential N Λ ε lam Y₁ χ χ₂ heat E f ℓ X e p) := by
  refine h₂.contDiff_cut H.isOpen p.1.2 ?_
  exact (H.contDiffOn_potentialGap hN hΛ hX he hI p).comp
    (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz ↦ start_mem (H.subset _ hz)

omit hN hΛ hI h₂ in
/-- The scaled point of the graph on the initial section. -/
private theorem graph_mem (p : OuterChartIndexed e ε) {z : InwardTraceParameters}
    (hz : z.1 ∈ Y₁ p.1.2) :
    ((ε p.1.2 * X.graph p.1.1 p.1.2 (outerChartStart p.1.1, z), z) : OutgoingJetPoint) ∈
      outerChartNear (Y p.1.2) ∩ outerChartJetDomain (ε p.1.2) := by
  let v : {i // ε i ≤ X.threshold p.1.1} → P := Subtype.val
  have H' := H.reindex v
  let i₀ : {i // ε i ≤ X.threshold p.1.1} := ⟨p.1.2, p.2.trans (he _)⟩
  have hM := fun i : {i // ε i ≤ X.threshold p.1.1} ↦ hX.small p.1.1 i.1 i.2
  have h₁ : ((X.graph p.1.1 p.1.2 (outerChartStart p.1.1, z), z) : OutgoingJetPoint) ∈
      outerChartStrip (X.size p.1.1) (Y p.1.2) :=
    ⟨(hX.moving p.1.1).graph_mem i₀ _ (start_mem (H.subset _ hz)), H.subset _ hz⟩
  exact ⟨(H'.entry.stretch_near hM i₀ h₁).1, H'.entry.stretch_jet hM i₀ h₁⟩

omit H hN hΛ hX he hI h₂ in
private theorem turned (p : OuterChartIndexed e ε) (z : InwardTraceParameters) (k : Fin 2) :
    ((ε p.1.2 * X.graph p.1.1 p.1.2 (outerChartStart p.1.1, z), z + (outerChartTurn k).2) :
      OutgoingJetPoint) = (ε p.1.2 * X.graph p.1.1 p.1.2 (outerChartStart p.1.1, z), z) +
        outerChartTurn k := Prod.ext (add_zero _).symm rfl

theorem startPotential_periodic (p : OuterChartIndexed e ε) : OuterChartPeriodic fun z ↦
    outerChartStartPotential N Λ ε lam Y₁ χ χ₂ heat E f ℓ X e p z.2 := by
  refine cut_periodic (fun y hy ↦ (h₂.eq_zero _ y hy).eq_of_nhds) fun z hz k ↦ ?_
  obtain ⟨h₃, h₄⟩ := H.graph_mem hX he p hz
  have hi := p.2.trans (he _)
  have h₅ := hX.graph_turn p.1.1 p.1.2 hi z (H.subset _ hz) k
  have h₆ := hX.pot_turn p.1.1 p.1.2 hi z (H.subset _ hz) k
  unfold outerChartPotentialGap outerChartLayerPotential
  dsimp only
  rw [h₅, h₆, turned p z k, H.entry.inward_turn _ _ h₃,
    hI.potential_torus hN hΛ p _ h₄]

theorem startVelocity_periodic (hlay : ∀ n i, ε i ≤ X.threshold n → ∀ z ∈ outerChartSlab (Y i),
      ∀ k, X.layer n i (outerChartStart n, z + (outerChartTurn k).2) =
        X.layer n i (outerChartStart n, z)) (p : OuterChartIndexed e ε) :
    OuterChartPeriodic fun z ↦
      outerChartStartVelocity N Λ ε lam Y₁ χ χ₂ heat Γ E f ℓ X e p z.2 := by
  refine cut_periodic (fun y hy ↦ (h₂.eq_zero _ y hy).eq_of_nhds) fun z hz k ↦ ?_
  obtain ⟨h₃, h₄⟩ := H.graph_mem hX he p hz
  have hi := p.2.trans (he _)
  have h₅ := hX.graph_turn p.1.1 p.1.2 hi z (H.subset _ hz) k
  have h₆ := hlay p.1.1 p.1.2 hi z (H.subset _ hz) k
  have h₇ : (z + (outerChartTurn k).2).1 = z.1 := add_zero _
  unfold outerChartVelocityGap outerChartLayerVelocity
  dsimp only
  rw [h₅, h₆, h₇, turned p z k, H.entry.wave_turn _ _ h₃,
    hI.velocity_torus hN hΛ p _ h₄]

omit h₂ in
/-- (4.16) on the initial section. -/
private theorem exists_start_eq (Γ : P → ℝ × ℝ → ℝ) (n : ℕ) :
    ∃ r : {i // ε i ≤ X.threshold n} → InwardTraceParameters → ℝ,
      OuterChartSlabBounded (fun i ↦ Y i.1) r ∧ ∀ i (hi : ε i ≤ e n), ∀ z ∈ outerChartSlab (Y i),
        outerChartVelocityGap N Λ ε lam Y₁ χ heat Γ E f ℓ X e ⟨(n, i), hi⟩ (outerChartStart n, z) =
          ε i ^ 2 * (outerChartStart n - layerRoot (Γ i z.1) (outerChartStart n) +
            outerChartMatchConstant N Λ ε E
              (outerChartFirstInput N Λ ε lam Y₁ χ heat E f ℓ fun _ _ ↦ 0) Q₀ c₀ i z) +
                ε i ^ 3 * r ⟨i, hi.trans (he n)⟩ z := by
  obtain ⟨r, hr, hre⟩ := H.full_match hN hΛ hX (fun i z ↦ Γ i z.1) ℓ he hI n
  refine ⟨fun i z ↦ r i (outerChartStart n, z), fun k ↦ ?_, fun i hi z hz ↦
    hre i hi _ (start_mem hz)⟩
  have ho (i : {i // ε i ≤ X.threshold n}) := H.entry.isOpen_slab i.1
  have hs (i : {i // ε i ≤ X.threshold n}) :
      outerChartSlab (Y i.1) ⊆ outerChartSlab (Y i.1) := subset_rfl
  exact (hr k).comp_slope ((OuterChartJetSlope.const fun _ ↦ outerChartStart n).prodMk
    (OuterChartJetSlope.linear (fun _ ↦ ContinuousLinearMap.id ℝ InwardTraceParameters)
      fun _ ↦ le_rfl) ho hs) (fun i ↦ isOpen_outerChartBand (H.entry.isOpen i.1))
        (fun _ ↦ subset_rfl) ho hs (fun i z hz ↦ start_mem hz) fun i z hz ↦ start_mem hz

variable (hQ : OuterChartSlabBounded Y Q₀) (hΓ : OuterChartDensity Y₁ Γ γ₀ Γmax)
include hQ hΓ

theorem startVelocity_smooth (p : OuterChartIndexed e ε) : ContDiff ℝ ∞
    (outerChartStartVelocity N Λ ε lam Y₁ χ χ₂ heat Γ E f ℓ X e p) := by
  refine h₂.contDiff_cut H.isOpen p.1.2 ?_
  obtain ⟨r, hr, hre⟩ := H.exists_start_eq hN hΛ hX he hI Γ p.1.1
  have hsub : outerChartSlab (Y₁ p.1.2) ⊆ outerChartSlab (Y p.1.2) := fun _ hz ↦ H.subset _ hz
  have hC := ((H.matchConstant_bounded hN hΛ hQ c₀ ℓ 0).1 p.1.2).mono hsub
  have hr' := ((hr 0).1 ⟨p.1.2, p.2.trans (he _)⟩).mono hsub
  have hu : ContDiffOn ℝ ∞ (fun z : InwardTraceParameters ↦
      layerRoot (Γ p.1.2 z.1) (outerChartStart p.1.1)) (outerChartSlab (Y₁ p.1.2)) := fun z hz ↦ by
    have h₃ : ContDiffAt ℝ ∞ (fun z : InwardTraceParameters ↦
        ((Γ p.1.2 z.1, outerChartStart p.1.1) : ℝ × ℝ)) z :=
      (ContDiffAt.comp (g := Γ p.1.2) z (((hΓ.bounded 0).1 p.1.2).contDiffAt
        ((H.isOpen p.1.2).mem_nhds hz)) contDiffAt_fst).prodMk contDiffAt_const
    exact (ContDiffAt.comp (g := fun q : ℝ × ℝ ↦ layerRoot q.1 q.2) z (contDiffAt_layer_root
      (hΓ.pos.trans_le (hΓ.mem _ _ hz).1)) h₃).contDiffWithinAt
  refine ((contDiffOn_const.mul ((contDiffOn_const.sub hu).add hC)).add
    (contDiffOn_const.mul hr')).congr fun z hz ↦ hre p.1.2 p.2 z (hsub hz)

omit hQ in
/-- The first bound of (4.24) at the order zero, with a bound `C₂` of the function `β` of (4.16)
over the charts as a hypothesis: on the slow positions in `Y₂ i` the velocity data are at most
`(|Γmax| + C₂ + 1) ε² (1 + log R₀)` for `ε` below a number depending on the family and on `R₀ = n +
2`. -/
theorem startVelocity_le_of_bound {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hCb : ∀ i, ∀ z ∈ outerChartSlab (Y i), |outerChartMatchConstant N Λ ε E
      (outerChartFirstInput N Λ ε lam Y₁ χ heat E f ℓ fun _ _ ↦ 0) Q₀ c₀ i z| ≤ C₂) (n : ℕ) :
    ∃ ε₁ > (0 : ℝ), ∀ i (hi : ε i ≤ e n), ε i ≤ ε₁ → ∀ z : InwardTraceParameters, z.1 ∈ Y₂ i →
      |outerChartStartVelocity N Λ ε lam Y₁ χ χ₂ heat Γ E f ℓ X e ⟨(n, i), hi⟩ z| ≤
        (|Γmax| + C₂ + 1) * (ε i ^ 2 * (1 + Real.log (outerChartStart n))) := by
  obtain ⟨r, hr, hre⟩ := H.exists_start_eq hN hΛ hX he hI Γ n
  obtain ⟨D, hD, hDb⟩ := (hr 0).bound
  refine ⟨1 / (D + 1), by positivity, fun i hi hi₁ z hz ↦ ?_⟩
  have hR : 1 ≤ outerChartStart n := by
    unfold outerChartStart
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlog := Real.log_nonneg hR
  have hz₁ : z.1 ∈ Y₁ i := by
    by_contra h₃
    have h₄ := (h₂.eq_zero i _ h₃).eq_of_nhds
    rw [h₂.eq_one i _ hz] at h₄
    exact one_ne_zero h₄
  have hzY : z ∈ outerChartSlab (Y i) := H.subset i hz₁
  have hε := H.entry.small i
  have hm := hΓ.mem i _ hz₁
  have hd := layer_root_right_defect (hΓ.pos.trans_le hm.1) hR
  have h₃ : |outerChartStart n - layerRoot (Γ i z.1) (outerChartStart n)| ≤
      |Γmax| * Real.log (outerChartStart n) := by
    rw [abs_of_nonneg hd.1]
    exact hd.2.trans (mul_le_mul_of_nonneg_right (hm.2.trans (le_abs_self _)) hlog)
  have h₄ : ε i * |r ⟨i, hi.trans (he n)⟩ z| ≤ 1 := by
    have h₅ : ε i * (D + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp hi₁
    have h₆ := mul_le_mul_of_nonneg_left (hDb ⟨i, hi.trans (he n)⟩ z hzY) hε.1.le
    linarith [hε.1]
  have h₅ : outerChartStartVelocity N Λ ε lam Y₁ χ χ₂ heat Γ E f ℓ X e ⟨(n, i), hi⟩ z =
      ε i ^ 2 * (outerChartStart n - layerRoot (Γ i z.1) (outerChartStart n) +
        outerChartMatchConstant N Λ ε E (outerChartFirstInput N Λ ε lam Y₁ χ heat E f ℓ
          fun _ _ ↦ 0) Q₀ c₀ i z + ε i * r ⟨i, hi.trans (he n)⟩ z) := by
    refine (h₂.cut_eq i _ hz).trans ((hre i hi z hzY).trans ?_)
    ring
  rw [h₅, abs_mul, abs_of_nonneg (sq_nonneg _), mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  have h₆ := hCb i z hzY
  rw [abs_mul, abs_of_pos hε.1]
  nlinarith [mul_nonneg hC₂ hlog, abs_nonneg Γmax]

/-- The first bound of (4.24) at the order zero: on the slow positions in `Y₂ i` the velocity data
are at most `B₀ ε² (1 + log R₀)` for `ε` below a number depending on `R₀ = n + 2`. The constant `B₀`
does not depend on `R₀`. -/
theorem exists_startVelocity_le : ∃ B₀, 0 ≤ B₀ ∧ ∀ n, ∃ ε₁ > (0 : ℝ), ∀ i (hi : ε i ≤ e n),
    ε i ≤ ε₁ → ∀ z : InwardTraceParameters, z.1 ∈ Y₂ i →
      |outerChartStartVelocity N Λ ε lam Y₁ χ χ₂ heat Γ E f ℓ X e ⟨(n, i), hi⟩ z| ≤
        B₀ * (ε i ^ 2 * (1 + Real.log (outerChartStart n))) := by
  obtain ⟨C₂, hC₂, hCb⟩ := (H.matchConstant_bounded hN hΛ hQ c₀ ℓ 0).bound
  exact ⟨|Γmax| + C₂ + 1, by positivity, fun n ↦
    H.startVelocity_le_of_bound hN hΛ hX he hI h₂ hΓ hC₂ hCb n⟩

end OuterChartArrival

end NLW
