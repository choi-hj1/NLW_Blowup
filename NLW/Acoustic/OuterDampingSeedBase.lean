module

public import NLW.Acoustic.OuterDampingUndamped
public import NLW.Acoustic.OuterDampingBudget
public import NLW.Acoustic.AcousticEndpointPatch
public import NLW.Radial.Asymptotic
import NLW.Acoustic.OuterDampingClose
import NLW.Radial.RatioExpansion
import all NLW.Acoustic.FinitePhysicalTensorSolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The interior phases of the seed near the outer solution

Proposition 6.1 and Corollary 6.4. The outer seed is the sum of a radial background, of an
approximation which is tapered above `K / 4`, and of a correction read from the smooth fields `R δ`
on the ball. The corrections depend on the damping in a Lipschitz way with `k` derivatives. The
exact undamped outer solution continues the undamped seed. Adding the difference of the corrections
to its graph gives the family of interior phases near the first graph.

The results summarized here hold under the hypotheses of `exists_base_close` and
`dampingSeedExact_of_data`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Chart" => ℝ × ℝ × Space
local notation "Cover" => Angles × ℝ × Space
local notation "P" => AcousticPhysicalSectionPoint

/-- Section 6.1: the outer seed with the correction read from the field `R` in the hyperbolic
coordinate of the ball. -/
@[expose] def dampingSeed (α L K ε : ℝ) (Gb : ℝ → ℝ) (Q : Cover → ℝ) (R : Slow → ℝ) (q : Cover) :
    ℝ :=
  Gb q.2.1 + (1 - acousticRamp (K / 4) (K / 2) q.2.1) * Q q +
    (ε / 2) * R (q.1, Real.sinh (radialXi α L q.2.1) • q.2.2)

/-- The point of the ball over a point of the profile. -/
def dampingBallMap (α L : ℝ) (q : P) : Slow := (q.2.1, Real.sinh (radialXi α L q.1) • q.2.2)

/-- The interior phases near the first graph: the undamped graph plus the
difference of the corrections, cut off below the height `low₀`. -/
def dampingBase (α L ε low₀ : ℝ) (graph : P → ℝ) (R : ℝ → Slow → ℝ) (δ : ℝ) (q : P) : ℝ :=
  graph q + acousticRamp (low₀ / 2) (3 * low₀ / 4) q.1 *
    ((ε / 2) * (R δ (dampingBallMap α L q) - R 0 (dampingBallMap α L q)))

/-- The interior phase given by a seed on the cover, as a function of the
height, the angles and the direction. -/
@[expose] def dampingSeedPhase (S : Cover → ℝ) (q : P) : ℝ := S (q.2.1, q.1, q.2.2)

/-- Section 6.1: the undamped seed is regular for `κ > low` off the polar axis, it has period one in
the angles, and it solves the undamped scaled equation for `low < κ < K`. -/
structure DampingSeedExact (ε α L K low : ℝ) (Ω : Angles) (k : ℕ) (S : Cover → ℝ) : Prop where
  smooth : ∀ q : Cover, low < q.2.1 → q.2.2 ≠ 0 → ContDiffAt ℝ k S q
  periodic : AcousticPhysicalPeriodic (dampingSeedPhase S)
  equation : ∀ θ : Angles, ∀ κ ∈ Ioo low K, ∀ y : UnitSphere,
    scaledAcousticGraphRhs α L 0 (fun s : Chart ↦ S (s.1 • (ε⁻¹ • Ω) + θ, s.2)) 0 κ y = 0

/-- Proposition 6.1: a family of outer seeds whose corrections are Lipschitz in the damping with `k`
derivatives and which solve the scaled equation at the damping `δ` for `low₀ < κ < K`. The
approximation `Q` has `N` derivatives there off the polar axis. All data have period one in the
angles. -/
structure DampingSeedFamily (α L K ε low₀ cap C : ℝ) (k N : ℕ) (Ω : Angles) (Gb : ℝ → ℝ)
    (Q : Cover → ℝ) (R : ℝ → Slow → ℝ) : Prop where
  alpha_pos : 0 < α
  scale_pos : 0 < L
  cut_pos : 0 < K
  scale_cut : α * L * K ≤ 1 / 2
  low_pos : 0 < low₀
  low_lt : low₀ < K
  cap_pos : 0 < cap
  const_nonneg : 0 ≤ C
  order : 2 ≤ N
  order_le : N ≤ k
  background_smooth : ∀ κ > 0, ContDiffAt ℝ ∞ Gb κ
  approx_smooth : ∀ q : Cover, q.2.1 ∈ Ioo low₀ K → q.2.2 ≠ 0 → ContDiffAt ℝ N Q q
  approx_periodic : ∀ i : Fin 2, ∀ q : Cover,
    Q (q.1 + Fin.cases (1, 0) (fun _ ↦ (0, 1)) i, q.2) = Q q
  smooth : ∀ δ ∈ Icc 0 cap, ContDiff ℝ k (R δ)
  periodic : ∀ δ ∈ Icc 0 cap, ∀ i : Fin 2, ∀ z : Slow,
    R δ (z.1 + Fin.cases (1, 0) (fun _ ↦ (0, 1)) i, z.2) = R δ z
  lipschitz : ∀ δ ∈ Icc 0 cap, ∀ i ≤ k, ∀ z : Slow,
    ‖iteratedFDeriv ℝ i (fun z ↦ R δ z - R 0 z) z‖ ≤ C * δ
  equation : ∀ δ ∈ Icc 0 cap, ∀ θ : Angles, ∀ κ ∈ Ioo low₀ K, ∀ y : UnitSphere,
    scaledAcousticGraphRhs α L δ (fun s : Chart ↦ dampingSeed α L K ε Gb Q (R δ)
      (s.1 • (ε⁻¹ • Ω) + θ, s.2)) 0 κ y = 0

/-- Corollary 6.4: the exact undamped outer solution `v` continues the undamped seed `S`. Its first
graph lies between the heights `low₀` and `K / 2`, where the seed is exact, and its last graph
beyond the light cone. The graph agrees with the seed for `low₀ < κ < 2K` and has the radial,
angular and clock bounds with a gap `ς > 0` for `-1/4 ≤ κ ≤ K`. -/
structure OuterDampingContinues {k : ℕ} {ε α L J a D : ℝ} {Ω : Angles}
    (v : OuterDampingUndamped k ε α L J a D Ω) (K low₀ c₀ C₀ A ς : ℝ) (S : Cover → ℝ) : Prop where
  start_low : ∀ (θ : Angles) (y : UnitSphere), low₀ < v.height (a, θ, (y : Space))
  start_high : ∀ (θ : Angles) (y : UnitSphere), v.height (a, θ, (y : Space)) < K / 2
  stop : ∀ (θ : Angles) (y : UnitSphere), v.height (D, θ, (y : Space)) < -(1 / 4)
  agree : ∀ θ : Angles, ∀ κ ∈ Ioo low₀ (2 * K), ∀ y : UnitSphere,
    v.graph (κ, θ, (y : Space)) = S (θ, κ, (y : Space))
  gap_pos : 0 < ς
  budget : ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ y : UnitSphere,
    DampingBudget ε α L c₀ C₀ A ς Ω v.graph θ κ y

theorem contDiffAt_dampingBallMap {α L : ℝ} (hα : 0 < α) (hL : 0 < L) {q : P} (hq : 0 < q.1) :
    ContDiffAt ℝ ∞ (dampingBallMap α L) q := by
  have hξ : ContDiffAt ℝ ∞ (fun z : P ↦ radialXi α L z.1) q :=
    ContDiffAt.comp (g := radialXi α L) q (contDiffAt_radial_xi hα hL hq) contDiffAt_fst
  exact contDiffAt_snd.fst.prodMk (hξ.sinh.smul contDiffAt_snd.snd)

namespace DampingSeedFamily

variable {α L K ε low₀ cap C : ℝ} {k N : ℕ} {Ω : Angles} {Gb : ℝ → ℝ} {Q : Cover → ℝ}
  {R : ℝ → Slow → ℝ} (h : DampingSeedFamily α L K ε low₀ cap C k N Ω Gb Q R)

include h

/-- The seed is regular off the polar axis at the heights above `low₀`. -/
theorem contDiffAt_seed {δ : ℝ} (hδ : δ ∈ Icc 0 cap) {q : Cover} (hq : low₀ < q.2.1)
    (hq0 : q.2.2 ≠ 0) : ContDiffAt ℝ N (dampingSeed α L K ε Gb Q (R δ)) q := by
  have hκ : 0 < q.2.1 := h.low_pos.trans hq
  have h₁ : ContDiffAt ℝ N (fun z : Cover ↦ Gb z.2.1) q :=
    ContDiffAt.comp (g := Gb) q ((h.background_smooth _ hκ).of_le (by simp)) contDiffAt_snd.fst
  have hξ : ContDiffAt ℝ N (fun z : Cover ↦ radialXi α L z.2.1) q :=
    ContDiffAt.comp (g := radialXi α L) q
      ((contDiffAt_radial_xi h.alpha_pos h.scale_pos hκ).of_le (by simp)) contDiffAt_snd.fst
  have h₃ : ContDiffAt ℝ N (fun z : Cover ↦
      R δ (z.1, Real.sinh (radialXi α L z.2.1) • z.2.2)) q :=
    ContDiffAt.comp (g := R δ) q ((h.smooth δ hδ).of_le (by exact_mod_cast h.order_le)).contDiffAt
      (contDiffAt_fst.prodMk (hξ.sinh.smul contDiffAt_snd.snd))
  have h₂ : ContDiffAt ℝ N (fun z : Cover ↦ (1 - acousticRamp (K / 4) (K / 2) z.2.1) * Q z) q := by
    have hK := h.cut_pos
    rcases lt_or_ge q.2.1 K with hlt | hge
    · have hr : ContDiffAt ℝ N (fun z : Cover ↦ acousticRamp (K / 4) (K / 2) z.2.1) q :=
        ContDiffAt.comp (g := acousticRamp (K / 4) (K / 2)) q
          ((contDiff_acousticRamp _ _).of_le (by simp)).contDiffAt contDiffAt_snd.fst
      exact (contDiffAt_const.sub hr).mul (h.approx_smooth q ⟨hq, hlt⟩ hq0)
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have hc : ∀ᶠ z : Cover in 𝓝 q, K / 2 < z.2.1 :=
        continuousAt_snd.fst.eventually (Ioi_mem_nhds (by linarith only [hge, hK]))
      filter_upwards [hc] with z hz
      rw [acousticRamp_eq_one (by linarith only [hK]) hz.le, sub_self, zero_mul]
  exact (h₁.add h₂).add (contDiffAt_const.mul h₃)

/-- The seed is periodic in the angles. -/
theorem seed_periodic {δ : ℝ} (hδ : δ ∈ Icc 0 cap) (i : Fin 2) (q : Cover) :
    dampingSeed α L K ε Gb Q (R δ) (q.1 + Fin.cases (1, 0) (fun _ ↦ (0, 1)) i, q.2) =
      dampingSeed α L K ε Gb Q (R δ) q := by
  simp only [dampingSeed]
  rw [h.approx_periodic i q, h.periodic δ hδ i (q.1, Real.sinh (radialXi α L q.2.1) • q.2.2)]

/-- If the graph is of class `C^k`, so are the interior phases, on the whole
lifted section. -/
theorem contDiff_base {graph : P → ℝ} (hg : ContDiff ℝ k graph) {δ : ℝ} (hδ : δ ∈ Icc 0 cap) :
    ContDiff ℝ k (dampingBase α L ε low₀ graph R δ) := by
  have h0 : (0 : ℝ) ∈ Icc 0 cap := ⟨le_rfl, h.cap_pos.le⟩
  have hl := h.low_pos
  refine hg.add (contDiff_iff_contDiffAt.mpr fun q ↦ ?_)
  rcases lt_or_ge q.1 (low₀ / 2) with hq | hq
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually (Iio_mem_nhds hq)] with z hz
    rw [acousticRamp_eq_zero (by linarith only [hl]) (le_of_lt hz), zero_mul]
  · have hΞ : ContDiffAt ℝ k (dampingBallMap α L) q :=
      (contDiffAt_dampingBallMap h.alpha_pos h.scale_pos (by linarith only [hq, hl])).of_le
        (by simp)
    have hr : ContDiffAt ℝ k (fun z : P ↦ acousticRamp (low₀ / 2) (3 * low₀ / 4) z.1) q :=
      ContDiffAt.comp (g := acousticRamp (low₀ / 2) (3 * low₀ / 4)) q
        ((contDiff_acousticRamp _ _).of_le (by simp)).contDiffAt contDiffAt_fst
    exact hr.mul (contDiffAt_const.mul (((h.smooth δ hδ).contDiffAt.comp q hΞ).sub
      ((h.smooth 0 h0).contDiffAt.comp q hΞ)))

theorem base_periodic {graph : P → ℝ} (hg : AcousticPhysicalPeriodic graph) {δ : ℝ}
    (hδ : δ ∈ Icc 0 cap) : AcousticPhysicalPeriodic (dampingBase α L ε low₀ graph R δ) := by
  have h0 : (0 : ℝ) ∈ Icc 0 cap := ⟨le_rfl, h.cap_pos.le⟩
  intro i q
  have h₁ : (q + acousticPhysicalAnglePeriod i).1 = q.1 := add_zero _
  have h₂ : dampingBallMap α L (q + acousticPhysicalAnglePeriod i) =
      ((dampingBallMap α L q).1 + Fin.cases (1, 0) (fun _ ↦ (0, 1)) i,
        (dampingBallMap α L q).2) := by
    have h₃ : (q + acousticPhysicalAnglePeriod i).2.2 = q.2.2 := add_zero _
    unfold dampingBallMap
    rw [h₁, h₃]
    rfl
  unfold dampingBase
  rw [hg i, h₁, h₂, h.periodic δ hδ i, h.periodic 0 h0 i]

omit h in
theorem base_zero (graph : P → ℝ) : dampingBase α L ε low₀ graph R 0 = graph := by
  funext q
  simp [dampingBase]

/-- On the unit sphere the interior phase is the seed at the damping `δ`. -/
theorem base_eq_seed {graph : P → ℝ} (hagree : ∀ θ : Angles, ∀ κ ∈ Ioo low₀ (2 * K),
    ∀ y : UnitSphere, graph (κ, θ, (y : Space)) =
      dampingSeed α L K ε Gb Q (R 0) (θ, κ, (y : Space))) (δ : ℝ) {q : P}
    (hq : q.1 ∈ Ioo low₀ (2 * K)) (hn : ‖q.2.2‖ = 1) :
    dampingBase α L ε low₀ graph R δ q = dampingSeed α L K ε Gb Q (R δ) (q.2.1, q.1, q.2.2) := by
  have hl := h.low_pos
  have h₁ := hagree q.2.1 q.1 hq ⟨q.2.2, mem_sphere_zero_iff_norm.mpr hn⟩
  have h₂ : graph q = dampingSeed α L K ε Gb Q (R 0) (q.2.1, q.1, q.2.2) := h₁
  unfold dampingBase
  rw [h₂, acousticRamp_eq_one (by linarith only [hl]) (by linarith only [hq.1, hl]), one_mul]
  simp only [dampingSeed, dampingBallMap]
  ring

/-- Proposition 6.1, the limit `δ → 0`: for `0 ≤ δ ≤ cap` the interior phases differ from the graph
by at most a constant times `δ`, with `k` derivatives, at the points of the unit sphere with `low₀ ≤
κ ≤ 2K`. -/
theorem exists_base_close (graph : P → ℝ) :
    ∃ M ≥ (0 : ℝ), ∀ δ ∈ Icc 0 cap, ∀ θ : Angles, ∀ κ ∈ Icc low₀ (2 * K), ∀ y : UnitSphere,
      ∀ i ≤ k, ‖iteratedFDeriv ℝ i (fun q ↦ dampingBase α L ε low₀ graph R δ q - graph q)
        (κ, θ, (y : Space))‖ ≤ M * δ := by
  have h0 : (0 : ℝ) ∈ Icc 0 cap := ⟨le_rfl, h.cap_pos.le⟩
  have hl := h.low_pos
  let T : Set P := Icc low₀ (2 * K) ×ˢ ({0} ×ˢ Metric.sphere (0 : Space) 1)
  have hT : IsCompact T := isCompact_Icc.prod (isCompact_singleton.prod (isCompact_sphere _ _))
  obtain ⟨M, hM, hb⟩ := exists_iteratedFDeriv_comp_bound (Y := ℝ) (Φ := dampingBallMap α L) hT
    (fun q hq ↦ contDiffAt_dampingBallMap h.alpha_pos h.scale_pos (hl.trans_le hq.1.1)) k
  refine ⟨|ε / 2| * (M * C), mul_nonneg (abs_nonneg _) (mul_nonneg hM h.const_nonneg),
    fun δ hδ θ κ hκ y i hi ↦ ?_⟩
  let F : Slow → ℝ := fun z ↦ R δ z - R 0 z
  have hF : ContDiff ℝ k F := (h.smooth δ hδ).sub (h.smooth 0 h0)
  let F' : Slow → ℝ := fun z ↦ F (z + (θ, 0))
  have hF' : ContDiff ℝ k F' := hF.comp (contDiff_id.add contDiff_const)
  let q₀ : P := (κ, 0, (y : Space))
  let c : P := (0, θ, 0)
  have hq₀ : q₀ + c = (κ, θ, (y : Space)) := by simp [q₀, c]
  have hq₀T : q₀ ∈ T := ⟨hκ, rfl, y.property⟩
  have hev : (fun q ↦ dampingBase α L ε low₀ graph R δ q - graph q) =ᶠ[𝓝 (κ, θ, (y : Space))]
      fun q ↦ (ε / 2) • F (dampingBallMap α L q) := by
    have hc : ∀ᶠ z : P in 𝓝 (κ, θ, (y : Space)), 3 * low₀ / 4 < z.1 :=
      continuousAt_fst.eventually (Ioi_mem_nhds (by
        change 3 * low₀ / 4 < κ
        linarith only [hκ.1, hl]))
    filter_upwards [hc] with z hz
    simp only [dampingBase, F, smul_eq_mul]
    rw [acousticRamp_eq_one (by linarith only [hl]) hz.le, one_mul, add_sub_cancel_left]
  have htrans : iteratedFDeriv ℝ i (fun q ↦ F (dampingBallMap α L q)) (κ, θ, (y : Space)) =
      iteratedFDeriv ℝ i (fun q ↦ F' (dampingBallMap α L q)) q₀ := by
    rw [← hq₀, ← iteratedFDeriv_comp_add_right (𝕜 := ℝ) i c q₀]
    refine congrArg (fun g ↦ iteratedFDeriv ℝ i g q₀) (funext fun q ↦ ?_)
    have h₁ : dampingBallMap α L (q + c) = dampingBallMap α L q + (θ, 0) := by
      have e₁ : (q + c).1 = q.1 := add_zero _
      have e₂ : (q + c).2.2 = q.2.2 := add_zero _
      unfold dampingBallMap
      rw [e₁, e₂]
      exact Prod.ext rfl (add_zero _).symm
    simp only [F', h₁]
  have hbound : ‖iteratedFDeriv ℝ i (fun q ↦ F' (dampingBallMap α L q)) q₀‖ ≤ M * (C * δ) := by
    refine hb q₀ hq₀T F' hF'.contDiffAt (C * δ) (mul_nonneg h.const_nonneg hδ.1)
      (fun j hj ↦ ?_) i hi
    rw [show iteratedFDeriv ℝ j F' (dampingBallMap α L q₀) =
      iteratedFDeriv ℝ j F (dampingBallMap α L q₀ + (θ, 0)) from
        iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := F) j ((θ, 0) : Slow) _]
    exact h.lipschitz δ hδ j hj _
  have hsm : ContDiffAt ℝ i (fun q ↦ F (dampingBallMap α L q)) (κ, θ, (y : Space)) :=
    (hF.of_le (by exact_mod_cast hi)).contDiffAt.comp _
      ((contDiffAt_dampingBallMap h.alpha_pos h.scale_pos (q := (κ, θ, (y : Space)))
        (hl.trans_le hκ.1)).of_le (by simp))
  rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds,
    show iteratedFDeriv ℝ i (fun q ↦ (ε / 2) • F (dampingBallMap α L q)) (κ, θ, (y : Space)) = _
      from iteratedFDeriv_const_smul_apply (a := ε / 2) hsm, norm_smul, htrans, Real.norm_eq_abs]
  calc
    _ ≤ |ε / 2| * (M * (C * δ)) := mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
    _ = _ := by ring

end DampingSeedFamily

/-- Section 6.1: the seed of a regular and periodic correction which solves the undamped equation on
the shell is an exact seed. -/
theorem dampingSeedExact_of_data {α L K ε low : ℝ} {k : ℕ} {Ω : Angles} {Gb : ℝ → ℝ}
    {Q : Cover → ℝ} {R : Slow → ℝ} (hα : 0 < α) (hL : 0 < L) (hK : 0 < K)
    (hGb : ∀ κ > 0, ContDiffAt ℝ ∞ Gb κ)
    (hQ : ∀ q : Cover, q.2.1 ∈ Ioo low K → q.2.2 ≠ 0 → ContDiffAt ℝ k Q q)
    (hQp : ∀ i : Fin 2, ∀ q : Cover, Q (q.1 + Fin.cases (1, 0) (fun _ ↦ (0, 1)) i, q.2) = Q q)
    (hR : ContDiff ℝ k R)
    (hRp : ∀ i : Fin 2, ∀ z : Slow, R (z.1 + Fin.cases (1, 0) (fun _ ↦ (0, 1)) i, z.2) = R z)
    (hlow : 0 < low)
    (heq : ∀ θ : Angles, ∀ κ ∈ Ioo low K, ∀ y : UnitSphere,
      scaledAcousticGraphRhs α L 0 (fun s : Chart ↦ dampingSeed α L K ε Gb Q R
        (s.1 • (ε⁻¹ • Ω) + θ, s.2)) 0 κ y = 0) :
    DampingSeedExact ε α L K low Ω k (dampingSeed α L K ε Gb Q R) := by
  refine ⟨fun q hq hq0 ↦ ?_, fun i q ↦ ?_, heq⟩
  · have hκ : 0 < q.2.1 := hlow.trans hq
    have h₁ : ContDiffAt ℝ k (fun z : Cover ↦ Gb z.2.1) q :=
      ContDiffAt.comp (g := Gb) q ((hGb _ hκ).of_le (by simp)) contDiffAt_snd.fst
    have hξ : ContDiffAt ℝ k (fun z : Cover ↦ radialXi α L z.2.1) q :=
      ContDiffAt.comp (g := radialXi α L) q
        ((contDiffAt_radial_xi hα hL hκ).of_le (by simp)) contDiffAt_snd.fst
    have h₃ : ContDiffAt ℝ k (fun z : Cover ↦
        R (z.1, Real.sinh (radialXi α L z.2.1) • z.2.2)) q :=
      ContDiffAt.comp (g := R) q hR.contDiffAt
        (contDiffAt_fst.prodMk (hξ.sinh.smul contDiffAt_snd.snd))
    have h₂ : ContDiffAt ℝ k (fun z : Cover ↦ (1 - acousticRamp (K / 4) (K / 2) z.2.1) * Q z) q := by
      rcases lt_or_ge q.2.1 K with hlt | hge
      · have hr : ContDiffAt ℝ k (fun z : Cover ↦ acousticRamp (K / 4) (K / 2) z.2.1) q :=
          ContDiffAt.comp (g := acousticRamp (K / 4) (K / 2)) q
            ((contDiff_acousticRamp _ _).of_le (by simp)).contDiffAt contDiffAt_snd.fst
        exact (contDiffAt_const.sub hr).mul (hQ q ⟨hq, hlt⟩ hq0)
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        have hc : ∀ᶠ z : Cover in 𝓝 q, K / 2 < z.2.1 :=
          continuousAt_snd.fst.eventually (Ioi_mem_nhds (by linarith only [hge, hK]))
        filter_upwards [hc] with z hz
        rw [acousticRamp_eq_one (by linarith only [hK]) hz.le, sub_self, zero_mul]
    exact (h₁.add h₂).add (contDiffAt_const.mul h₃)
  · have e₁ : (q + acousticPhysicalAnglePeriod i).1 = q.1 := add_zero _
    have e₂ : (q + acousticPhysicalAnglePeriod i).2.2 = q.2.2 := add_zero _
    have e₃ : (q + acousticPhysicalAnglePeriod i).2.1 =
        q.2.1 + Fin.cases (1, 0) (fun _ ↦ (0, 1)) i := rfl
    simp only [dampingSeedPhase, dampingSeed]
    rw [e₁, e₂, e₃, hQp i (q.2.1, q.1, q.2.2),
      hRp i (q.2.1, Real.sinh (radialXi α L q.1) • q.2.2)]

/-- An exact seed is exact with fewer derivatives. -/
theorem DampingSeedExact.mono {ε α L K low : ℝ} {Ω : Angles} {k k' : ℕ} {S : Cover → ℝ}
    (h : DampingSeedExact ε α L K low Ω k' S) (hk : k ≤ k') :
    DampingSeedExact ε α L K low Ω k S :=
  ⟨fun q hq hq0 ↦ (h.smooth q hq hq0).of_le (by exact_mod_cast hk), h.periodic, h.equation⟩

end NLW
