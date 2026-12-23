module

public import NLW.Acoustic.GraphTrialOuterSeed
public import NLW.Acoustic.GraphFullConeMargin
public import NLW.Acoustic.GraphOuterConeMargin
import all NLW.Acoustic.FiniteNonlinearGalerkin
import NLW.Acoustic.BaseFamilyInteriorInterpolation
import NLW.Acoustic.GraphTrialSeedGluing
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From words to the outer graph in the damping limit

Section 6.3 and the limit `δ → 0` in Corollary 6.4. The first jet of the finite system is the first
jet of the outer graph, and its radial entry is `R = 2 G_κ`. So convergence of the words gives
uniform convergence of `G_κ` on `-1/4 < κ < top` (`exists_radial_limit_of_words`). Integration in
`κ` from a height supplied by the interior construction gives uniform convergence of the graphs
(`exists_outer_limit_of_radial`). Interpolation against uniform bounds through order 49 gives
convergence in `C⁴⁸` on the exterior cylinder (`exists_outer_c48_limit`).
-/

public section

open Filter Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Slow" => Angles × Space
local notation "Chart" => ℝ × ℝ × Space
local notation "Cover" => Angles × ℝ × Space

/-- The derivative in the null height is half the radial coefficient. -/
theorem hasDerivAt_height_of_phaseGraphRadial {G : Chart → ℝ} {a κ : ℝ} {y : Space}
    (h : DifferentiableAt ℝ G (a, κ, y)) :
    HasDerivAt (fun s : ℝ ↦ G (a, s, y)) (phaseGraphRadial G (a, κ, y) / 2) κ := by
  have hl : HasDerivAt (fun s : ℝ ↦ ((a, s, y) : Chart)) ((0, 1, 0) : Chart) κ :=
    (hasDerivAt_const κ a).prodMk ((hasDerivAt_id κ).prodMk (hasDerivAt_const κ y))
  refine (h.hasFDerivAt.comp_hasDerivAt κ hl).congr_deriv ?_
  simp only [phaseGraphRadial]
  ring

/-- The limit `δ → 0` in Corollary 6.4: convergence of the zeroth word on the patches gives
convergence of the radial coefficient of the outer graphs, uniformly for `-1/4 < κ < top`. The
section height and the backgrounds do not depend on the damping. -/
theorem exists_radial_limit_of_words {ι : Type*} [Finite ι]
    {mode : FiniteGraphNormalization} {ε α ℓ a b top cap : ℝ} (hε : ε ≠ 0) (hab : a < b)
    (hcap : 0 < cap) {r : Angles} {U : ℝ → Cover → ℝ}
    (height : AcousticPhysicalSectionPoint → ℝ) (hheight : Continuous height)
    (hstart : ∀ (θ : Angles) (y : UnitSphere), top ≤ height (a, θ, y))
    (hstop : ∀ (θ : Angles) (y : UnitSphere), height (b, θ, y) ≤ -(1 / 4 : ℝ))
    {B : ι → ℝ → C(X, FiniteAcousticBackground)} {W : ι → ℝ → ℝ → C(X, Vec)}
    {Q : ι → Set FiniteAcousticPoint} (hQ : ∀ i, IsCompact (Q i))
    (hQd : ∀ i, Q i ⊆ finiteAcousticPointDomain mode ε α ℓ 0)
    (hmem : ∀ i, ∀ δ ∈ Icc 0 cap, ∀ t ∈ Icc a b, ∀ x, (B i t x, W i δ t x) ∈ Q i)
    (D : ι → Set UnitSphere) (hcover : ∀ y, ∃ i, y ∈ D i)
    (hjet : ∀ i, ∀ δ ∈ Icc 0 cap, ∀ t ∈ Ioo a b, ∀ (θ : Angles), ∀ y ∈ D i,
      height (t, θ, y) ∈ Ioo (-(1 / 4 : ℝ)) top →
      (finiteAcousticPointJet mode ε 0
        (B i t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y),
          W i δ t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y))).1 =
        phaseGraphRadial (fun q : Chart ↦ U δ (q.1 • r + θ, q.2)) (0, height (t, θ, y), (y : Space)))
    (hword : ∀ τ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, ∀ i, ∀ t ∈ Icc a b,
      ‖W i δ t - W i 0 t‖ ≤ τ) :
    ∀ τ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, ∀ (θ : Angles),
      ∀ κ ∈ Ioo (-(1 / 4 : ℝ)) top, ∀ y : UnitSphere,
        |phaseGraphRadial (fun q : Chart ↦ U δ (q.1 • r + θ, q.2)) (0, κ, (y : Space)) -
          phaseGraphRadial (fun q : Chart ↦ U 0 (q.1 • r + θ, q.2)) (0, κ, (y : Space))| ≤ τ := by
  intro τ hτ
  have hunif (i : ι) : ∃ η > (0 : ℝ), ∀ p ∈ Q i, ∀ q ∈ Q i, dist p q < η →
      dist (finiteAcousticPointJet mode ε 0 p) (finiteAcousticPointJet mode ε 0 q) < τ := by
    have hc : ContinuousOn (finiteAcousticPointJet mode ε 0) (Q i) := fun p hp ↦
      (contDiffAt_finiteAcousticPointJet mode hε 0 (hQd i hp).1).continuousAt.continuousWithinAt
    exact Metric.uniformContinuousOn_iff.mp ((hQ i).uniformContinuousOn_of_continuous hc) τ hτ
  choose η hη hclose using hunif
  obtain ⟨η₀, hη₀, hle⟩ : ∃ η₀ > (0 : ℝ), ∀ i, η₀ ≤ η i := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨1, one_pos, fun i ↦ (hι.false i).elim⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min η
      exact ⟨η i₀, hη i₀, hi₀⟩
  obtain ⟨δ₀, hδ₀, hlim⟩ := hword (η₀ / 2) (half_pos hη₀)
  refine ⟨min δ₀ cap, lt_min hδ₀ hcap, fun δ hδ θ κ hκ y ↦ ?_⟩
  have hδ' : δ ∈ Icc 0 cap := ⟨hδ.1.le, hδ.2.trans (min_le_right _ _)⟩
  have h0 : (0 : ℝ) ∈ Icc 0 cap := ⟨le_rfl, hcap.le⟩
  obtain ⟨t, ht, htκ⟩ := exists_mem_Ioo_acoustic_height_eq hab height hheight θ y
    (hstart θ y) (hstop θ y) hκ
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨i, hi⟩ := hcover y
  let x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
  have hw : dist (W i δ t x) (W i 0 t x) < η i := by
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ?_ ((half_lt_self hη₀).trans_le (hle i))
    exact ((W i δ t - W i 0 t).norm_coe_le_norm x).trans
      (hlim δ ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩ i t ht')
  have hd := hclose i (B i t x, W i δ t x) (hmem i δ hδ' t ht' x) (B i t x, W i 0 t x)
    (hmem i 0 h0 t ht' x) (by rw [Prod.dist_eq, dist_self]; exact max_lt (hη i) hw)
  have hfst := (le_max_left _ _).trans hd.le
  have hκt : height (t, θ, y) ∈ Ioo (-(1 / 4 : ℝ)) top := htκ.symm ▸ hκ
  rw [hjet i δ hδ' t ht θ y hi hκt, hjet i 0 h0 t ht θ y hi hκt, htκ, Real.dist_eq] at hfst
  exact hfst

/-- Section 6.3: the graphs converge uniformly on `-1/4 < κ < high` once the radial coefficients
converge for `-1/4 < κ < top` and the graphs converge for `low < κ < high` with `low < top`. The
upper range comes from the interior construction. -/
theorem exists_outer_limit_of_radial {cap low top high : ℝ} (hcap : 0 < cap)
    (hlow : low < top) (hhigh : low < high) {r : Angles} {U : ℝ → Cover → ℝ}
    (hreg : ∀ δ ∈ Icc 0 cap, ∀ (θ : Angles), ∀ κ ∈ Ioo (-(1 / 4 : ℝ)) top, ∀ y : UnitSphere,
      DifferentiableAt ℝ (fun q : Chart ↦ U δ (q.1 • r + θ, q.2)) (0, κ, (y : Space)))
    (hrad : ∀ τ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, ∀ (θ : Angles),
      ∀ κ ∈ Ioo (-(1 / 4 : ℝ)) top, ∀ y : UnitSphere,
        |phaseGraphRadial (fun q : Chart ↦ U δ (q.1 • r + θ, q.2)) (0, κ, (y : Space)) -
          phaseGraphRadial (fun q : Chart ↦ U 0 (q.1 • r + θ, q.2)) (0, κ, (y : Space))| ≤ τ)
    (hup : ∀ τ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, ∀ (θ : Angles),
      ∀ κ ∈ Ioo low high, ∀ y : UnitSphere,
        |U δ (θ, κ, (y : Space)) - U 0 (θ, κ, (y : Space))| ≤ τ) :
    ∀ τ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, ∀ (θ : Angles),
      ∀ κ ∈ Ioo (-(1 / 4 : ℝ)) high, ∀ y : UnitSphere,
        |U δ (θ, κ, (y : Space)) - U 0 (θ, κ, (y : Space))| ≤ τ := by
  intro τ hτ
  have hT : 0 < |top| + 1 := by positivity
  obtain ⟨δ₁, hδ₁, h₁⟩ := hrad (τ / (|top| + 1)) (div_pos hτ hT)
  obtain ⟨δ₂, hδ₂, h₂⟩ := hup (τ / 2) (half_pos hτ)
  refine ⟨min cap (min δ₁ δ₂), lt_min hcap (lt_min hδ₁ hδ₂), fun δ hδ θ κ hκ y ↦ ?_⟩
  have hδ' : δ ∈ Icc 0 cap := ⟨hδ.1.le, hδ.2.trans (min_le_left _ _)⟩
  have h0 : (0 : ℝ) ∈ Icc 0 cap := ⟨le_rfl, hcap.le⟩
  have hδa : δ ∈ Ioc 0 δ₁ :=
    ⟨hδ.1, hδ.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hδb : δ ∈ Ioc 0 δ₂ :=
    ⟨hδ.1, hδ.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  by_cases hκl : low < κ
  · exact (h₂ δ hδb θ κ ⟨hκl, hκ.2⟩ y).trans (half_le_self hτ.le)
  have hκl' : κ ≤ low := not_lt.mp hκl
  let κ₁ := (low + min top high) / 2
  have hm : low < min top high := lt_min hlow hhigh
  have hκ₁ : low < κ₁ ∧ κ₁ < min top high := by
    constructor <;> dsimp only [κ₁] <;> linarith only [hm]
  let f (s : ℝ) : ℝ := U δ (θ, s, (y : Space)) - U 0 (θ, s, (y : Space))
  let f' (s : ℝ) : ℝ :=
    phaseGraphRadial (fun q : Chart ↦ U δ (q.1 • r + θ, q.2)) (0, s, (y : Space)) / 2 -
      phaseGraphRadial (fun q : Chart ↦ U 0 (q.1 • r + θ, q.2)) (0, s, (y : Space)) / 2
  have hsub : Icc κ κ₁ ⊆ Ioo (-(1 / 4 : ℝ)) top := fun s hs ↦
    ⟨hκ.1.trans_le hs.1, hs.2.trans_lt (hκ₁.2.trans_le (min_le_left _ _))⟩
  have hf : ∀ s ∈ Icc κ κ₁, HasDerivWithinAt f (f' s) (Icc κ κ₁) s := by
    intro s hs
    have h (δ' : ℝ) (hδ'' : δ' ∈ Icc 0 cap) :=
      hasDerivAt_height_of_phaseGraphRadial (hreg δ' hδ'' θ s (hsub hs) y)
    simp only [zero_smul, zero_add] at h
    exact ((h δ hδ').sub (h 0 h0)).hasDerivWithinAt
  have hb : ∀ s ∈ Icc κ κ₁, ‖f' s‖ ≤ τ / (|top| + 1) / 2 := by
    intro s hs
    have h := h₁ δ hδa θ s (hsub hs) y
    dsimp only [f']
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_two]
    exact div_le_div_of_nonneg_right h two_pos.le
  have hle : κ ≤ κ₁ := hκl'.trans hκ₁.1.le
  have hmv := (convex_Icc κ κ₁).norm_image_sub_le_of_norm_hasDerivWithin_le hf hb
    (right_mem_Icc.mpr hle) (left_mem_Icc.mpr hle)
  have hlen : ‖κ - κ₁‖ ≤ |top| + 1 := by
    rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    have h₃ := hκ₁.2.trans_le (min_le_left top high)
    linarith only [h₃, hκ.1, le_abs_self top]
  have hmv' : |f κ - f κ₁| ≤ τ / 2 := by
    refine hmv.trans ((mul_le_mul_of_nonneg_left hlen (by positivity)).trans_eq ?_)
    field_simp
  have hend : |f κ₁| ≤ τ / 2 := h₂ δ hδb θ κ₁ ⟨hκ₁.1, hκ₁.2.trans_le (min_le_right _ _)⟩ y
  have htri := abs_add_le (f κ - f κ₁) (f κ₁)
  rw [sub_add_cancel] at htri
  change |f κ| ≤ τ
  linarith only [htri, hmv', hend]

/-- The null height of a point of the exterior cylinder: between the radii of
the heights `K'` and `-1/4`. -/
theorem nullPlaneCoords_mem_of_radius {l K' n : ℝ} (hl : 0 < l) (hl4 : l < 4) (hK' : 0 ≤ K')
    (hn : 0 ≤ n) (h₁ : (1 - l * K') / (1 + l * K') < n) (h₂ : n < (1 + l / 4) / (1 - l / 4)) :
    (nullPlaneCoords l 1 n).2 ∈ Ioo (-(1 / 4 : ℝ)) K' := by
  have hd : 0 < l * (1 + n) := by positivity
  have h₁' := (div_lt_iff₀ (by positivity : 0 < 1 + l * K')).mp h₁
  have h₂' := (lt_div_iff₀ (by linarith only [hl4] : 0 < 1 - l / 4)).mp h₂
  change -(1 / 4 : ℝ) < (1 - n) / (l * (1 + n)) ∧ (1 - n) / (l * (1 + n)) < K'
  constructor
  · rw [lt_div_iff₀ hd]
    nlinarith only [h₂']
  · rw [div_lt_iff₀ hd]
    nlinarith only [h₁']

/-- The outer similarity graph of a continued profile, read on the clock orbit
through the origin. -/
@[expose] noncomputable def baseFamilyOuterTrace (α L ε : ℝ) (Ω : Angles) (U : Cover → ℝ)
    (w : ST) : ℝ :=
  outerSimilarityGraph α L (fun q : Chart ↦ U (w.1 • (ε⁻¹ • Ω), q.2)) (0, w.2)

/-- A profile regular off the polar axis has a regular outer trace beyond the
radius of the height `K'`. -/
theorem contDiffAt_baseFamilyOuterTrace {n : ℕ} {α L K' ε : ℝ} (hαL : 0 < α * L) (hK' : 0 < K')
    (hscale : α * L * K' < 1) (Ω : Angles) {U : Cover → ℝ}
    (hU : ∀ q : Cover, q.2.2 ≠ 0 → ContDiffAt ℝ (n : ℕ∞ω) U q) {w : ST}
    (hw : interiorSimilarityRadius α L K' < ‖w.2‖) :
    ContDiffAt ℝ (n : ℕ∞ω) (baseFamilyOuterTrace α L ε Ω U) w := by
  have hr : 0 < interiorSimilarityRadius α L K' :=
    div_pos (by linarith only [hscale]) (by positivity)
  have hy : w.2 ≠ 0 := norm_pos_iff.mp (hr.trans hw)
  have hnorm : ContDiffAt ℝ (n : ℕ∞ω) (fun p : ST ↦ ‖p.2‖) w :=
    (contDiffAt_norm ℝ hy).fun_comp w contDiffAt_snd
  have hk : ContDiffAt ℝ (n : ℕ∞ω) (fun p : ST ↦ (nullPlaneCoords (α * L) 1 ‖p.2‖).2) w := by
    change ContDiffAt ℝ (n : ℕ∞ω) (fun p : ST ↦ (1 - ‖p.2‖) / (α * L * (1 + ‖p.2‖))) w
    exact (contDiffAt_const.sub hnorm).div
      (contDiffAt_const.mul (contDiffAt_const.add hnorm)) (by positivity)
  have ha : ContDiffAt ℝ (n : ℕ∞ω) (fun p : ST ↦ (sphereNormalize p.2 : Space)) w :=
    ((contDiffAt_sphereNormalize hy).of_le (by exact_mod_cast le_top)).fun_comp w contDiffAt_snd
  let φ (p : ST) : Cover := (p.1 • (ε⁻¹ • Ω), (nullPlaneCoords (α * L) 1 ‖p.2‖).2,
    (sphereNormalize p.2 : Space))
  have hφ : ContDiffAt ℝ (n : ℕ∞ω) φ w :=
    (contDiffAt_fst.smul contDiffAt_const).prodMk (hk.prodMk ha)
  have hne : (φ w).2.2 ≠ 0 := norm_ne_zero_iff.mp
    ((mem_sphere_zero_iff_norm.mp (sphereNormalize w.2).property).trans_ne one_ne_zero)
  exact (contDiffAt_const.mul ((hU _ hne).fun_comp w hφ)).add
    ((contDiffAt_const.add hnorm).log (by positivity))

/-- The limit `δ → 0` in Corollary 6.4, for the outer part of the base family: uniform convergence
of the profiles on `-1/4 < κ < 3K/2` and bounds of the outer traces through order 49, uniform in the
damping, give convergence of the traces in `C⁴⁸` on every cylinder of radius below the full cone
radius. -/
theorem exists_outer_c48_limit {α L K ε cap r M : ℝ} {Ω : Angles} (hα : 0 < α) (hL : 0 < L)
    (hαL : α * L < 1) (hK : 0 < K) (hscale : α * L * K ≤ 1 / 2) (hcap : 0 < cap)
    (hr : r < fullConeSimilarityRadius α L) {U : ℝ → Cover → ℝ}
    (hreg : ∀ δ ∈ Icc 0 cap, ∀ q : Cover, q.2.2 ≠ 0 → ContDiffAt ℝ ((49 : ℕ) : ℕ∞ω) (U δ) q)
    (hbound : ∀ δ ∈ Icc 0 cap, ∀ j ≤ (49 : ℕ), ∀ w : ST,
      interiorSimilarityRadius α L (3 / 2 * K) < ‖w.2‖ → ‖w.2‖ < fullConeSimilarityRadius α L →
      ‖iteratedFDeriv ℝ j (baseFamilyOuterTrace α L ε Ω (U δ)) w‖ ≤ M)
    (hlim : ∀ τ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, ∀ (θ : Angles),
      ∀ κ ∈ Ioo (-(1 / 4 : ℝ)) (3 / 2 * K), ∀ y : UnitSphere,
        |U δ (θ, κ, (y : Space)) - U 0 (θ, κ, (y : Space))| ≤ τ) :
    ∀ τ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, ∀ j ≤ (48 : ℕ),
      ∀ z : ST, interiorSimilarityRadius α L K < ‖z.2‖ → ‖z.2‖ < r →
      ‖iteratedFDeriv ℝ j (fun w : ST ↦ baseFamilyOuterTrace α L ε Ω (U δ) w -
        baseFamilyOuterTrace α L ε Ω (U 0) w) z‖ ≤ τ := by
  have hl : 0 < α * L := mul_pos hα hL
  have hK' : 0 < 3 / 2 * K := by positivity
  have hscale' : α * L * (3 / 2 * K) < 1 := by linarith only [hscale]
  have hrad : interiorSimilarityRadius α L (3 / 2 * K) < interiorSimilarityRadius α L K := by
    unfold interiorSimilarityRadius
    have h : 0 < α * L * K := mul_pos hl hK
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [h]
  let S : Set ST := {z | interiorSimilarityRadius α L K < ‖z.2‖ ∧ ‖z.2‖ < r}
  let ρ := min (interiorSimilarityRadius α L K - interiorSimilarityRadius α L (3 / 2 * K))
    (fullConeSimilarityRadius α L - r)
  have hρ : 0 < ρ := lt_min (sub_pos.mpr hrad) (sub_pos.mpr hr)
  have h0 : (0 : ℝ) ∈ Icc 0 cap := ⟨le_rfl, hcap.le⟩
  have hthick : ∀ z ∈ thickening ρ S, interiorSimilarityRadius α L (3 / 2 * K) < ‖z.2‖ ∧
      ‖z.2‖ < fullConeSimilarityRadius α L := by
    intro z hz
    obtain ⟨s, hs, hzs⟩ := mem_thickening_iff.mp hz
    have hd : |‖z.2‖ - ‖s.2‖| < ρ := (abs_norm_sub_norm_le _ _).trans_lt
      (((dist_eq_norm z.2 s.2).symm.le.trans (le_max_right _ _)).trans_lt hzs)
    obtain ⟨ha, hb⟩ := abs_lt.mp hd
    have h₁ : ρ ≤ _ := min_le_left _ _
    have h₂ : ρ ≤ _ := min_le_right _ _
    constructor
    · linarith only [ha, h₁, hs.1]
    · linarith only [hb, h₂, hs.2]
  have hsmooth (δ : ℝ) (hδ : δ ∈ Icc 0 cap) (z : ST) (hz : z ∈ thickening ρ S) :
      ContDiffAt ℝ ((49 : ℕ) : ℕ∞ω) (baseFamilyOuterTrace α L ε Ω (U δ)) z :=
    contDiffAt_baseFamilyOuterTrace hl hK' hscale' Ω (hreg δ hδ) (hthick z hz).1
  intro τ hτ
  obtain ⟨δ₀, hδ₀, h⟩ := exists_iteratedFDeriv_le_of_bounded_of_small
    (g := fun δ w ↦ baseFamilyOuterTrace α L ε Ω (U δ) w - baseFamilyOuterTrace α L ε Ω (U 0) w)
    (S := S) (n := 48) (ρ := ρ) (cap := cap) (M := M + M) hρ hcap
    (fun δ hδ z hz ↦ (hsmooth δ ⟨hδ.1.le, hδ.2⟩ z hz).sub (hsmooth 0 h0 z hz))
    (fun δ hδ j hj z hz ↦ by
      have hδ' : δ ∈ Icc 0 cap := ⟨hδ.1.le, hδ.2⟩
      have hj' : (j : ℕ∞ω) ≤ ((49 : ℕ) : ℕ∞ω) := by exact_mod_cast hj
      rw [show (fun w ↦ baseFamilyOuterTrace α L ε Ω (U δ) w -
        baseFamilyOuterTrace α L ε Ω (U 0) w) = baseFamilyOuterTrace α L ε Ω (U δ) -
          baseFamilyOuterTrace α L ε Ω (U 0) from rfl,
        iteratedFDeriv_sub_apply ((hsmooth δ hδ' z hz).of_le hj') ((hsmooth 0 h0 z hz).of_le hj')]
      exact (norm_sub_le _ _).trans (add_le_add
        (hbound δ hδ' j hj z (hthick z hz).1 (hthick z hz).2)
        (hbound 0 h0 j hj z (hthick z hz).1 (hthick z hz).2)))
    (fun τ' hτ' ↦ by
      obtain ⟨δ₁, hδ₁, h₁⟩ := hlim (τ' / α) (div_pos hτ' hα)
      refine ⟨δ₁, hδ₁, fun δ hδ z hz ↦ ?_⟩
      obtain ⟨ha, hb⟩ := hthick z hz
      have hκ := nullPlaneCoords_mem_of_radius hl (by linarith only [hαL]) hK'.le
        (norm_nonneg z.2) ha hb
      have h₂ := h₁ δ hδ (z.1 • (ε⁻¹ • Ω)) _ hκ (sphereNormalize z.2)
      have he : baseFamilyOuterTrace α L ε Ω (U δ) z - baseFamilyOuterTrace α L ε Ω (U 0) z =
          α * (U δ (z.1 • (ε⁻¹ • Ω), (nullPlaneCoords (α * L) 1 ‖z.2‖).2,
              (sphereNormalize z.2 : Space)) -
            U 0 (z.1 • (ε⁻¹ • Ω), (nullPlaneCoords (α * L) 1 ‖z.2‖).2,
              (sphereNormalize z.2 : Space))) := by
        simp only [baseFamilyOuterTrace, outerSimilarityGraph]
        ring
      rw [he, Real.norm_eq_abs, abs_mul, abs_of_pos hα]
      exact (mul_le_mul_of_nonneg_left h₂ hα.le).trans_eq (mul_div_cancel₀ _ hα.ne')) τ hτ
  exact ⟨δ₀, hδ₀, fun δ hδ j hj z hz₁ hz₂ ↦ h δ hδ j hj z ⟨hz₁, hz₂⟩⟩

end NLW
