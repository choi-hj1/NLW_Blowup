module

public import NLW.Acoustic.SeedSourceActualError
public import NLW.Acoustic.SeedTaperMoveGraph
public import NLW.Radial.WaveActualCoefficientLayer
import NLW.Acoustic.SeedTaperPhysical
import NLW.Radial.WaveActualCoefficientHistory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The layer potential of a given expansion on the sphere

Corollary 4.4. Let the traces `T` at `κ = 1`, a logarithmic interval on which the moving graphs
satisfy the smallness conditions, and a relative velocity `w` in the class be given. The potential
`ε⁴ R̂₀ H` of `w`, with `R̂₀` of (4.11), with the left taper, and with the interior taper between
`r₁ + 1` and `r₁ + 3`, `r₁ = -M₁ log (1/ε)`, is a function `seedSourceLayer` of the angles, the null
height and the direction. All pieces of the approximation which use the layer refer to this
function.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Cover" => Angles × ℝ × Space

namespace SeedTaperTraces

variable {ι K : Type*} {S : SeedTaperAtlas ι K} {T : SeedTaperTraces S} {M hi ε₀ : ℝ} {hM : 0 < M}
  {hhi : 0 < hi} {hε₀ : ε₀ < 1}

/-- The atlas of the logarithmic interval. -/
local notation "𝔸" => S.layer M hi ε₀ hM hhi hε₀
local notation "𝕂" => {k // S.eps (S.base k) ≤ ε₀}

/-- A relative velocity `w` of the layer on an interval with `ε₀ > 0` and right end `hi > 3`: it is in the class, and its
residual in the layer equation is `ε^J` times a function of the class. For every `J` there is such a function
(`SeedTaperCoeff.exists_res_eq`). -/
structure Small.SeedSourceExpansion (hs : T.Small M hi ε₀ hM hhi hε₀) (J : ℕ) (w : 𝕂 → Lift → ℝ) : Prop where
  pos : 0 < ε₀
  three_lt : 3 < hi
  good : (𝔸).Good w
  residual : ∃ G, (𝔸).Good G ∧ ∀ k, ∀ q ∈ (𝔸).dom k,
    hs.coeff.res w k q = S.eps (S.base k.1) ^ J * G k q

/-- For every `M > 0`, every right end `hi > 3` and every order `J` there are `ε₀` and an expansion
with a residual of order `J`. -/
theorem exists_seedSourceExpansion (T : SeedTaperTraces S) (M hi : ℝ) (hM : 0 < M) (hhi : 3 < hi) (J : ℕ) :
    ∃ (ε₀ : ℝ) (hε₀ : ε₀ < 1) (hs : T.Small M hi ε₀ hM (three_pos.trans hhi) hε₀)
      (w : {k // S.eps (S.base k) ≤ ε₀} → Lift → ℝ), hs.SeedSourceExpansion J w := by
  obtain ⟨ε₀, hε₀, hpos, hs⟩ := T.exists_small M hi hM (three_pos.trans hhi)
  obtain ⟨w, G₁, G₂, hw, h₁, h₂, -, hres⟩ := SeedTaperCoeff.exists_res_eq hs.coeff J
  exact ⟨ε₀, hε₀, hs, w, hpos, hhi, hw, _, h₁.add ((SeedTaperAtlas.Good.eps _).mul h₂), hres⟩

/-- The potential `ε⁴ R̂₀ H` of the expansion `w` with both tapers, on the graphs. -/
@[expose] def Small.seedSourceTrace (hs : T.Small M hi ε₀ hM hhi hε₀) (w : 𝕂 → Lift → ℝ) (M₁ : ℝ) :
    𝕂 → Lift → ℝ :=
  SeedTaperGraph.trace (C := hs.coeff) 4
    (hs.coeff.seedPot w fun i ↦ -M₁ * Real.log ((𝔸).eps i)⁻¹)

theorem Small.seedSourceTrace_good (hs : T.Small M hi ε₀ hM hhi hε₀) {w : 𝕂 → Lift → ℝ}
    (hw : (𝔸).Good w) (M₁ : ℝ) : (𝔸).Good (hs.seedSourceTrace w M₁) :=
  SeedTaperGraph.trace_good (C := hs.coeff) 4 (SeedTaperCoeff.seedPot_good (C := hs.coeff) hw _)

open Classical in
/-- The layer potential of a given expansion `w` with both tapers, as a function of the angles of period `2 π`,
the null height and the direction. The interior taper is at `r₁ = -M₁ log (1/ε)`. For `ε > ε₀` it is zero. -/
def Small.seedSourceLayer (hs : T.Small M hi ε₀ hM hhi hε₀) {w : 𝕂 → Lift → ℝ} (hw : (𝔸).Good w)
    (M₁ : ℝ) (i : ι) : Cover → ℝ :=
  if h : S.eps i ≤ ε₀ then (𝔸).coverLift hs.graph.height_good.2.choose
    (hs.seedSourceTrace_good hw M₁).2.choose ⟨i, h⟩ else 0

/-- The description of the layer potential: near every point of the unit sphere in a chart it is the lift of
the tapered potential of `w` from the moving graphs, in the scaled null height `(κ - 1) / ε`, the chart position
and the angles. -/
theorem Small.seedSourceLayer_eventuallyEq (hs : T.Small M hi ε₀ hM hhi hε₀) {w : 𝕂 → Lift → ℝ}
    (hw : (𝔸).Good w) (M₁ : ℝ) (k : 𝕂) (θ : Angles) (κ : ℝ) (v : UnitSphere)
    (hv : S.radius (S.base k.1) • (v : Space) ∈
      frameChartHemisphere (S.center k.1) (S.radius (S.base k.1)))
    (hvd : frameProjection (S.center k.1) (S.radius (S.base k.1) • (v : Space)) ∈ S.disk k.1) :
    hs.seedSourceLayer hw M₁ (S.base k.1) =ᶠ[𝓝 (θ, κ, (v : Space))]
      (𝔸).scaledLift hs.graph.height (hs.seedSourceTrace w M₁) k ∘ (𝔸).coverChart k := by
  unfold Small.seedSourceLayer
  rw [dite_eq_left k.2]
  exact SeedTaperAtlas.coverLift_eventuallyEq (A := 𝔸) (k := k) hs.graph.height_good.2.choose_spec
    (hs.seedSourceTrace_good hw M₁).2.choose_spec hs.graph.height_good.reg
      (SeedTaperGraph.height_neg (g := hs.graph) hs.speed_le) θ κ hv hvd

/-- Near the graphs with radii between the two tapers, `left + 2 < r < r₁ + 1`, the potential on the
graphs is lifted to the same function of the null height as the potential `ε⁴ R̂₀ H` of `w` without
tapers. So the layer potential agrees there with every potential of the same expansion whose cutoffs
are one near these radii. -/
theorem Small.seedSourceTrace_lift_eventuallyEq (hs : T.Small M hi ε₀ hM hhi hε₀) (w : 𝕂 → Lift → ℝ)
    (M₁ : ℝ) {k : 𝕂} {q : Lift} (hq : q ∈ (𝔸).dom k) (h₁ : (𝔸).start k + 1 < q.1.1)
    (h₂ : q.1.1 < -M₁ * Real.log (S.eps (S.base k.1))⁻¹ + 1) :
    (𝔸).chartLift hs.graph.height (hs.seedSourceTrace w M₁) k =ᶠ[𝓝 (hs.graph.map k q)]
      (𝔸).chartLift hs.graph.height (SeedTaperGraph.trace (C := hs.coeff) 4 (hs.coeff.pot w)) k :=
  SeedTaperGraph.seedSource_lift_eventuallyEq (g := hs.graph)
    (r₁ := fun i ↦ -M₁ * Real.log ((𝔸).eps i)⁻¹) hs.speed_le hq h₁ h₂

/-- The height of the moving graphs is at most: `(B - 1) / ε² ≤ -r + C₀` (upper bound of (4.8)),
with a constant which depends on the traces only. -/
theorem exists_seedSource_rise_le (T : SeedTaperTraces S) : ∃ C₀ ≥ (0 : ℝ), ∀ {M hi ε₀ : ℝ} {hM : 0 < M}
    {hhi : 0 < hi} {hε₀ : ε₀ < 1}, T.Small M hi ε₀ hM hhi hε₀ → ∀ k,
      ∀ q ∈ (S.layer M hi ε₀ hM hhi hε₀).dom k, T.rise ε₀ k q ≤ -q.1.1 + C₀ := by
  obtain ⟨X, hX, hb⟩ := T.exists_profile_bound
  refine ⟨2 * X + |T.shift|, by positivity, fun {M hi ε₀ hM hhi hε₀} h k q hq ↦ ?_⟩
  have hmem {x : ℝ} (hx : |x| ≤ 1) : (((x, q.1.2), q.2) : Lift) ∈ S.dom k.1 := by
    refine ⟨⟨?_, hq.1.2⟩, mem_univ _⟩
    obtain ⟨h1, h2⟩ := abs_le.mp hx
    change x ∈ Ioo (S.lo k.1) S.hi
    rw [T.lo_eq, T.hi_eq]
    exact ⟨by linarith only [h1], by linarith only [h2]⟩
  have h₁ := (abs_le.1 (hb k.1 _ (hmem (h.outArg_le k q hq))).1).2
  have h₂ := (abs_le.1 (hb k.1 _ (hmem (x := 0) (by rw [abs_zero]; exact zero_le_one))).2.1).2
  have he := S.eps_pos (S.base k.1)
  have he₁ := S.eps_le_one (S.base k.1)
  have h₃ : S.eps (S.base k.1) * T.correction k.1 ((0, q.1.2), q.2) ≤ X :=
    (mul_le_mul_of_nonneg_left h₂ he.le).trans (mul_le_of_le_one_left hX.le he₁)
  have h₄ := le_abs_self T.shift
  change -q.1.1 + T.outgoing k.1 ((-(S.eps (S.base k.1) * q.1.1), q.1.2), q.2) + T.shift +
    S.eps (S.base k.1) * T.correction k.1 ((0, q.1.2), q.2) ≤ _
  change T.outgoing k.1 ((-(S.eps (S.base k.1) * q.1.1), q.1.2), q.2) ≤ X at h₁
  linarith only [h₁, h₃, h₄]

/-- Corollary 4.4: the derivatives through order `n` of the layer potential in the scaled variables
are at most `ε⁴` for small `ε`. Here the gap is at most `D`, `hi > 3`, and `n + 1 < M₁ / D`. The
threshold for `ε` depends on `w`. -/
theorem Small.exists_seedSourceLayer_jets (hs : T.Small M hi ε₀ hM hhi hε₀) {w : 𝕂 → Lift → ℝ}
    (hw : (𝔸).Good w) {D M₁ : ℝ} (hD : 0 < D) (hM₁ : 0 < M₁)
    (hΓ : ∀ k, ∀ q ∈ S.dom k, T.gap k q ≤ D) (hhi₃ : 3 < hi) (hpos : 0 < ε₀) {n : ℕ}
    (hn : (n : ℝ) + 1 < M₁ / D) : ∃ η > (0 : ℝ), ∀ i, S.eps i < η → ∀ {R K' : ℝ}, 1 ≤ R →
      R * S.eps i = S.radius i → WaveActualLayer n 1 (S.eps i) R K' (hs.seedSourceLayer hw M₁ i) := by
  classical
  have hgap : ∀ k, ∀ q ∈ (𝔸).dom k, hs.coeff.gap k q ≤ D := fun k q hq ↦
    hΓ k.1 _ (trace_mem_dom T hq)
  obtain ⟨c, hc, hjet⟩ := SeedTaperGraph.exists_seedPot_jet_le (g := hs.graph) hs.speed_le hw hD hM₁
    zero_le_one hgap (fun _ ↦ rfl) hhi₃ n hn
  obtain ⟨C₁, hC₁, h₁⟩ := exists_waveActualLayer_of_seedTaper n S.shear
  obtain ⟨C₂, hC₂, h₂⟩ := exists_waveActualLayer_of_charts n S.shear
  let η := min ε₀ (1 / (C₂ * c + 1))
  have hη : 0 < η := by positivity
  let F : 𝕂 → Lift → ℝ := fun k ↦ if S.eps (S.base k.1) < η then
    (𝔸).scaledLift hs.graph.height (hs.seedSourceTrace w M₁) k else fun _ ↦ 0
  let Q : {i // S.eps i ≤ ε₀} → Cover → ℝ := fun i ↦ if S.eps i.1 < η then
    hs.seedSourceLayer hw M₁ i.1 else fun _ ↦ 0
  have hpow (k : 𝕂) : S.eps (S.base k.1) ^ ((4 : ℝ) + 1) =
      S.eps (S.base k.1) * S.eps (S.base k.1) ^ 4 := by
    rw [show ((4 : ℝ) + 1) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  refine ⟨η, hη, fun i hi' {R K'} hR hRi ↦ ?_⟩
  have hi₀ : S.eps i ≤ ε₀ := hi'.le.trans (min_le_left _ _)
  have hper := h₁ (𝔸) rfl hs.graph.height_good.reg (hs.seedSourceTrace_good hw M₁).reg
    (SeedTaperGraph.height_neg (g := hs.graph) hs.speed_le) hc (fun k p hp ↦ by
      refine ⟨(hjet k p hp).1, ((hjet k p hp).2).seedTaper_mono_right ?_⟩
      refine mul_le_mul_of_nonneg_left ((hpow k).trans_le ?_) hc
      exact mul_le_of_le_one_left (pow_pos (S.eps_pos _) 4).le (S.eps_le_one _))
    (Q := fun i ↦ hs.seedSourceLayer hw M₁ i.1)
    (fun k θ κ v hv hvd ↦ hs.seedSourceLayer_eventuallyEq hw M₁ k θ κ v hv hvd) ⟨i, hi₀⟩ (K' := K') hR hRi
  have hQi : Q ⟨i, hi₀⟩ = hs.seedSourceLayer hw M₁ i := ite_eq_left hi'
  have h₃ := h₂ (𝔸) rfl (F := F) (c := c * η) (by positivity) (fun k p hp ↦ ?_) (Q := Q)
    (fun k θ κ v hv hvd ↦ ?_) ⟨i, hi₀⟩ (K' := K') hR hRi
    (fun θ κ y ↦ by rw [hQi]; exact hper.periodic₁ θ κ y)
    (fun θ κ y ↦ by rw [hQi]; exact hper.periodic₂ θ κ y)
  · rw [hQi] at h₃
    refine h₃.mono ?_
    have h₄ : η ≤ 1 / (C₂ * c + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h₄
    linarith only [h₄, hη]
  · by_cases hk : S.eps (S.base k.1) < η
    · have hF : F k = (𝔸).scaledLift hs.graph.height (hs.seedSourceTrace w M₁) k := ite_eq_left hk
      rw [hF]
      refine ⟨(hjet k p hp).1, ((hjet k p hp).2).seedTaper_mono_right ?_⟩
      refine (congrArg (c * ·) (hpow k)).trans_le ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk.le hc)
        (pow_pos (S.eps_pos _) 4).le
    · have hF : F k = fun _ ↦ 0 := ite_eq_right hk
      rw [hF]
      refine ⟨contDiffAt_const, seedTaper_jetLE_zero.seedTaper_mono_right ?_⟩
      exact mul_nonneg (mul_nonneg hc hη.le) (pow_pos (S.eps_pos _) 4).le
  · by_cases hk : S.eps (S.base k.1) < η
    · have hF : F k = (𝔸).scaledLift hs.graph.height (hs.seedSourceTrace w M₁) k := ite_eq_left hk
      have hQ : Q ((𝔸).base k) = hs.seedSourceLayer hw M₁ (S.base k.1) := ite_eq_left hk
      rw [hF, hQ]
      exact hs.seedSourceLayer_eventuallyEq hw M₁ k θ κ v hv hvd
    · have hF : F k = fun _ ↦ 0 := ite_eq_right hk
      have hQ : Q ((𝔸).base k) = fun _ ↦ 0 := ite_eq_right hk
      rw [hF, hQ]
      exact EventuallyEq.rfl

/-- The points of the interior taper are left of the end of the interval. -/
private theorem taper_lt {M₁ : ℝ} (hM₁ : 0 < M₁) (hhi₃ : 3 < hi) (i : {i // S.eps i ≤ ε₀}) :
    -M₁ * Real.log ((𝔸).eps i)⁻¹ + 3 < (𝔸).hi := by
  have h : 0 ≤ M₁ * Real.log ((𝔸).eps i)⁻¹ := mul_nonneg hM₁.le
    (Real.log_nonneg ((one_le_inv₀ ((𝔸).eps_pos i)).2 ((𝔸).eps_le_one i)))
  change _ < hi
  linarith only [h, hhi₃]

/-- At a point of a chart either the null height is attained on a graph with a radius at most `r₁ + 3`, or the layer
vanishes near the point. The lifted potential is smooth. -/
theorem Small.seedSourceTrace_dichotomy (hs : T.Small M hi ε₀ hM hhi hε₀) {w : 𝕂 → Lift → ℝ}
    (hw : (𝔸).Good w) {M₁ : ℝ} (hM₁ : 0 < M₁) (hhi₃ : 3 < hi) {k : 𝕂} {p : Lift}
    (hp : p.1.2 ∈ S.disk k.1) :
    ContDiffAt ℝ ∞ ((𝔸).scaledLift hs.graph.height (hs.seedSourceTrace w M₁) k) p ∧
    ((∃ q ∈ (𝔸).dom k, hs.graph.scaledMap k q = p ∧
        q.1.1 ≤ -M₁ * Real.log ((𝔸).eps ((𝔸).base k))⁻¹ + 3) ∨
      (𝔸).scaledLift hs.graph.height (hs.seedSourceTrace w M₁) k =ᶠ[𝓝 p] fun _ ↦ 0) :=
  SeedTaperGraph.scaledLift_dichotomy (g := hs.graph) hs.speed_le
    (SeedTaperCoeff.seedPot_good (C := hs.coeff) hw _) (taper_lt hM₁ hhi₃)
      (fun _ _ _ hq' ↦ SeedTaperCoeff.seedPot_eq_zero hq') 4 hp

/-- For small `ε` the layer potential is smooth near the unit sphere, and it vanishes near the points with
`κ ≥ 2`. -/
theorem Small.exists_seedSourceLayer_smooth (hs : T.Small M hi ε₀ hM hhi hε₀) {w : 𝕂 → Lift → ℝ}
    (hw : (𝔸).Good w) {M₁ : ℝ} (hM₁ : 0 < M₁) (hhi₃ : 3 < hi) (hpos : 0 < ε₀) :
    ∃ η > (0 : ℝ), ∀ i, S.eps i < η → ∀ (θ : Angles) (κ : ℝ) (v : UnitSphere),
      (∀ᶠ z in 𝓝 ((θ, κ, (v : Space)) : Cover), ContDiffAt ℝ ∞ (hs.seedSourceLayer hw M₁ i) z) ∧
        (2 ≤ κ → hs.seedSourceLayer hw M₁ i =ᶠ[𝓝 (θ, κ, (v : Space))] fun _ ↦ 0) := by
  obtain ⟨C₀, hC₀, hrise⟩ := T.exists_seedSource_rise_le
  obtain ⟨η₁, hη₁, -, hlog⟩ := exists_seedTaper_eps_mul_log_le M (1 + C₀)
  refine ⟨min ε₀ η₁, lt_min hpos hη₁, fun i hi' θ κ v ↦ ?_⟩
  have hi₀ : S.eps i ≤ ε₀ := hi'.le.trans (min_le_left _ _)
  have hi₁ : S.eps i ≤ η₁ := hi'.le.trans (min_le_right _ _)
  obtain ⟨k, hk, hv, hvd⟩ := (𝔸).cover ⟨i, hi₀⟩ v
  obtain rfl : S.base k.1 = i := congrArg Subtype.val hk
  have hQ := hs.seedSourceLayer_eventuallyEq hw M₁ k θ κ v hv hvd
  have hv₀ : (v : Space) ≠ 0 :=
    norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp v.property).trans_ne one_ne_zero)
  have hchart := SeedTaperAtlas.contDiffAt_coverChart (A := 𝔸) k (q := (θ, κ, (v : Space))) hv₀
  have hmem : ((𝔸).coverChart k (θ, κ, (v : Space))).1.2 ∈ (𝔸).disk k := by
    change frameProjection _ (_ • (sphereNormalize (v : Space) : Space)) ∈ _
    rwa [sphereNormalize_coe]
  refine ⟨?_, fun hκ ↦ hQ.trans ?_⟩
  · have hc : ContinuousAt (fun z : Cover ↦ z.2.2) (θ, κ, (v : Space)) := by fun_prop
    have hd : ContinuousAt (fun z : Cover ↦ ((𝔸).coverChart k z).1.2) (θ, κ, (v : Space)) :=
      hchart.continuousAt.fst.snd
    filter_upwards [hc.eventually_ne hv₀, hd.eventually (((𝔸).disk_open k).mem_nhds hmem),
      hQ.eventuallyEq_nhds] with z h3 h4 h5
    exact ((hs.seedSourceTrace_dichotomy hw hM₁ hhi₃ h4).1.comp z
      (SeedTaperAtlas.contDiffAt_coverChart (A := 𝔸) k h3)).congr_of_eventuallyEq h5
  · rcases (hs.seedSourceTrace_dichotomy hw hM₁ hhi₃ hmem).2 with ⟨q, hq, hqp, -⟩ | h2
    · exfalso
      have he := S.eps_pos (S.base k.1)
      have h3 : S.eps (S.base k.1) * T.rise ε₀ k q = (κ - 1) / S.eps (S.base k.1) :=
        congrArg (fun p : Lift ↦ p.1.1) hqp
      have h4 : κ - 1 = S.eps (S.base k.1) ^ 2 * T.rise ε₀ k q := by
        rw [eq_div_iff he.ne'] at h3
        rw [← h3]
        ring
      have h5 : -M * Real.log (S.eps (S.base k.1))⁻¹ - 1 < q.1.1 := hq.1.1.1
      have h6 := hrise hs k q hq
      have h7 : S.eps (S.base k.1) * T.rise ε₀ k q ≤ 1 / 2 := by
        refine le_trans (mul_le_mul_of_nonneg_left ?_ he.le) (hlog _ he hi₁)
        linarith only [h5, h6]
      have h8 : S.eps (S.base k.1) ^ 2 * T.rise ε₀ k q ≤ 1 * (1 / 2) := by
        rw [pow_two, mul_assoc]
        exact (mul_le_mul_of_nonneg_left h7 he.le).trans
          (mul_le_mul_of_nonneg_right (S.eps_le_one _) (by norm_num))
      linarith only [hκ, h4, h8]
    · exact hchart.continuousAt.eventually h2

end SeedTaperTraces

end NLW
