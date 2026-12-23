module

public import NLW.Acoustic.SeedSourceActualPotential
public import NLW.Acoustic.SeedTaperNear
import NLW.Acoustic.SeedTaperPhysical
import NLW.Acoustic.SeedTaperSource
import all NLW.Acoustic.SeedTaperPhysicalSource
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The model equation for the interior approximation of the actual histories

Corollary 4.4. The interior approximation is the inward potential plus the layer potential of a
given relative velocity `w`, which is tapered to zero between `r₁ + 1` and `r₁ + 3`, `r₁ = -M₁ log
(1/ε)`. On the graphs `κ = B` the height is `1 + ε² (-r + O(1))`. So all points with a null height
above `1 + ε² (M₁ log (1/ε) + C₀)` lie before the interior taper, and there the residual of the
approximation in the model equation is smaller than the prescribed power of `ε`, if the residual of
`w` in the layer equation is.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

open InwardSequenceStage

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Cover" => Angles × ℝ × Space
local notation "Chart" => ℝ × ℝ × Space

/-- A function on the cover along the orbit of the clock through `θ`, with the rates `Ω / ε`. -/
@[expose] def seedSourceOrbit (Ω : Angles) (ε : ℝ) (F : Cover → ℝ) (θ : Angles) (x : Chart) : ℝ :=
  F (x.1 • (ε⁻¹ • Ω) + θ, x.2)

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- Corollary 4.4 for traces `T` of an actual history of `r = 2 m - 2` stages, with the inward
potential of the history. Let the gap be at most `D`, and let `M₁ > 0`. Let `accuracy + 1 ≤ m`, let
the stage be sufficient for the core residual, and let a logarithmic interval of length `M >
accuracy * D` with right end `hi > 3` be given on which the moving graphs satisfy the smallness
conditions `hs`. Let `w` be a relative velocity in the class with residual `ε^J G`, `J ≥ accuracy`.
Then for small `ε`, at the points with `1 + ε² (M₁ log (1/ε) + C₀) < κ < κ_+/4` and for all angles,
the residual of the inward potential plus the layer potential of `w` in the model equation is at
most `C ε ^ accuracy`. The constant `C₀` depends on the traces only; `C` and the threshold for `ε`
depend on all data. -/
theorem exists_seedSource_layer (T : SeedTaperTraces H.family.atlas) (hT : T.inward = H.potential)
    (hd : 0 < d) (hℓ : 0 < seedTaperEll N Λ aStar) {m : ℕ} (hm : 1 ≤ m) (hr : r = 2 * m - 2) :
    ∃ C₀ ≥ (0 : ℝ), ∀ {D M₁ : ℝ}, 0 < D → 0 < M₁ → (∀ k, ∀ q ∈ H.family.atlas.dom k, T.gap k q ≤ D) →
      ∀ {accuracy : ℝ}, 0 ≤ accuracy → accuracy + 1 ≤ m → inwardCoreResidualStage 0 accuracy ≤ r →
      ∀ {M hi ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1} (hs : T.Small M hi ε₀ hM hhi hε₀),
        0 < ε₀ → 3 < hi → accuracy < M / D →
      ∀ {w : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀} → Lift → ℝ}
        (hw : (H.family.atlas.layer M hi ε₀ hM hhi hε₀).Good w) {J : ℕ}, accuracy ≤ J →
      ∀ {G : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀} → Lift → ℝ},
        (H.family.atlas.layer M hi ε₀ hM hhi hε₀).Good G →
        (∀ k, ∀ q ∈ (H.family.atlas.layer M hi ε₀ hM hhi hε₀).dom k, hs.coeff.res w k q =
          H.family.atlas.eps (H.family.atlas.base k.1) ^ J * G k q) →
      ∃ C ≥ (0 : ℝ), ∃ η > (0 : ℝ), ∀ u : H.Index, u.eps < η → ∀ (θ : Angles) (κ : ℝ) (v : UnitSphere),
        1 + u.eps ^ 2 * (M₁ * Real.log u.eps⁻¹ + C₀) < κ → κ < radialCut u.eps / 4 →
          |acousticModelGraphRhs u.radius (u.eps ^ 2 * seedTaperEll N Λ aStar) 0
            (seedSourceOrbit (seedTaperRates N) u.eps (H.inward u + hs.seedSourceLayer hw M₁ u) θ) 0 κ v| ≤
              C * u.eps ^ accuracy := by
  classical
  obtain ⟨C₀, hC₀, hrise⟩ := T.exists_seedSource_rise_le
  refine ⟨C₀, hC₀, fun {D M₁} hD hM₁ hΓ {acc} hacc hA hcore {M hi ε₀ hM hhi hε₀} hs hpos hhi₃ hMD {w} hw {J} hJ
    {G₀} hG₀ hres₀ ↦ ?_⟩
  let A := H.family.atlas.layer M hi ε₀ hM hhi hε₀
  let r₁ : {i : H.Index // H.family.atlas.eps i ≤ ε₀} → ℝ := fun i ↦ -M₁ * Real.log (A.eps i)⁻¹
  let P := hs.coeff.seedPot w r₁
  let L : {i : H.Index // H.family.atlas.eps i ≤ ε₀} → ℝ :=
    fun i ↦ i.1.eps ^ 2 * seedTaperEll N Λ aStar
  let Q₀ : {i : H.Index // H.family.atlas.eps i ≤ ε₀} → Cover → ℝ := fun i ↦ hs.seedSourceLayer hw M₁ i.1
  have hgap : ∀ k, ∀ q ∈ A.dom k, hs.coeff.gap k q ≤ D := fun k q hq ↦
    hΓ k.1 _ (SeedTaperTraces.trace_mem_dom T hq)
  obtain ⟨c₂, hc₂, ε₁, hε₁, herr₀⟩ := SeedTaperCoeff.exists_seedSource_err_le (C := hs.coeff) hD hM
    hs.speed_le hs.velocity_le (fun _ ↦ rfl) hgap hacc hMD hw hJ hG₀ hres₀
  obtain ⟨CN, hCN, ηN, hηN, hnear⟩ := H.exists_potential_model_le hd hℓ hm hr acc hA hcore
  obtain ⟨η₄, hη₄, hsm⟩ := hs.exists_seedSourceLayer_smooth hw hM₁ hhi₃ hpos
  have hr₂ (i) : r₁ i + 3 < A.hi := by
    have h : 0 ≤ M₁ * Real.log (A.eps i)⁻¹ := mul_nonneg hM₁.le
      (Real.log_nonneg ((one_le_inv₀ (A.eps_pos i)).2 (A.eps_le_one i)))
    change -M₁ * Real.log (A.eps i)⁻¹ + 3 < hi
    linarith only [h, hhi₃]
  have hval (k) (θ : Angles) (κ : ℝ) (v : UnitSphere)
      (h2 : frameProjection (A.center k) (A.radius (A.base k) • (v : Space)) ∈ A.disk k) :
      (A.coverChart k (θ, κ, (v : Space))).1.2 ∈ A.disk k := by
    change frameProjection _ (_ • (sphereNormalize (v : Space) : Space)) ∈ _
    rwa [sphereNormalize_coe]
  have hQ (k) (θ : Angles) (κ : ℝ) (v : UnitSphere) := hs.seedSourceLayer_eventuallyEq hw M₁ k θ κ v
  have hmodel (i) (θ : Angles) (κ : ℝ) (v : UnitSphere) (hi : A.eps i < min (min ε₁ ηN) η₄)
      (hκ₁ : 1 + A.eps i ^ 2 * (M₁ * Real.log (A.eps i)⁻¹ + C₀) < κ) (hκs : i.1.start < κ)
      (hκ₂ : κ < radialCut i.1.eps / 4) :
      |acousticModelGraphRhs i.1.radius (L i) 0
        (seedSourceOrbit (seedTaperRates N) i.1.eps (H.inward i.1 + Q₀ i) θ) 0 κ v| ≤
          (CN + c₂) * i.1.eps ^ acc := by
    obtain ⟨k, rfl, hv, hvd⟩ := A.cover i v
    have hi₁ : A.eps (A.base k) ≤ ε₁ := hi.le.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hiN : k.1.1.eps < ηN := hi.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have he := A.eps_pos (A.base k)
    have hεA : 0 ≤ A.eps (A.base k) ^ acc := Real.rpow_nonneg he.le _
    let y := frameProjection (A.center k) (A.radius (A.base k) • (v : Space))
    let s : Angles := (A.shear / A.eps (A.base k)) • y
    let p : Lift := ((κ, y), θ + s)
    have hpt : A.point k y = v := SeedTaperAtlas.point_projection A hv
    let G : {i : H.Index // H.family.atlas.eps i ≤ ε₀} → Cover → ℝ := fun i ↦ H.inward i.1 + Q₀ i
    have hchart : A.coverChart k (θ, κ, (v : Space)) =
        (((κ - 1) / A.eps (A.base k), y), θ + s) := by
      unfold SeedTaperAtlas.coverChart SeedTaperAtlas.coverPosition
      dsimp only
      rw [sphereNormalize_coe]
    -- the residual as a residual in the chart
    have hG : ∀ᶠ z in 𝓝 ((p.2 - (A.shear / A.eps (A.base k)) • p.1.2, p.1.1,
        (A.point k p.1.2 : Space)) : Cover), ContDiffAt ℝ ∞ (G (A.base k)) z := by
      have h0 : ((p.2 - (A.shear / A.eps (A.base k)) • p.1.2, p.1.1,
          (A.point k p.1.2 : Space)) : Cover) = (θ, κ, (v : Space)) := by
        change ((θ + s - s, κ, (A.point k y : Space)) : Cover) = _
        rw [hpt, add_sub_cancel_right]
      rw [h0]
      have hc : ContinuousAt (fun z : Cover ↦ z.2.1) (θ, κ, (v : Space)) := by fun_prop
      filter_upwards [hc.eventually (Ioi_mem_nhds hκs),
        (hsm (A.base k).1 (hi.trans_le (min_le_right _ _)) θ κ v).1] with z h1 h2
      exact (H.inward_contDiffAt hℓ k.1.1 (q := z) h1).add h2
    have hres := SeedTaperAtlas.acousticModelGraphRhs_eq_model (A := A) (G := G) L (k := k) (p := p) hvd hG
    have hlhs : acousticModelGraphRhs k.1.1.radius (L (A.base k)) 0
        (seedSourceOrbit (seedTaperRates N) k.1.1.eps (H.inward k.1.1 + Q₀ (A.base k)) θ) 0 κ v =
          A.model L (A.coverPull G) k p := by
      refine Eq.trans ?_ hres
      change _ = acousticModelGraphRhs _ _ 0 (fun q : Chart ↦ G (A.base k)
        (q.1 • ((A.eps (A.base k))⁻¹ • seedTaperRates N) + (θ + s - s), q.2)) 0 κ (A.point k y)
      rw [hpt, add_sub_cancel_right]
      rfl
    have hinw : |A.model L (fun k ↦ H.potential k.1) k p| ≤ CN * A.eps (A.base k) ^ acc :=
      hnear k.1 hiN p hvd hκs hκ₂
    refine (congrArg abs hlhs).trans_le ?_
    change _ ≤ (CN + c₂) * A.eps (A.base k) ^ acc
    -- the layer in the chart
    have hlift : A.coverPull G k =ᶠ[𝓝 p] fun p ↦ H.potential k.1 p + A.chartLift hs.graph.height
        (SeedTaperGraph.trace (C := hs.coeff) 4 P) k p := by
      have h1 : ∀ᶠ p : Lift in 𝓝 p, p.1.2 ∈ A.disk k :=
        (continuous_fst.snd).continuousAt.eventually ((A.disk_open k).mem_nhds hvd)
      filter_upwards [h1] with p' hp'
      obtain ⟨h2, h3⟩ := SeedTaperAtlas.point_mem hp'
      have h4 := (hQ k (p'.2 - (A.shear / A.eps (A.base k)) • p'.1.2) p'.1.1 (A.point k p'.1.2)
        h2 h3).self_of_nhds
      change _ + Q₀ (A.base k) _ = _
      refine congrArg (H.potential k.1 p' + ·) (h4.trans ?_)
      change A.chartLift hs.graph.height (SeedTaperGraph.trace (C := hs.coeff) 4 P) k _ = _
      refine congrArg _ (Prod.ext (Prod.ext ?_ ?_) ?_)
      · change 1 + A.eps (A.base k) * ((p'.1.1 - 1) / A.eps (A.base k)) = p'.1.1
        rw [mul_div_cancel₀ _ he.ne', add_sub_cancel]
      · exact SeedTaperAtlas.coverPosition_point hp'
      · change p'.2 - _ + (A.shear / A.eps (A.base k)) • A.coverPosition k _ = p'.2
        rw [SeedTaperAtlas.coverPosition_point hp', sub_add_cancel]
    obtain ⟨-, h2⟩ := hs.seedSourceTrace_dichotomy hw hM₁ hhi₃ (hval k θ κ v hvd)
    rcases h2 with ⟨q, hq, hqp, -⟩ | h2
    · -- the point lies on a graph before the second taper
      rw [hchart] at hqp
      have h3 : A.eps (A.base k) * T.rise ε₀ k q = (κ - 1) / A.eps (A.base k) :=
        congrArg (fun p : Lift ↦ p.1.1) hqp
      have h4 : κ = 1 + A.eps (A.base k) ^ 2 * T.rise ε₀ k q := by
        rw [eq_div_iff he.ne'] at h3
        linarith only [h3]
      have h5 : q.1.1 ≤ r₁ (A.base k) := by
        have h6 := hrise hs k q hq
        rw [h4] at hκ₁
        have h7 : M₁ * Real.log (A.eps (A.base k))⁻¹ + C₀ < T.rise ε₀ k q :=
          lt_of_mul_lt_mul_left (by linarith only [hκ₁]) (pow_pos he 2).le
        change q.1.1 ≤ -M₁ * Real.log (A.eps (A.base k))⁻¹
        linarith only [h6, h7]
      have hqy : q.1.2 = y := congrArg (fun p : Lift ↦ p.1.2) hqp
      have hqθ : q.2 = θ + s := congrArg (fun p : Lift ↦ p.2) hqp
      have hmap : hs.graph.map k q = p := by
        refine Prod.ext (Prod.ext h4.symm ?_) ?_
        · exact hqy
        · exact hqθ
      obtain ⟨hden, herr⟩ := herr₀ k hi₁ q hq
      have hcut' := SeedTaperGraph.cut_model_eq (g := hs.graph) hs.speed_le hw (r₁ := r₁) hr₂ L hq
        ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hs.velocity_le k q hq)).ne'
          ((by norm_num : (0 : ℝ) < 1 / 4).trans_le hden).ne'
      rw [SeedTaperCoeff.cutErr, seed_source_cutoff_eq_one (by linarith only [h5]), one_mul, one_mul, one_mul,
        hmap] at hcut'
      have hinE : hs.graph.inward = fun k ↦ H.potential k.1 := by
        funext k
        exact congrFun hT k.1
      rw [hinE] at hcut'
      have h8 : A.model L (A.coverPull G) k p = A.model L (fun k p ↦ H.potential k.1 p +
          A.chartLift hs.graph.height (SeedTaperGraph.trace (C := hs.coeff) 4 P) k p) k p :=
        SeedTaperAtlas.model_congr L hlift
      rw [h8, hcut', add_mul]
      exact (abs_sub _ _).trans (add_le_add hinw herr)
    · -- the layer vanishes near the point
      have h3 : A.coverPull G k =ᶠ[𝓝 p] H.potential k.1 := by
        have h4 : ContinuousAt (fun p : Lift ↦
            ((((p.1.1 - 1) / A.eps (A.base k), p.1.2), p.2) : Lift)) p := by fun_prop
        have h5 := h4.eventually (hchart ▸ h2)
        filter_upwards [hlift, h5] with p' h6 h7
        rw [h6]
        have h8 : A.chartLift hs.graph.height (SeedTaperGraph.trace (C := hs.coeff) 4 P) k p' = 0 := by
          have h9 : (((1 + A.eps (A.base k) * ((p'.1.1 - 1) / A.eps (A.base k)), p'.1.2), p'.2) : Lift) =
              p' := by
            refine Prod.ext (Prod.ext ?_ rfl) rfl
            change 1 + A.eps (A.base k) * ((p'.1.1 - 1) / A.eps (A.base k)) = p'.1.1
            rw [mul_div_cancel₀ _ he.ne', add_sub_cancel]
          change A.chartLift hs.graph.height (SeedTaperGraph.trace (C := hs.coeff) 4 P) k
            ((1 + A.eps (A.base k) * ((p'.1.1 - 1) / A.eps (A.base k)), p'.1.2), p'.2) = 0 at h7
          rwa [h9] at h7
        rw [h8, add_zero]
      have h4 : A.model L (A.coverPull G) k p = A.model L (fun k ↦ H.potential k.1) k p :=
        SeedTaperAtlas.model_congr L h3
      rw [h4, add_mul]
      exact hinw.trans (le_add_of_nonneg_right (mul_nonneg hc₂ hεA))
  refine ⟨CN + c₂, by positivity, min ε₀ (min (min ε₁ ηN) η₄), by positivity, fun u hu θ κ v hκ₁ hκ₂ ↦ ?_⟩
  refine hmodel ⟨u, hu.le.trans (min_le_left _ _)⟩ θ κ v (hu.trans_le (min_le_right _ _)) hκ₁
    ((H.start_mem u).2.trans ?_) hκ₂
  refine lt_of_le_of_lt (le_add_of_nonneg_right ?_) hκ₁
  exact mul_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg hM₁.le (Real.log_nonneg
    ((one_le_inv₀ u.eps_pos).2 (H.scales u).eps_le_one))) hC₀)

end SeedTaperHistory

end NLW
