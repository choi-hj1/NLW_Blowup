module

public import NLW.Acoustic.SeedInnerReference
public import NLW.Acoustic.SeedInnerModel
public import NLW.Acoustic.SeedInnerFamilies
import all NLW.Acoustic.OuterChartDataSeedApprox
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.OuterExactTime
import NLW.Acoustic.OuterExactWords
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The scalar families of the transition for the actual histories

Proposition 4.3. For the comparison potential of an actual history and the graphs read at the radius
`r + ε² d`, the velocity, the slope and the residual of the leading equation on the graphs are the
values of families of the layer algebra. The residual is `ε^m` times a function of the algebra. -/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "MixedLetter" => AcousticMixedLetter

namespace SeedTaperTraces

open SeedTaperAtlas

variable {ι K : Type*} {S : SeedTaperAtlas ι K} {T : SeedTaperTraces S} {M hi ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi}
  {hε₀ : ε₀ < 1}

/-- Proposition 4.3: the residual of the leading equation for the transition approximation on the
moving graphs is `ε^m` times a function of the layer algebra, for `ε ≤ t`. Hypotheses: the residual
of order `m` of the inward potential, the residual of order `J ≥ m - 2` of the layer equation, and
the lower bound `1 / 4` of the velocity for `ε ≤ t`. -/
theorem Small.exists_seedInner_model (hs : T.Small M hi ε₀ hM hhi hε₀) {w : {k // S.eps (S.base k) ≤ ε₀} → Lift → ℝ}
    (hw : (S.layer M hi ε₀ hM hhi hε₀).Good w) {ℓ : ℝ} {m J : ℕ} (hin : OuterChartInwardResidual T ℓ m) (hm : m ≤ J + 2)
    (hres : ∃ G, (S.layer M hi ε₀ hM hhi hε₀).Good G ∧ ∀ k, ∀ q ∈ (S.layer M hi ε₀ hM hhi hε₀).dom k,
      hs.coeff.res w k q = S.eps (S.base k.1) ^ J * G k q) {t : ℝ}
    (ht : ∀ k : {k // S.eps (S.base k) ≤ ε₀}, S.eps (S.base k.1) ≤ t → ∀ q ∈ (S.layer M hi ε₀ hM hhi hε₀).dom k,
      1 / 4 ≤ hs.graph.outerChartVel w k q) :
    ∃ E, (S.layer M hi ε₀ hM hhi hε₀).Good E ∧ ∀ k : {k // S.eps (S.base k) ≤ ε₀}, S.eps (S.base k.1) ≤ t →
      ∀ q ∈ (S.layer M hi ε₀ hM hhi hε₀).dom k, (S.layer M hi ε₀ hM hhi hε₀).model (fun i ↦ S.eps i.1 ^ 2 * ℓ)
        (hs.graph.outerChartField w) k (hs.graph.map k q) = S.eps (S.base k.1) ^ m * E k q := by
  let A := S.layer M hi ε₀ hM hhi hε₀
  obtain ⟨E₀, hE₀, hEe⟩ := hin
  obtain ⟨G, hG, hGe⟩ := hres
  obtain ⟨U, hU, hUe⟩ := hs.graph.exists_outerChartVel_inv hw ht
  have hV : A.Good fun k q ↦ 1 + A.eps (A.base k) * hs.coeff.velocity k q :=
    (Good.const _ 1).add ((Good.eps _).mul hs.coeff.velocity_good)
  have hVi := hV.inv (by norm_num) hs.velocity_le
  have hSi := hs.coeff.speed_one_good.inv (by norm_num) hs.speed_le
  refine ⟨_, (hs.in_good hE₀).sub (((Good.eps_pow A (J + 2 - m)).mul
    (hs.coeff.root_good.mul hG)).mul (hSi.mul (hVi.mul hU))), fun k hk q hq ↦ ?_⟩
  have hv₀ : 1 + S.eps (S.base k.1) * hs.coeff.velocity k q ≠ 0 :=
    ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hs.velocity_le k q hq)).ne'
  have hv₁ : hs.graph.outerChartVel w k q ≠ 0 :=
    ((by norm_num : (0 : ℝ) < 1 / 4).trans_le (ht k hk q hq)).ne'
  have h₁ := SeedTaperGraph.outerChartField_model (g := hs.graph) hs.speed_le hw
    (fun i ↦ S.eps i.1 ^ 2 * ℓ) hq hv₀ hv₁
  have h₂ : A.model (fun i ↦ S.eps i.1 ^ 2 * ℓ) hs.graph.inward k (hs.graph.map k q) =
      S.eps (S.base k.1) ^ m * S.evalAt E₀ (T.inArg ε₀) k q := by
    have h₃ := hEe k.1 _ (hs.in_mem hq)
    have h₄ := SeedTaperTraces.graph_point_eq (T := T) k q
    change S.model _ T.inward k.1 ((1 + S.eps (S.base k.1) * T.inArg ε₀ k q, q.1.2), q.2) = _ at h₃
    rw [h₄] at h₃
    exact h₃
  have h₅ : hs.coeff.dens (A.one w) k q = (1 + S.eps (S.base k.1) * hs.coeff.velocity k q) *
      hs.graph.outerChartVel w k q := rfl
  have hεp : S.eps (S.base k.1) ^ 2 * S.eps (S.base k.1) ^ J =
      S.eps (S.base k.1) ^ m * S.eps (S.base k.1) ^ (J + 2 - m) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  refine h₁.trans ?_
  rw [h₂, hGe k q hq, h₅, mul_inv, mul_inv, hUe k hk q]
  exact layer_algebra _ _ _ _ _ _ hεp

end SeedTaperTraces

namespace SeedTaperHistory

open SeedTaperAtlas

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d₀ : ℝ} {r₀ : ℕ} (H : SeedTaperHistory hN hΛ aStar d₀ r₀)
  {T : SeedTaperTraces H.family.atlas} {M hi ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1}
  (hs : T.Small M hi ε₀ hM hhi hε₀) {w : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀} → Lift → ℝ}
  (hw : (H.family.atlas.layer M hi ε₀ hM hhi hε₀).Good w)

local notation "𝔸" => H.family.atlas.layer M hi ε₀ hM hhi hε₀

/-- The null heights of the graphs are within `ε` of one. -/
theorem abs_seedInner_height_sub_one_le {k} {Q : Lift} (hQ : Q ∈ (𝔸).dom k) :
    |hs.graph.height k Q - 1| ≤ (𝔸).eps ((𝔸).base k) := by
  have h₁ := hs.inArg_le k Q hQ
  have h₂ : hs.graph.height k Q - 1 = (𝔸).eps ((𝔸).base k) * T.inArg ε₀ k Q := by
    let e := H.family.atlas.eps (H.family.atlas.base k.1)
    change 1 + e ^ 2 * T.rise ε₀ k Q - 1 = e * (e * T.rise ε₀ k Q)
    ring
  rw [h₂, abs_mul, abs_of_pos ((𝔸).eps_pos _)]
  exact mul_le_of_le_one_right ((𝔸).eps_pos _).le h₁

/-- The point of the graph over a point of the section, for a height which is read from the moving
graphs at the radius `r + ε² d`: it is the point of the moving graph over a point `Q` of the chart
whose radius differs by at most one. -/
theorem seedInner_graph_point {d : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀} → Lift → ℝ} (hd : (𝔸).SeedInnerSmall d)
    {i} {I : Set ℝ} {J : ℝ} {h : Phys → ℝ}
    (hread : (𝔸).SeedInnerReading i I J (fun k q ↦ 1 + (𝔸).eps ((𝔸).base k) ^ 2 * (𝔸).seedInnerShift d (T.rise ε₀) k q)
      (outerExactTransitionHeight ((𝔸).eps i) h)) {k} (hk : (𝔸).base k = i) {z : Phys} (hz : z ∈ (𝔸).seedInnerDom k I)
    (hz₁ : ‖z.2.2‖ = 1) : ∃ Q, Q = seedTaperGraphMap ((𝔸).seedInnerRadius d k) ((𝔸).seedInnerChart k z) ∧ Q ∈ (𝔸).dom k ∧
      |Q.1.1 - z.1| ≤ 1 ∧ (𝔸).seedInnerChart k (h ((𝔸).eps i ^ 2 * z.1, z.2), z.2) = hs.graph.map k Q := by
  have hsub : I ⊆ Ioo ((𝔸).lo k) (𝔸).hi := fun r hr ↦ by
    rw [(𝔸).lo_eq, hk]
    exact ⟨by linarith only [(hread.subset hr).1], by linarith only [(hread.subset hr).2]⟩
  have hq : (𝔸).seedInnerChart k z ∈ (𝔸).dom k := seedInnerChart_mem hsub hz
  refine ⟨_, rfl, hd.graph_mem hq, ?_, ?_⟩
  · have h₁ := hd.le_one k _ hq
    change |z.1 + _ - z.1| ≤ 1
    rw [add_sub_cancel_left]
    exact h₁
  · have h₁ := hread.reads k hk z hz hz₁
    exact Prod.ext (Prod.ext h₁ rfl) rfl

/-- Proposition 4.3, for an actual history with the traces `T`: the profile of the transition for
the comparison potential and the graphs `κ = 1 + ε² b`, `b` the moving graphs read at the radius `r
+ ε² d`, over radii in the inner part `left + 5 / 2 < r < hi - 5 / 2` of the interval. The
hypotheses are: the traces are those of the history; the frequencies `Ω` in the angles of period
one; `ε` is in the range of `exists_seedInner_range` and `ε ≤ t`; the height `h` is read from the
graphs; and the residual of the leading equation is `ε^m E` on the moving graphs for `ε ≤ t`. -/
theorem seedInner_profile (hT : T.inward = H.potential) (hℓ : 0 < seedTaperEll N Λ aStar)
    {d : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀} → Lift → ℝ} (hd : (𝔸).SeedInnerSmall d) {i} {I : Set ℝ}
    {J : ℝ} {Ω : Angles} {h : Phys → ℝ} (hΩ : (2 * Real.pi) • Ω = (1 / ((𝔸).time : ℝ), Real.sqrt 2 / ((𝔸).time : ℝ)))
    (hrange : (1 + i.1.start) / 2 < 1 - i.1.eps ∧ 1 + i.1.eps < radialCut i.1.eps / 4)
    (hread : (𝔸).SeedInnerReading i I J (fun k q ↦ 1 + (𝔸).eps ((𝔸).base k) ^ 2 * (𝔸).seedInnerShift d (T.rise ε₀) k q)
      (outerExactTransitionHeight ((𝔸).eps i) h))
    (hI : ∀ r ∈ I, (𝔸).left i + 5 / 2 < r ∧ r < hi - 5 / 2) {t : ℝ} (hit : (𝔸).eps i ≤ t) {ℓ : ℝ} {m : ℕ}
    {E : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀} → Lift → ℝ}
    (hE : ∀ k, (𝔸).eps ((𝔸).base k) ≤ t → ∀ q ∈ (𝔸).dom k, (𝔸).model (fun i ↦ H.family.atlas.eps i.1 ^ 2 * ℓ)
      (hs.graph.outerChartField w) k (hs.graph.map k q) = (𝔸).eps ((𝔸).base k) ^ m * E k q) :
    (𝔸).SeedInnerProfile i I J ((𝔸).eps i ^ 2 * ℓ) Ω h (H.seedInnerReference hs hw i) ((𝔸).seedInnerShift d (T.rise ε₀))
      (hs.seedInnerSpeed d) ((𝔸).seedInnerShift d (hs.graph.outerChartVel w)) ((𝔸).seedInnerShift d (hs.seedInnerSlope w))
      fun k q ↦ (𝔸).eps ((𝔸).base k) ^ m * (𝔸).seedInnerShift d E k q := by
  have hrise : (𝔸).Good (T.rise ε₀) := hs.rise_good
  -- The point of the graph over a point of the section.
  have hpt : ∀ k, (𝔸).base k = i → ∀ z ∈ (𝔸).seedInnerDom k I, ‖z.2.2‖ = 1 →
      let q := (𝔸).seedInnerChart k z
      let Q := seedTaperGraphMap ((𝔸).seedInnerRadius d k) q
      let x : Phys := (h ((𝔸).eps i ^ 2 * z.1, z.2), z.2)
      Q ∈ (𝔸).dom k ∧ (𝔸).seedInnerChart k x = hs.graph.map k Q ∧ ContDiffAt ℝ ∞ (H.seedInnerRefChart hs w k) (hs.graph.map k Q) ∧
        H.seedInnerRefChart hs w k =ᶠ[𝓝 (hs.graph.map k Q)] hs.graph.outerChartField w k ∧
        ∀ v : List MixedLetter, dampingAmbientWord J (H.seedInnerReference hs hw i) v x =
          (𝔸).seedInnerWord (H.seedInnerRefChart hs w) v k (hs.graph.map k Q) := by
    intro k hk z hz hz₁ q Q x
    obtain ⟨Q', hQ', hQ, hr₁, hch⟩ := H.seedInner_graph_point hs hd hread hk hz hz₁
    subst hQ'
    have hrI := hI z.1 hz.1
    have hκ : h ((𝔸).eps i ^ 2 * z.1, z.2) = hs.graph.height k Q := congrArg (fun p : Lift ↦ p.1.1) hch
    have hκ₁ : |x.1 - 1| ≤ i.1.eps := by
      change |h ((𝔸).eps i ^ 2 * z.1, z.2) - 1| ≤ _
      rw [hκ]
      have := H.abs_seedInner_height_sub_one_le hs hQ
      rwa [hk] at this
    have hκ₂ := abs_le.mp hκ₁
    have hxI : x.1 ∈ Ioo ((1 + i.1.start) / 2) (radialCut i.1.eps / 4) :=
      ⟨by linarith only [hrange.1, hκ₂.1], by linarith only [hrange.2, hκ₂.2]⟩
    have hx : x ∈ (𝔸).seedInnerDom k (Ioo ((1 + i.1.start) / 2) (radialCut i.1.eps / 4)) := ⟨hxI, hz.2⟩
    have hst : ∀ κ : ℝ, (1 + i.1.start) / 2 < κ → k.1.1.start < κ := fun κ hκ ↦ by
      have h₁ : k.1.1 = i.1 := congrArg Subtype.val hk
      have h₂ : i.1.start < 1 := (H.start_mem i.1).2
      rw [h₁]
      linarith only [hκ, h₂]
    have hsm : ∀ z ∈ (𝔸).seedInnerDom k (Ioo ((1 + i.1.start) / 2) (radialCut i.1.eps / 4)),
        ContDiffAt ℝ ∞ (H.seedInnerRefChart hs w k) ((𝔸).seedInnerChart k z) := fun z hz ↦
      H.contDiffAt_seedInnerRefChart hs hT hℓ hw hz.2.2.2 (hst _ hz.1.1)
    refine ⟨hQ, hch, hch ▸ hsm x hx, ?_, fun v ↦ ?_⟩
    · have h₁ := SeedTaperGraph.seedInnerExt_eventuallyEq (g := hs.graph) hs.speed_le hw hQ (by
        rw [hk]
        have := (abs_le.mp hr₁).1
        linarith only [this, hrI.1]) (by
          have := (abs_le.mp hr₁).2
          change Q.1.1 < hi - 3 / 2
          linarith only [this, hrI.2])
      filter_upwards [h₁] with p hp
      exact congrArg (T.inward k.1 p + ·) hp
    · have h₁ := seedInner_word_of_sphere (H.contDiff_seedInnerReference hs hw hℓ i) (H.seedInnerReference_periodic hs hw i)
        isOpen_Ioo hsm (fun z hz hz₁ ↦ H.seedInnerReference_eq hs hw hT hk hz hz₁) (hk ▸ hread.radius) v x hx hz₁
      rw [h₁, hch]
  refine ⟨hΩ, hread, hd.shift_good hrise, hs.seedInnerSpeed_good hd, fun k q hq ↦ hs.seedInner_rise_radial hd hq, fun k hk z hz hz₁ ↦ ?_,
    fun k hk z hz hz₁ ↦ ?_, fun k hk z hz hz₁ ↦ ?_⟩
  · obtain ⟨hQ, -, -, he, hword⟩ := hpt k hk z hz hz₁
    rw [hword]
    have h₁ := SeedTaperGraph.outerChartField_velocity (g := hs.graph) hs.speed_le hw hQ
    have h₂ : fderiv ℝ (H.seedInnerRefChart hs w k) (hs.graph.map k _) = fderiv ℝ (hs.graph.outerChartField w k) _ := he.fderiv_eq
    change 2 * fderiv ℝ (H.seedInnerRefChart hs w k) _ seedTaperNull = _
    rw [h₂, h₁]
    rfl
  · obtain ⟨hQ, -, hsm, he, hword⟩ := hpt k hk z hz hz₁
    rw [hword]
    have h₁ := SeedTaperGraph.outerChartField_radial (g := hs.graph) hs.speed_le hw hQ
    have h₂ : (fun p ↦ 2 * fderiv ℝ (H.seedInnerRefChart hs w k) p seedTaperNull) =ᶠ[𝓝 (hs.graph.map k _)]
        fun p ↦ 2 * fderiv ℝ (hs.graph.outerChartField w k) p seedTaperNull := he.fderiv.mono fun p hp ↦ by
      beta_reduce
      rw [hp]
    rw [← h₂.fderiv_eq] at h₁
    have h₃ : DifferentiableAt ℝ (fun p ↦ fderiv ℝ (H.seedInnerRefChart hs w k) p seedTaperNull) (hs.graph.map k _) :=
      ((hsm.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
    have h₄ := DFunLike.congr_fun (h₃.hasFDerivAt.const_mul 2).fderiv seedTaperNull
    refine Eq.trans ?_ (h₄.symm.trans h₁)
    rfl
  · obtain ⟨hQ, hch, hsm, he, hword⟩ := hpt k hk z hz hz₁
    subst hk
    have h₁ := seedInner_model_eq (A := 𝔸) (J := J) hΩ (fun i ↦ H.family.atlas.eps i.1 ^ 2 * ℓ) (G := H.seedInnerReference hs hw _)
      (z := (h ((𝔸).eps ((𝔸).base k) ^ 2 * z.1, z.2), z.2)) (p := hs.graph.map k _) (by rw [← hch]; rfl) hsm
        fun v _ ↦ hword v
    refine h₁.trans ?_
    rw [SeedTaperAtlas.model_congr _ he]
    exact hE k hit _ hQ

end SeedTaperHistory

end NLW
