module

public import NLW.Acoustic.OuterChartDataSeedLayerApprox
public import NLW.Acoustic.OuterChartDataLayerPotential
public import NLW.Acoustic.OuterChartDataSeedFinal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact solutions with the data of the transition layer are close to it

Section 4.4. An exact flat solution is given on the side `s > s₀ = ε² R₀` near a point of the
initial section, and its potential and its velocity on the section are those of the transition
layer. Then, for small `ε` and under the hypotheses of `exists_closeAt`, the derivatives of the
velocity difference at `s₀`, also those in `ε² ∂ₛ`, are `O(ε³)`, and the derivatives of the scaled
gradients in the slow position and the angles are `O(ε⁴)`. The constants do not depend on the chart
or on the point; they may depend on `R₀`.
-/

public section

namespace NLW

open Set Filter
open scoped Topology ContDiff

local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

variable {ι K P : Type*} {S : SeedTaperAtlas ι K} {T : SeedTaperTraces S} {N Λ : ℕ}
  {lam mean heat : K → ℝ × ℝ → ℝ} {rest : K → InwardTraceParameters → ℝ}

/-- The function `G` is an exact flat solution near the point over `(s₀, x)` of the graphs of `O`,
on the side `s > s₀ = ε² R₀`, `R₀ = n + 2`, and on the section `s = s₀` near `x` its values and its
velocity are those of the transition layer. It is smooth on both sides of the section. No derivatives of the differences are
prescribed. -/
structure OuterChartStartsFrom (N Λ : ℕ) (ε : P → ℝ) (E : OuterChartEntry P)
    (X : OuterChartTransition P) (Γ : P → ℝ × ℝ → ℝ) (ℓ : ℝ) (O : OuterProfile)
    (G : OuterChartPoint → ℝ) (n : ℕ) (i : P) (x : InwardTraceParameters) : Prop where
  smooth : ∀ᶠ p in 𝓝 (O.graphPoint (ε i) (ε i ^ 2 * outerChartStart n, x)), ContDiffAt ℝ ∞ G p
  flat : ∀ᶠ q in 𝓝 ((ε i ^ 2 * outerChartStart n, x) : OuterChartPoint),
    ε i ^ 2 * outerChartStart n < q.1 → OuterProfile.flatResidual (outerChartActualFrame N Λ)
      (ε i) (ε i ^ 2 * ℓ) G (O.graphPoint (ε i) q) = 0
  potential : ∀ᶠ y in 𝓝 x, G (O.graphPoint (ε i) (ε i ^ 2 * outerChartStart n, y)) =
    outerChartLayerPotential ε E X n i (outerChartStart n, y)
  velocity : ∀ᶠ y in 𝓝 x, OuterProfile.radialVelocity G
    (O.graphPoint (ε i) (ε i ^ 2 * outerChartStart n, y)) =
      outerChartLayerVelocity ε E X (fun i z ↦ Γ i z.1) n i (outerChartStart n, y)

theorem two_le_outerChartStart (n : ℕ) : 2 ≤ outerChartStart n := by
  unfold outerChartStart
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem OuterChartLayer.start_lt {J n : ℕ} (D : OuterChartLayer T J n) :
    outerChartStart n + 1 ≤ D.hi := by linarith [D.le_hi]

theorem OuterChartMeanGrowth.reindex {P' : Type*} {ε : P → ℝ} {Y : P → Set (ℝ × ℝ)}
    {μ : P → ℝ × ℝ → ℝ} (h : OuterChartMeanGrowth ε Y μ) (j : P' → P) :
    OuterChartMeanGrowth (fun i ↦ ε (j i)) (fun i ↦ Y (j i)) fun i ↦ μ (j i) :=
  fun n ↦ (h n).imp fun _ ha ↦ OuterChartJetBounded.reindex ha j

/-- The words of the differences at the initial section are those of the difference of
the exact solution and the layer on the graphs of `O`. -/
private theorem closeAt_of_words {ε : P → ℝ} {E : OuterChartEntry P} {X : OuterChartTransition P}
    {Γ : P → ℝ × ℝ → ℝ} {ℓ T₀ : ℝ} {O : OuterProfile} {G A U Φ : OuterChartPoint → ℝ} {n m : ℕ}
    {i : P} {Y : Set (ℝ × ℝ)} {x : InwardTraceParameters} (he : 0 < ε i) (hY : IsOpen Y)
    (hx : x.1 ∈ Y)
    (hO : ∀ᶠ q in 𝓝 ((ε i ^ 2 * outerChartStart n, x) : OuterChartPoint),
      O.graphPoint (ε i) q = outerChartHeightPoint (ε i) A (outerChartUnscaleTime (ε i) q))
    (hΦ : ∀ q, Φ q = outerChartLayerPotential ε E X n i q)
    (hU : ∀ q ∈ outerChartBand (outerChartStart n) Y,
      U q = outerChartLayerVelocity ε E X (fun i z ↦ Γ i z.1) n i q)
    (hG : OuterChartStartsFrom N Λ ε E X Γ ℓ O G n i x)
    (hw : OuterChartExactAt (outerChartActualFrame N Λ) (ε i) (ε i ^ 2 * ℓ) (outerChartStart n)
        A U Φ G x →
      (∀ w : List (Option BootLetter), w.length ≤ m →
        |outerChartWord (outerChartLetter (ε i)) w (fun q ↦ OuterProfile.radialVelocity G
            (outerChartHeightPoint (ε i) A (outerChartUnscaleTime (ε i) q)) -
          U (outerChartUnscaleTime (ε i) q)) (ε i ^ 2 * outerChartStart n, x)| ≤ T₀ * ε i ^ 3) ∧
      ∀ v, ∀ w : List BootLetter, w.length ≤ m →
        |outerChartWord (outerChartLetter (ε i)) (w.map some) (fun q ↦ (ε i)⁻¹ *
          outerDir ((outerChartActualFrame N Λ).Y (ε i) v) (fun q ↦ G (outerChartHeightPoint (ε i)
            A (outerChartUnscaleTime (ε i) q)) - Φ (outerChartUnscaleTime (ε i) q)) q)
              (ε i ^ 2 * outerChartStart n, x)| ≤ T₀ * ε i ^ 4) :
    OuterChartCloseAt N Λ ε E X Γ O G m T₀ n i x := by
  have hun (y : InwardTraceParameters) : outerChartUnscaleTime (ε i)
      (ε i ^ 2 * outerChartStart n, y) = (outerChartStart n, y) :=
    outerChartUnscaleTime_start he.ne' _ y
  have hslice : Tendsto (fun y : InwardTraceParameters ↦
      ((ε i ^ 2 * outerChartStart n, y) : OuterChartPoint)) (𝓝 x)
        (𝓝 (ε i ^ 2 * outerChartStart n, x)) := (Continuous.prodMk_right _).tendsto _
  have hpt : ∀ᶠ y in 𝓝 x, O.graphPoint (ε i) (ε i ^ 2 * outerChartStart n, y) =
      outerChartHeightPoint (ε i) A (outerChartStart n, y) := by
    filter_upwards [hslice.eventually hO] with y hy
    rw [hy, hun]
  have hnear : ∀ᶠ y : InwardTraceParameters in 𝓝 x, y.1 ∈ Y :=
    continuous_fst.continuousAt.eventually (hY.mem_nhds hx)
  have hscale : Tendsto (fun q : OuterChartPoint ↦ ((ε i ^ 2 * q.1, q.2) : OuterChartPoint))
      (𝓝 (outerChartStart n, x)) (𝓝 (ε i ^ 2 * outerChartStart n, x)) :=
    ((continuous_const.mul continuous_fst).prodMk continuous_snd).tendsto (outerChartStart n, x)
  have hback (q : OuterChartPoint) : outerChartUnscaleTime (ε i) (ε i ^ 2 * q.1, q.2) = q :=
    outerChartUnscaleTime_start he.ne' q.1 q.2
  obtain ⟨h₁, h₂⟩ := hw
    { smooth := by
        have h₃ := hG.smooth
        rwa [hpt.self_of_nhds] at h₃
      flat := by
        filter_upwards [hscale.eventually hG.flat, hscale.eventually hO] with q hq hq' hlt
        have h₃ := hq (mul_lt_mul_of_pos_left hlt (pow_pos he 2))
        rwa [hq', hback] at h₃
      potential := by
        filter_upwards [hG.potential, hpt] with y hy hy'
        rw [← hy', hy, hΦ]
      velocity := by
        filter_upwards [hG.velocity, hpt, hnear] with y hy hy' hy''
        rw [← hy', hy, hU _ ⟨⟨by linarith, by linarith⟩, hy''⟩] }
  have hband : ∀ᶠ q in 𝓝 ((ε i ^ 2 * outerChartStart n, x) : OuterChartPoint),
      outerChartUnscaleTime (ε i) q ∈ outerChartBand (outerChartStart n) Y :=
    OuterChartGerms.unscale_mem (isOpen_outerChartBand hY)
      ⟨⟨by linarith, by linarith⟩, hx⟩ he.ne'
  refine ⟨fun u hu ↦ ?_, fun v u hu ↦ ?_⟩
  · rw [outerChart_word_congr (g := fun q ↦ OuterProfile.radialVelocity G
      (outerChartHeightPoint (ε i) A (outerChartUnscaleTime (ε i) q)) -
        U (outerChartUnscaleTime (ε i) q))]
    · exact h₁ u hu
    · filter_upwards [hO, hband] with q hq hq'
      rw [hq, hU _ hq']
      rfl
  · rw [outerChart_word_congr (g := fun q ↦ (ε i)⁻¹ *
      outerDir ((outerChartActualFrame N Λ).Y (ε i) v) (fun q ↦ G (outerChartHeightPoint (ε i)
        A (outerChartUnscaleTime (ε i) q)) - Φ (outerChartUnscaleTime (ε i) q)) q)]
    · exact h₂ v u hu
    · have h₃ : (fun q ↦ G (O.graphPoint (ε i) q) -
          outerChartLayerPotential ε E X n i (q.1 / ε i ^ 2, q.2)) =ᶠ[𝓝
            (ε i ^ 2 * outerChartStart n, x)] fun q ↦ G (outerChartHeightPoint (ε i) A
              (outerChartUnscaleTime (ε i) q)) - Φ (outerChartUnscaleTime (ε i) q) := by
        filter_upwards [hO] with q hq
        rw [hq, hΦ]
        rfl
      filter_upwards [h₃.eventuallyEq_nhds] with q hq
      unfold outerDir inwardTraceDirectional
      rw [hq.fderiv_eq]

section Layer

variable {n : ℕ} {M hi ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1}
  (hs : T.Small M hi ε₀ hM hhi hε₀)
  {X : OuterChartTransition K} (hgr : X.graph n = outerChartSeedAt S ε₀ (T.rise ε₀))
include hgr

/-- The potential of the transition layer along the graphs. -/
private theorem trace_eq (w : {k // S.eps (S.base k) ≤ ε₀} → Lift → ℝ)
    (hpot : X.pot n = outerChartSeedAt S ε₀ (fun k q ↦ hs.coeff.root k q * hs.coeff.pot w k q))
    {k : K} (hk : S.eps (S.base k) ≤ ε₀) (q : OuterChartPoint) :
    outerChartSeedTrace hs w ⟨k, hk⟩ q = outerChartLayerPotential (outerChartScale S)
      (outerChartSeedEntry T mean rest) X n k q := by
  unfold outerChartLayerPotential outerChartSeedTrace
  rw [hgr, hpot, outerChartSeedAt_eq hk, outerChartSeedAt_eq hk]
  have h₁ : 1 + S.eps (S.base k) ^ 2 * T.rise ε₀ ⟨k, hk⟩ (outerChartLiftPoint q) =
      1 + outerChartScale S k * (outerChartScale S k * T.rise ε₀ ⟨k, hk⟩
        (outerChartLiftPoint q)) := by
    unfold outerChartScale
    ring
  dsimp only
  rw [h₁]
  rfl

/-- The velocity of the transition layer along the graphs. -/
private theorem vel_eq (hend : outerChartStart n + 1 ≤ hi)
    (w : {k // S.eps (S.base k) ≤ ε₀} → Lift → ℝ)
    (hlay : X.layer n = outerChartSeedAt S ε₀ (fun k q ↦ hs.coeff.root k q * w k q))
    {k : K} (hk : S.eps (S.base k) ≤ ε₀) {q : OuterChartPoint}
    (hq : q ∈ outerChartBand (outerChartStart n) (S.disk k)) :
    hs.graph.outerChartVel w ⟨k, hk⟩ (outerChartLiftPoint q) =
      outerChartLayerVelocity (outerChartScale S) (outerChartSeedEntry T mean rest) X
        (fun k z ↦ outerChartSeedDensity T k z.1) n k q := by
  have hd := outerChartBand_mem_layer (k := ⟨k, hk⟩) (hM := hM)
    (hhi := hhi) (hε₀ := hε₀) (two_le_outerChartStart n) hend hq
  have h₁ := outerChartSeed_root_eq hs hd
  unfold outerChartLayerVelocity
  rw [hgr, hlay, outerChartSeedAt_eq hk, outerChartSeedAt_eq hk]
  change _ = 1 + S.eps (S.base k) * hs.coeff.velocity ⟨k, hk⟩ (outerChartLiftPoint q) -
    S.eps (S.base k) ^ 2 * (layerRoot (outerChartSeedDensity T k q.2.1) q.1 + S.eps (S.base k) *
      (hs.coeff.root ⟨k, hk⟩ (outerChartLiftPoint q) * w ⟨k, hk⟩ (outerChartLiftPoint q)))
  change hs.coeff.root ⟨k, hk⟩ (outerChartLiftPoint q) =
    layerRoot (outerChartSeedDensity T k q.2.1) q.1 at h₁
  rw [← h₁]
  change 1 + S.eps (S.base k) * hs.coeff.velocity ⟨k, hk⟩ (outerChartLiftPoint q) -
    S.eps (S.base k) ^ 2 * (hs.coeff.root ⟨k, hk⟩ (outerChartLiftPoint q) *
      (1 + S.eps (S.base k) * w ⟨k, hk⟩ (outerChartLiftPoint q))) = _
  ring

end Layer

namespace OuterChartSeedLink

variable (h : OuterChartSeedLink T N Λ lam mean heat rest) (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ)
include h hN hΛ

/-- Section 4.4. The transition `X` is given near the initial radius `R₀ = n + 2` by the layer `D`
with residual of order `J`, the inward potential has residual `O(ε^p)` near `κ = 1` with `m + 2 < p
≤ J + 2`, the mean of the inward potential has derivatives of polynomial growth, and the charts `j
i` are disks of radius `r i ≥ 1` with `r²/J²` smaller than every power of `ε`. There are `T₀` and
`ε₁`, depending on `D`, such that for `ε ≤ ε₁` every exact flat solution on the side `s > s₀`, whose
values and velocity on the section `s = s₀` near a point `x` over the chart are those of the layer,
agrees with the layer at this point through order `m` in the sense of `OuterChartCloseAt`. The
graphs of `O` near the point are those of the layer. The constants are uniform in the chart and in
`x`. -/
theorem exists_closeAt (hsh : S.shear = (Λ : ℝ) / ((10 * N : ℕ) : ℝ)) {j : P → K} {r : P → ℝ}
    (hr : ∀ i, 1 ≤ r i) (hdisk : ∀ i, S.disk (j i) = outerChartDisk (r i))
    (hscale : OuterChartFlatScale S j r)
    (hmean : OuterChartMeanGrowth (fun i ↦ outerChartScale S (j i)) (fun i ↦ S.disk (j i))
      fun i ↦ mean (j i)) {ℓ : ℝ} {p J m : ℕ} (hin : OuterChartInwardResidual T ℓ p)
    (hpJ : p ≤ J + 2) (hmp : m + 2 < p) {X : OuterChartTransition K}
    {n : ℕ} {D : OuterChartLayer T J n} (hX : OuterChartHasLayer D X) :
    ∃ T₀, 0 ≤ T₀ ∧ ∃ ε₁ > (0 : ℝ), ∀ i, outerChartScale S (j i) ≤ ε₁ →
      outerChartScale S (j i) ≤ X.threshold n →
      ∀ {O : OuterProfile} {G : OuterChartPoint → ℝ} {x : InwardTraceParameters},
      x.1 ∈ S.disk (j i) →
      (∀ᶠ q in 𝓝 ((outerChartScale S (j i) ^ 2 * outerChartStart n, x) : OuterChartPoint),
        O.graphPoint (outerChartScale S (j i)) q = outerChartHeightPoint (outerChartScale S (j i))
          (X.graph n (j i)) (outerChartUnscaleTime (outerChartScale S (j i)) q)) →
      OuterChartStartsFrom N Λ (fun i ↦ outerChartScale S (j i))
        ((outerChartSeedEntry T mean rest).reindex j) (X.reindex j)
          (fun i ↦ outerChartSeedDensity T (j i)) ℓ O G n i x →
      OuterChartCloseAt N Λ (fun i ↦ outerChartScale S (j i))
        ((outerChartSeedEntry T mean rest).reindex j) (X.reindex j)
          (fun i ↦ outerChartSeedDensity T (j i)) O G m T₀ n i x := by
  obtain ⟨hle, hgr, hlay, hpot⟩ := hX
  let ε₀ := D.ε₀
  let w := D.w
  have hs := D.small
  have hw := D.good
  have hres := D.residual
  have hR := two_le_outerChartStart n
  have hRhi := D.start_lt
  obtain ⟨t, ht₁, ht⟩ := hs.graph.exists_outerChartVel_ge hs.velocity_le hw
  let Q := {i // outerChartScale S (j i) ≤ min ε₀ t}
  let k : Q → {k // S.eps (S.base k) ≤ ε₀} := fun i ↦ ⟨j i.1, i.2.trans (min_le_left _ _)⟩
  have hY (i : Q) : IsOpen (S.disk (k i).1) := S.disk_open _
  have hε (i : Q) : 0 < S.eps (S.base (k i).1) ∧ S.eps (S.base (k i).1) ≤ 1 :=
    ⟨S.eps_pos _, S.eps_le_one _⟩
  have hgrowth : OuterChartBandGrowth (outerChartStart n) (fun i ↦ S.eps (S.base (k i).1))
      (fun i ↦ S.disk (k i).1) fun i ↦ outerChartSeedTrace hs w (k i) := by
    refine (((h.entry_bounds hN hΛ).reindex fun i : Q ↦ j i.1).layerPotential_growth hN hΛ
      (hmean.reindex fun i : Q ↦ i.1) (hs.rise_good.1.outerChart_layer_band hR hRhi k)
      ((hs.coeff.root_good.mul (SeedTaperCoeff.pot_good (C := hs.coeff) hw)).1.outerChart_layer_band hR hRhi k)
        fun i q hq ↦ ?_).congr hY fun i q _ ↦ ?_
    · have h₁ := abs_le.mp (hs.inArg_le (k i) _ (outerChartBand_mem_layer (k := k i) hR hRhi hq))
      change S.eps (S.base (k i).1) * T.rise ε₀ (k i) (outerChartLiftPoint q) ∈ _
      change -1 ≤ S.eps (S.base (k i).1) * T.rise ε₀ (k i) (outerChartLiftPoint q) ∧
        S.eps (S.base (k i).1) * T.rise ε₀ (k i) (outerChartLiftPoint q) ≤ 1 at h₁
      exact ⟨by linarith [h₁.1], by linarith [h₁.2]⟩
    · have h₁ := trace_eq (mean := mean) (rest := rest) hs hgr w hpot (k i).2 q
      refine h₁.trans ?_
      unfold outerChartLayerPotential
      rw [hgr, hpot, outerChartSeedAt_eq (k i).2, outerChartSeedAt_eq (k i).2]
      rfl
  have happ := outerChartApprox_of_layer (N := N) (Λ := Λ) (r := fun i : Q ↦ r i.1) hR hRhi h.time
    hsh hs hw hin hpJ hres ht k (fun i ↦ i.2.trans (min_le_right _ _)) (fun i ↦ hr i.1)
      (fun i y hy ↦ by
        have h₁ : y ∈ outerChartDisk (r i.1) := (hdisk i.1).subset hy
        exact le_of_lt h₁)
      (fun a ↦ (hscale a).imp fun _ hC i ↦ hC i.1) hgrowth
  obtain ⟨γ₀, Γmax, hγ, hΓ⟩ := exists_outerChartSeedDensity_inner T (fun i : Q ↦ j i.1)
    (Y₁ := fun i ↦ S.disk (j i.1)) fun _ ↦ subset_rfl
  obtain ⟨T₀, hT₀, ε₁, hε₁, hwords⟩ := happ.exists_words_le hY hε (by linarith) hΓ hγ m hmp
  refine ⟨T₀, hT₀, min ε₁ t, lt_min hε₁ ht₁, fun i hi hi' O G x hx hO hG ↦ ?_⟩
  let a : Q := ⟨i, le_min (hi'.trans hle) (hi.trans (min_le_right _ _))⟩
  have hA : (fun q ↦ T.rise ε₀ (k a) (outerChartLiftPoint q)) = X.graph n (j i) := by
    rw [hgr]
    exact funext fun q ↦ (outerChartSeedAt_eq (k a).2 q).symm
  have hw' := hwords a (hi.trans (min_le_left _ _)) x hx G
  rw [hA] at hw'
  exact closeAt_of_words (hε a).1 (hY a) hx hO
    (fun q ↦ trace_eq (mean := mean) (rest := rest) hs hgr w hpot (k a).2 q)
      (fun q hq ↦ vel_eq (mean := mean) (rest := rest) hs hgr hRhi w hlay (k a).2 hq) hG hw'

end OuterChartSeedLink

end NLW
