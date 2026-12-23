module

public import NLW.Acoustic.OuterChartDataApproxLayer
public import NLW.Acoustic.OuterChartDataCauchy
public import NLW.Acoustic.OuterChartDataExactAt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The comparison of an exact solution with an approximate solution

Section 4.4: an exact flat solution which has the data of the approximate solution on the initial
section `s₀ = ε² R` agrees with it at `s₀` through order `n` up to `O(ε³)` for the velocity and
`O(ε⁴)` for the scaled gradients, if the residual of the approximate solution has order `j > n + 2`.
This is for small `ε`, under the hypotheses of `exists_words_le`. Only the germ at one point of the
initial section and the side `s > s₀` are used.
-/

public section

namespace NLW

open Set Filter
open scoped Topology ContDiff

/-- The germ of a function at a point determines its words. -/
theorem outerChart_word_congr {α : Type*} {δ : α → OuterChartPoint} {f g : OuterChartPoint → ℝ}
    {q : OuterChartPoint} (h : f =ᶠ[𝓝 q] g) (w : List α) :
    outerChartWord δ w f q = outerChartWord δ w g q := by
  obtain ⟨V, hV, hVo, hq⟩ := eventually_nhds_iff.mp h
  exact outerChartWord_congr_of_isOpen hVo hV w hq

/-- A bound for the directions of the chart. -/
@[expose] noncomputable def outerChartFrameSize (F : OuterFrame) : ℝ :=
  8 + ‖F.time‖ + ‖F.fast 0‖ + ‖F.fast 1‖

theorem one_le_outerChartFrameSize (F : OuterFrame) : 1 ≤ outerChartFrameSize F := by
  unfold outerChartFrameSize
  linarith [norm_nonneg F.time, norm_nonneg (F.fast 0), norm_nonneg (F.fast 1)]

theorem norm_outerFrame_le (F : OuterFrame) {e : ℝ} (he : 0 ≤ e) (he₁ : e ≤ 1) :
    ‖F.D‖ ≤ outerChartFrameSize F ∧ ∀ v, ‖F.Y e v‖ ≤ outerChartFrameSize F := by
  have h₁ := norm_nonneg F.time
  have h₂ := norm_nonneg (F.fast 0)
  have h₃ := norm_nonneg (F.fast 1)
  unfold outerChartFrameSize
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [OuterFrame.D, Prod.norm_def, norm_zero, max_eq_right h₁]
    linarith
  · have h₄ : ‖((if v = 0 then e else 0, if v = 0 then 0 else e) : ℝ × ℝ)‖ ≤ 1 := by
      rw [Prod.norm_def]
      refine max_le ?_ ?_ <;> split_ifs <;> simp [abs_of_nonneg he, he₁]
    have h₅ : ‖F.fast v‖ ≤ ‖F.fast 0‖ + ‖F.fast 1‖ := by
      match v with
      | 0 => linarith
      | 1 => linarith
    rw [OuterFrame.Y, Prod.norm_def]
    exact max_le (by linarith) (by linarith)

variable {P : Type*} {F : OuterFrame} {ε : P → ℝ} {Y : P → Set (ℝ × ℝ)} {R : ℝ} {L : P → ℝ}
  {j : ℕ} {Γ : P → ℝ × ℝ → ℝ} {A U Φ Gl : P → OuterChartPoint → ℝ} {γ₀ Γmax : ℝ}

/-- A smooth function on the bands has bounded derivatives along the graphs. -/
private theorem directional_bounded {f : P → OuterChartPoint → ℝ}
    (hf : OuterChartBandBounded R Y f) (hY : ∀ i, IsOpen (Y i)) {b : P → OuterChartPoint} {D : ℝ}
    (hb : ∀ i, ‖b i‖ ≤ D) : OuterChartBandBounded R Y fun i q ↦ fderiv ℝ (f i) q (b i) := fun n ↦
  (hf (n + 1)).slope.directional (fun i ↦ isOpen_outerChartBand (hY i)) (fun _ ↦ subset_rfl) b hb

namespace OuterChartApprox

variable (h : OuterChartApprox F ε Y R L j Γ A U Φ Gl) (hY : ∀ i, IsOpen (Y i))
  (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1)
include h hY hε

/-- The hypotheses on the coefficients in the library form of the comparison. -/
private theorem jet_bounds {I : Type*} (i : I → P) (x : I → InwardTraceParameters)
    (hx : ∀ a, (x a).1 ∈ Y (i a)) {G : I → OuterChartPoint → ℝ}
    (g : I → OutgoingInitialGraph InwardTraceParameters)
    (hg : ∀ a, OuterChartGerms F (ε (i a)) (L (i a)) R (A (i a)) (G a) (Gl (i a)) (x a) (g a))
    {b : ℝ} (hb : 0 < b) (hbU : ∀ i, ∀ q ∈ outerChartBand R (Y i), b ≤ U i q) (n : ℕ) :
    let J := OutgoingJetBound (fun a ↦ ε (i a) ^ 3) (fun a ↦ ε (i a) ^ 2 * R) (fun a ↦ {x a})
      (fun _ ↦ {v | ‖v‖ ≤ outerChartFrameSize F}) n (n + 0)
    J (fun a ↦ (g a).layerTrace) ∧ J (fun a ↦ (g a).layerTimeMass (ε (i a))) ∧
      J (fun a ↦ (g a).speed) ∧ J (fun a ↦ (g a).slope (ε (i a)) (g a).angular₁) ∧
      J (fun a ↦ (g a).slope (ε (i a)) (g a).angular₂) ∧ J (fun a ↦ (g a).curvature (ε (i a))) ∧
      J (fun a ↦ (g a).layerRadial) ∧
      J (fun a ↦ (g a).evaluatedInitialLayerResidual b (ε (i a)) j) := by
  obtain ⟨W, hW, hWe⟩ := h.radial
  obtain ⟨E, hE, hEe⟩ := h.residual
  obtain ⟨M, hM, hMe⟩ := h.mass
  have hD := one_le_outerChartFrameSize F
  have hm (a : I) : ((R, x a) : OuterChartPoint) ∈ outerChartBand R (Y (i a)) :=
    ⟨⟨by linarith, by linarith⟩, hx a⟩
  have ho (a : I) := isOpen_outerChartBand (R := R) (hY (i a))
  have hA (a : I) := (h.graph 0).1 (i a)
  have he (a : I) := (hε (i a)).1.ne'
  have hs (v : Fin 2) : OuterChartBandBounded R Y fun i ↦ outerDir (F.Y (ε i) v) (A i) :=
    directional_bounded h.graph hY (D := outerChartFrameSize F) fun i ↦ by
      rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
      exact (norm_outerFrame_le F (hε i).1.le (hε i).2).2 v
  have hss (v : Fin 2) : OuterChartBandBounded R Y
      fun i ↦ outerDir (F.Y (ε i) v) (outerDir (F.Y (ε i) v) (A i)) :=
    directional_bounded (hs v) hY (D := outerChartFrameSize F) fun i ↦ by
      rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
      exact (norm_outerFrame_le F (hε i).1.le (hε i).2).2 v
  have key {f : P → OuterChartPoint → ℝ} (hf : OuterChartBandBounded R Y f)
      {k : I → OuterChartPoint → ℝ} (hk : ∀ a, k a =ᶠ[𝓝 (ε (i a) ^ 2 * R, x a)]
        fun q ↦ f (i a) (outerChartUnscaleTime (ε (i a)) q)) :=
    hf.jetBound hY ε hε hD i x hx hk n (n + 0)
  refine ⟨key h.velocity fun a ↦ (hg a).layerTrace (ho a) (hm a) (he a) (h.velocity_eq _),
    key hM fun a ↦ (hg a).layerTimeMass (ho a) (hm a) (he a) (hA a) (h.velocity_eq _) (hMe _),
    key (f := fun i q ↦ -fderiv ℝ (A i) q (1, 0)) ?_
      fun a ↦ (hg a).speed (ho a) (hA a) (hm a) (he a),
    key (hs 0) fun a ↦ ?_, key (hs 1) fun a ↦ ?_,
    key (f := fun i q ↦ outerDir (F.Y (ε i) 0) (outerDir (F.Y (ε i) 0) (A i)) q +
      outerDir (F.Y (ε i) 1) (outerDir (F.Y (ε i) 1) (A i)) q) ?_
        fun a ↦ (hg a).curvature (ho a) (hA a) (hm a) (he a),
    key hW fun a ↦ (hg a).layerRadial (ho a) (hm a) (he a) (hWe _),
    key hE fun a ↦ (hg a).evaluatedResidual (ho a) (hm a) (he a) hb (h.velocity_eq _)
      (hbU _) (hEe _)⟩
  · intro k
    have h₁ := (directional_bounded h.graph hY (b := fun _ ↦ (1, 0)) (fun _ ↦ le_rfl) k)
    refine (h₁.const_mul (fun i ↦ isOpen_outerChartBand (hY i)) (fun _ ↦ subset_rfl)
      (c := fun _ ↦ -1) (C := 1) fun _ ↦ by simp).congr (fun i ↦ isOpen_outerChartBand (hY i))
        (fun _ ↦ subset_rfl) fun i q _ ↦ ?_
    exact (neg_one_mul _).symm
  · rw [(hg a).angular₁]
    exact (hg a).slope (ho a) (hA a) (hm a) (he a) _
  · rw [(hg a).angular₂]
    exact (hg a).slope (ho a) (hA a) (hm a) (he a) _
  · intro k
    exact (hss 0 k).add (hss 1 k) (fun i ↦ isOpen_outerChartBand (hY i)) fun _ ↦ subset_rfl

/-- The bounds of the library form of the comparison in the letters of the chart. -/
private theorem words_of_germs {k : P} {y : InwardTraceParameters} (hy : y.1 ∈ Y k)
    {G : OuterChartPoint → ℝ} {g : OutgoingInitialGraph InwardTraceParameters}
    (hga : OuterChartGerms F (ε k) (L k) R (A k) G (Gl k) y g) {n : ℕ} (hj : n + 2 < j) {T : ℝ}
    (hT : 0 ≤ T) (hw : ∀ w : List (Option InwardTraceParameters), w.length ≤ n + 0 →
      w.countP Option.isNone ≤ n →
      (∀ v, some v ∈ w → v ∈ {v | ‖v‖ ≤ outerChartFrameSize F}) →
      |outgoingJetWord 1 w (fun q ↦ g.velocityDifference (ε k ^ 2 * q.1, q.2)) (R, y)| ≤
        T * ε k ^ (j + 1 - w.countP Option.isNone) ∧
      ∀ v ∈ ({g.angular₁, g.angular₂} : Set InwardTraceParameters),
        |outgoingJetWord 1 w (fun q ↦ g.gradientDifference (ε k) v (ε k ^ 2 * q.1, q.2))
          (R, y)| ≤ T * ε k ^ (j + 3 - w.countP Option.isNone)) :
    (∀ w : List (Option BootLetter), w.length ≤ n →
      |outerChartWord (outerChartLetter (ε k)) w (fun q ↦ OuterProfile.radialVelocity G
          (outerChartHeightPoint (ε k) (A k) (outerChartUnscaleTime (ε k) q)) -
        U k (outerChartUnscaleTime (ε k) q)) (ε k ^ 2 * R, y)| ≤ T * ε k ^ 3) ∧
    ∀ v, ∀ w : List BootLetter, w.length ≤ n →
      |outerChartWord (outerChartLetter (ε k)) (w.map some) (fun q ↦ (ε k)⁻¹ *
        outerDir (F.Y (ε k) v) (fun q ↦ G (outerChartHeightPoint (ε k) (A k)
          (outerChartUnscaleTime (ε k) q)) - Φ k (outerChartUnscaleTime (ε k) q)) q)
            (ε k ^ 2 * R, y)| ≤ T * ε k ^ 4 := by
  have he : ε k ≠ 0 := (hε k).1.ne'
  have hm : ((R, y) : OuterChartPoint) ∈ outerChartBand R (Y k) :=
    ⟨⟨by linarith, by linarith⟩, hy⟩
  have ho := isOpen_outerChartBand (R := R) (hY k)
  have hp : ContDiff ℝ ∞ fun q : OuterChartPoint ↦ (g.graph q, q.2) :=
    hga.smooth_graph.prodMk contDiff_snd
  have hv : ContDiff ℝ ∞ g.velocityDifference := by
    refine ContDiff.sub (ContDiff.comp (g := g.velocity) ?_ hp)
      (ContDiff.comp (g := g.layerVelocity) ?_ hp)
    · rw [hga.velocity]
      exact OuterProfile.contDiff_radialVelocity hga.smooth_potential
    · rw [hga.layerVelocity]
      exact OuterProfile.contDiff_radialVelocity hga.smooth_layer
  have hH : ContDiff ℝ ∞ (outgoingGraphDifference g.graph g.potential
      g.layerPotential) :=
    (hga.smooth_potential.comp hp).sub (hga.smooth_layer.comp hp)
  have hgrad (v : InwardTraceParameters) : g.gradientDifference (ε k) v = fun q ↦
      outerDir v (outgoingGraphDifference g.graph g.potential
        g.layerPotential) q / ε k := by
    funext q
    unfold OutgoingInitialGraph.gradientDifference outgoingGradient
    exact congrArg (· / ε k) (outerDir_slice hH v q)
  obtain ⟨h₁, h₂⟩ := OutgoingInitialGraph.outerChartInitialLayer_words (g := g) (F := F) hj
    (hε k).1 (hε k).2 hT (V := {v | ‖v‖ ≤ outerChartFrameSize F})
    (fun k ↦ (norm_outerChartDirection_le k).trans (by
      unfold outerChartFrameSize
      linarith [norm_nonneg F.time, norm_nonneg (F.fast 0), norm_nonneg (F.fast 1)]))
    hga.angular₁ hga.angular₂ (x := y) (R₀ := R) hv (fun v ↦ by
      rw [hgrad]
      exact (contDiff_outerDir hH _).div_const _)
    fun w hw' hc hV ↦ hw w hw' hc hV
  have hmem := OuterChartGerms.unscale_mem ho hm he
  have e₁ : g.velocityDifference =ᶠ[𝓝 (ε k ^ 2 * R, y)] fun q ↦
      OuterProfile.radialVelocity G (outerChartHeightPoint (ε k) (A k)
        (outerChartUnscaleTime (ε k) q)) - U k (outerChartUnscaleTime (ε k) q) := by
    filter_upwards [hga.on_graph he (OuterProfile.radialVelocity_germ hga.potential),
      hga.on_graph he (OuterProfile.radialVelocity_germ hga.layer), hmem] with q h₃ h₄ h₅
    unfold OutgoingInitialGraph.velocityDifference outgoingGraphDifference
    rw [hga.velocity, hga.layerVelocity, h₃.1, h₄.1, h₃.2, h.velocity_eq _ _ h₅]
  have e₂ : outgoingGraphDifference g.graph g.potential g.layerPotential
      =ᶠ[𝓝 (ε k ^ 2 * R, y)] fun q ↦ G (outerChartHeightPoint (ε k) (A k)
        (outerChartUnscaleTime (ε k) q)) - Φ k (outerChartUnscaleTime (ε k) q) := by
    filter_upwards [hga.on_graph he hga.potential, hga.on_graph he hga.layer, hmem]
      with q h₃ h₄ h₅
    unfold outgoingGraphDifference
    rw [h₃.1, h₄.1, h₃.2, h.potential_eq _ _ h₅]
  refine ⟨fun w hw ↦ ?_, fun v w hw ↦ ?_⟩
  · rw [← outerChart_word_congr e₁ w]
    exact h₁ w hw
  · have e₃ : g.gradientDifference (ε k) (F.Y (ε k) v) =ᶠ[𝓝 (ε k ^ 2 * R, y)] fun q ↦
        (ε k)⁻¹ * outerDir (F.Y (ε k) v) (fun q ↦ G (outerChartHeightPoint (ε k) (A k)
          (outerChartUnscaleTime (ε k) q)) - Φ k (outerChartUnscaleTime (ε k) q)) q := by
      rw [hgrad]
      filter_upwards [e₂.eventuallyEq_nhds] with q hq
      unfold outerDir inwardTraceDirectional
      rw [hq.fderiv_eq, div_eq_inv_mul]
    rw [← outerChart_word_congr e₃]
    exact h₂ v w hw

/-- Section 4.4, the comparison of the Cauchy data. The approximate solutions have residual `O(ε^j)`
with `j > n + 2`, and `Γ` is between two positive constants over the sets `Y i`. There are constants
`T` and `ε₁`, uniform over the family, such that for `ε i ≤ ε₁`, for every point `x` over `Y i` and
for every exact flat solution near this point of the initial graph `r = R`, on the side `r > R`,
with the data of the approximate solution there, the words of length at most `n` of the velocity
difference are at most `T ε³` and the tangential words of the scaled gradients of the potential
difference are at most `T ε⁴`. -/
theorem exists_words_le (hR : 1 ≤ R) (hΓ : OuterChartDensity Y Γ γ₀ Γmax) (hγ : γ₀ ≤ Γmax)
    (n : ℕ) (hj : n + 2 < j) : ∃ T, 0 ≤ T ∧ ∃ ε₁ > (0 : ℝ), ∀ i, ε i ≤ ε₁ →
      ∀ x : InwardTraceParameters, x.1 ∈ Y i → ∀ G : OuterChartPoint → ℝ,
        OuterChartExactAt F (ε i) (L i) R (A i) (U i) (Φ i) G x →
        (∀ w : List (Option BootLetter), w.length ≤ n →
          |outerChartWord (outerChartLetter (ε i)) w (fun q ↦ OuterProfile.radialVelocity G
              (outerChartHeightPoint (ε i) (A i) (outerChartUnscaleTime (ε i) q)) -
            U i (outerChartUnscaleTime (ε i) q)) (ε i ^ 2 * R, x)| ≤ T * ε i ^ 3) ∧
        ∀ v, ∀ w : List BootLetter, w.length ≤ n →
          |outerChartWord (outerChartLetter (ε i)) (w.map some) (fun q ↦ (ε i)⁻¹ *
            outerDir (F.Y (ε i) v) (fun q ↦ G (outerChartHeightPoint (ε i) (A i)
              (outerChartUnscaleTime (ε i) q)) - Φ i (outerChartUnscaleTime (ε i) q)) q)
                (ε i ^ 2 * R, x)| ≤ T * ε i ^ 4 := by
  obtain ⟨b, hb, hbU⟩ := h.lower
  obtain ⟨T₁, hT₁, hdens⟩ := h.density
  have hΓmax : 0 < Γmax := hΓ.pos.trans_le hγ
  let ε₁ : ℝ := R / (2 * (1 + Γmax)) / (T₁ + 1)
  have hq₀ : 0 < R / (2 * (1 + Γmax)) := div_pos (by linarith) (by positivity)
  have hε₁ : 0 < ε₁ := div_pos hq₀ (by linarith)
  let I := {a : (P × InwardTraceParameters) × (OuterChartPoint → ℝ) //
    ε a.1.1 ≤ ε₁ ∧ a.1.2.1 ∈ Y a.1.1 ∧
      OuterChartExactAt F (ε a.1.1) (L a.1.1) R (A a.1.1) (U a.1.1) (Φ a.1.1) a.2 a.1.2}
  let i : I → P := fun a ↦ a.1.1.1
  let x : I → InwardTraceParameters := fun a ↦ a.1.1.2
  have hx (a : I) : (x a).1 ∈ Y (i a) := a.2.2.1
  have hex (a : I) := a.2.2.2
  have hm (a : I) : ((R, x a) : OuterChartPoint) ∈ outerChartBand R (Y (i a)) :=
    ⟨⟨by linarith, by linarith⟩, hx a⟩
  have ho (a : I) := isOpen_outerChartBand (R := R) (hY (i a))
  have hA (a : I) := (h.graph 0).1 (i a)
  have he (a : I) : ε (i a) ≠ 0 := (hε (i a)).1.ne'
  have hgerm (a : I) := exists_outerChartGerms (F := F) (L := L (i a)) (ho a) (hA a) (hm a) (he a)
    (hex a).smooth (h.smooth (i a) _ (hm a))
  choose g hg using hgerm
  have hnear (a : I) : ∀ᶠ y in 𝓝 (x a), y.1 ∈ Y (i a) :=
    continuous_fst.continuousAt.eventually ((hY (i a)).mem_nhds (hx a))
  have hslice (a : I) : Tendsto (fun y : InwardTraceParameters ↦
      ((ε (i a) ^ 2 * R, y) : OuterChartPoint)) (𝓝 (x a)) (𝓝 (ε (i a) ^ 2 * R, x a)) :=
    (Continuous.prodMk_right _).tendsto _
  have hun (a : I) (y : InwardTraceParameters) : outerChartUnscaleTime (ε (i a))
      (ε (i a) ^ 2 * R, y) = (R, y) := outerChartUnscaleTime_start (he a) R y
  obtain ⟨T, hT, hwords⟩ := OutgoingInitialGraph.outgoing_initial_jets_of_layer_mass_expansion
    g (fun a ↦ ε (i a)) (R₀ := R) (Γmax := Γmax) (b₀ := b) (T := T₁) hR hΓmax hb
    (fun a z ↦ Γ (i a) z.1) (fun a ↦ {x a}) (fun _ ↦ {v | ‖v‖ ≤ outerChartFrameSize F}) n 0 j hj
    (fun a ↦ (hε _).1) (fun a ↦ (hε _).2)
    (fun a ↦ by
      have h₁ : ε (i a) * (T₁ + 1) ≤ R / (2 * (1 + Γmax)) :=
        (le_div_iff₀ (by linarith)).mp a.2.1
      linarith [(hε (i a)).1])
    (fun a ↦ (hg a).smooth_graph) (fun a ↦ (hg a).smooth_potential)
    (fun a ↦ (hg a).smooth_layer)
    (fun a ↦ by
      rw [(hg a).velocity]
      exact OuterProfile.contDiff_radialVelocity (hg a).smooth_potential)
    (fun a ↦ by
      rw [(hg a).layerVelocity]
      exact OuterProfile.contDiff_radialVelocity (hg a).smooth_layer)
    (fun a p ↦ congrFun (hg a).velocity p) (fun a p ↦ congrFun (hg a).layerVelocity p)
    (fun a ↦ by
      rw [(hg a).fast]
      exact (norm_outerFrame_le F (hε (i a)).1.le (hε (i a)).2).1)
    (fun a ↦ by
      rw [(hg a).angular₁]
      exact (norm_outerFrame_le F (hε (i a)).1.le (hε (i a)).2).2 0)
    (fun a ↦ by
      rw [(hg a).angular₂]
      exact (norm_outerFrame_le F (hε (i a)).1.le (hε (i a)).2).2 1)
    (fun a y hy ↦ by
      rw [mem_singleton_iff.mp hy]
      have h₁ := (contDiff_outerChartUnscaleTime (ε (i a))).continuous.tendsto
        (ε (i a) ^ 2 * R, x a)
      rw [hun] at h₁
      filter_upwards [nhdsWithin_le_nhds ((hg a).on_graph (he a)
        (hg a).potential.eventuallyEq_nhds), nhdsWithin_le_nhds (h₁.eventually ((hex a).flat_closed (ho a)
          (hA a) (hm a) (hb.trans_le (hbU _ _ (hm a))).ne')),
          self_mem_nhdsWithin] with q hq hq' hs
      have h₂ : (g a).residual (ε (i a)) q = OuterProfile.flatResidual F (ε (i a)) (L (i a))
          (g a).potential ((g a).graph q, q.2) := by
        unfold OutgoingInitialGraph.residual OuterProfile.flatResidual
        rw [(hg a).velocity, (hg a).lowerOrder, (hg a).fast, (hg a).angular₁, (hg a).angular₂]
        rfl
      rw [h₂, OuterProfile.flatResidual_germ hq.1, hq.2]
      refine hq' ?_
      change R ≤ q.1 / ε (i a) ^ 2
      rw [le_div_iff₀ (pow_pos (hε _).1 2), mul_comm]
      exact hs.1)
    (fun a y hy ↦ by
      rw [mem_singleton_iff.mp hy, ((hg a).layerTrace (ho a) (hm a) (he a)
        (h.velocity_eq _)).eq_of_nhds, hun]
      exact hbU _ _ (hm a))
    (fun a y hy ↦ by
      rw [mem_singleton_iff.mp hy]
      have h₁ := hΓ.mem (i a) _ (hx a)
      refine ⟨hΓ.pos.trans_le h₁.1, h₁.2, ?_⟩
      rw [(hg a).timeCoeff (ho a) (hm a) (he a) (hA a) (hex a).velocity.self_of_nhds]
      exact hdens _ _ (hm a))
    (fun a y hy ↦ by
      rw [mem_singleton_iff.mp hy]
      filter_upwards [(hslice a).eventually ((hg a).on_graph (he a)
        (OuterProfile.radialVelocity_germ (hg a).potential)), (hslice a).eventually
          ((hg a).on_graph (he a) (OuterProfile.radialVelocity_germ (hg a).layer)),
            (hex a).velocity, hnear a] with y h₁ h₂ h₃ h₄
      unfold OutgoingInitialGraph.velocityDifference outgoingGraphDifference
      rw [(hg a).velocity, (hg a).layerVelocity, h₁.1, h₂.1, h₁.2, hun, h₃,
        h.velocity_eq _ _ ⟨⟨by linarith, by linarith⟩, h₄⟩, sub_self])
    (fun a y hy ↦ by
      rw [mem_singleton_iff.mp hy]
      filter_upwards [(hslice a).eventually ((hg a).on_graph (he a) (hg a).potential),
        (hslice a).eventually ((hg a).on_graph (he a) (hg a).layer),
          (hex a).potential, hnear a] with y h₁ h₂ h₃ h₄
      unfold outgoingGraphDifference
      rw [h₁.1, h₂.1, h₁.2, hun, h₃,
        h.potential_eq _ _ ⟨⟨by linarith, by linarith⟩, h₄⟩, sub_self])
    (fun a ↦ by
      rw [(hg a).lowerOrder]
      exact contDiff_const)
    (h.jet_bounds hY hε i x hx g hg hb hbU n)
  refine ⟨T, hT, ε₁, hε₁, fun k hk y hy G hG ↦ ?_⟩
  let a : I := ⟨((k, y), G), hk, hy, hG⟩
  exact h.words_of_germs hY hε hy (hg a) hj hT fun w hw hc hV ↦ hwords a y rfl w hw hc hV

end OuterChartApprox

end NLW
