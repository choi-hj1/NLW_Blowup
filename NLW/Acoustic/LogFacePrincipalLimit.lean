module

public import NLW.Acoustic.LogFaceReciprocalBudget

/-! # Principal limit and reciprocal row of the logarithmic band balance

(8.34) and step 2 of the proof of Proposition 8.1.

* `graphJoinPhysicalRapidRow_add`: the reciprocal (rapid) row is additive in the
  symbol, so the band test can be split into a plateau and a transition part.
* `GraphJoinFailureSequence.exists_physicalRapidRow_plateau_budget`: on the plateau
  part, with uniform amplitude bounds and a lower frequency threshold `N ≥ 1`,
  the rapid row is at most `C / N`. Nothing is assumed about the transition part.
* `GraphJoinFailureSequence.exists_bandRapidRow_budget_of_split`: the reciprocal row at
  fixed `J` has budget `c_J + o(1)`: the plateau gives `c_J = C / ((n_J - w_J) / A)`,
  which tends to zero. Assume the transition row is eventually bounded by `Kop J * mass J m`,
  with `mass J m → 0` for each fixed `J`.
* `GraphJoinFailureSequence.eq_zero_of_bandActualBalance_of_comparison`: the double
  limit, with the principal limit taken on a fixed comparison pairing `W`. The
  difference between the band comparison pairing and `W` is charged to the
  replacement row, so only the comparison pairing needs inner limits.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Slice" => ℝ → Space → Space → ℂ

/-- The physical rapid row is additive in the symbol when both midpoint kernels
are integrable. -/
theorem graphJoinPhysicalRapidRow_add (b : Fin 3 → Fin 3 → FT → ℝ) (B : FT → Space)
    (w : ScalarCoordinates 3 → ℂ) (V : ℝ → ℝ) (k δ : ℝ) {q r : Slice} :
    let P (t : ℝ) := graphJoinRapidReciprocalAmplitude (fun i j y ↦ b i j (t, y))
      (carrierScale k δ t) (V t)
    let u := graphJoinPhysicalMixedMode b B w k δ true + graphJoinPhysicalMixedMode b B w k δ false
    Integrable (highPhysicalMidpointKernel id q (graphJoinPhysicalApplyRow P u) u)
      (highSignedShiftMeasure.prod MFT) →
    Integrable (highPhysicalMidpointKernel id r (graphJoinPhysicalApplyRow P u) u)
      (highSignedShiftMeasure.prod MFT) →
    graphJoinPhysicalRapidRow b B w V k δ (q + r) =
      graphJoinPhysicalRapidRow b B w V k δ q + graphJoinPhysicalRapidRow b B w V k δ r := by
  intro P u hq hr
  have h : graphJoinMidpointPairing highSignedShiftMeasure (q + r) (graphJoinPhysicalApplyRow P u) u =
      graphJoinMidpointPairing highSignedShiftMeasure q (graphJoinPhysicalApplyRow P u) u +
        graphJoinMidpointPairing highSignedShiftMeasure r (graphJoinPhysicalApplyRow P u) u := by
    rw [graphJoinMidpointPairing, graphJoinMidpointPairing, graphJoinMidpointPairing,
      ← integral_add hq hr]
    exact integral_congr_ae (.of_forall fun p ↦ by
      simp only [highPhysicalMidpointKernel, Pi.add_apply, add_mul])
  show -(2 * (graphJoinMidpointPairing highSignedShiftMeasure (q + r)
      (graphJoinPhysicalApplyRow P u) u).im) =
    -(2 * (graphJoinMidpointPairing highSignedShiftMeasure q (graphJoinPhysicalApplyRow P u) u).im) +
      -(2 * (graphJoinMidpointPairing highSignedShiftMeasure r (graphJoinPhysicalApplyRow P u) u).im)
  rw [h, Complex.add_im]
  ring

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)

/-- The bracket norm of each extracted test is at most one (normalization). -/
theorem adjointBracketNorm_v_le_one_principalLimit (m : ℕ) :
    adjointBracketNorm (S.v (S.σ m)) ≤ 1 := by
  let v := S.v (S.σ m)
  have h : adjointBracketNorm v + scalarL2Norm (scalarTimeDeriv v) +
      adjointInverseScaleNorm (S.bandScale m) v = 1 := (S.mem (S.σ m)).2.2.2
  have h₁ : 0 ≤ scalarL2Norm (scalarTimeDeriv v) := Real.sqrt_nonneg _
  have h₂ : 0 ≤ adjointInverseScaleNorm (S.bandScale m) v := Real.sqrt_nonneg _
  linarith only [h, h₁, h₂]

/-- (8.35), plateau part of the reciprocal row: a symbol with uniform amplitude bounds, compact time
support and lower frequency threshold `N ≥ 1` has rapid row at most `C / N`, with `C` independent of
the member, the symbol and `N`. -/
theorem exists_physicalRapidRow_plateau_budget {M K R : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hR : 0 ≤ R)
    (hb : ∀ m i j, Measurable (S.metric (S.σ m) i j))
    (hV : ∀ m, Measurable (S.rapidPotential (S.σ m)))
    (hbM : ∀ m t z ξ,
      ‖graphJoinMetricSignedAmplitude (fun i j x ↦ S.metric (S.σ m) i j (t, x)) false z ξ‖ ≤
        M * japaneseBracket ξ)
    (hp : ∀ m, ∃ hp : ∀ t, WeylAmplitudeBounds (fun z ξ ↦
        ((S.rapidPotential (S.σ m) t / 2 : ℝ) : ℂ) *
          graphJoinMetricSignedAmplitude (fun i j x ↦ S.metric (S.σ m) i j (t, x)) true z ξ) (-1),
      ∀ t, (hp t).C₀ ≤ R ∧ (hp t).C₁ ≤ R) :
    ∃ C ≥ (0 : ℝ), ∀ (m : ℕ) {N : ℝ}, 1 ≤ N → ∀ {s : Set ℝ}, IsCompact s →
      ∀ {q : Slice}, (∀ t ∉ s, q t = 0) →
      (∀ t z ξ, S.bandScale m t * japaneseBracket ξ < N → q t z ξ = 0) →
      Measurable (fun x : ℝ × Space × Space ↦ q x.1 x.2.1 x.2.2) →
      (∀ t z ξ, conj (q t (-z) ξ) = q t z ξ) →
      ∀ (hq : ∀ t, WeylAmplitudeBounds (q t) 0), (∀ t, (hq t).C₀ ≤ K ∧ (hq t).C₁ ≤ K) →
      |graphJoinPhysicalRapidRow (S.metric (S.σ m)) (S.drift (S.σ m)) (S.v (S.σ m))
        (S.rapidPotential (S.σ m)) (S.k (S.σ m)) δ q| ≤ C / N := by
  obtain ⟨C, hC, hest⟩ := exists_abs_graph_join_physical_logBand_rapid_le hM hK hR
  refine ⟨C, hC, fun m N hN s hs q hqs hband hqm hqr hq hqK ↦ ?_⟩
  obtain ⟨hp', hpR⟩ := hp m
  have hc : Continuous (fun t ↦ (S.bandScale m t ^ 2)⁻¹) := by
    have hH : Continuous (S.bandScale m) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    exact (hH.pow 2).inv₀ fun t ↦ pow_ne_zero _ (mul_pos (S.k_pos _) (Real.exp_pos _)).ne'
  obtain ⟨D, hD⟩ := hs.bddAbove_image hc.continuousOn
  have hHD (t : ℝ) (ht : t ∈ s) : (S.bandScale m t ^ 2)⁻¹ ≤ max D 0 :=
    (hD (mem_image_of_mem _ ht)).trans (le_max_left _ _)
  have htest := S.v_isAdjointTest (S.σ m)
  have h := hest (S.metric (S.σ m)) (S.drift (S.σ m)) (S.v (S.σ m))
    (S.k_pos (S.σ m)) δ (S.rapidPotential (S.σ m)) htest.1 htest.2.1 (hV m) (hb m) (hbM m)
    hs.isClosed.measurableSet hN (le_max_right D 0) hHD hqs hband hqm hqr hq hqK hp' hpR
  have hbr₀ : 0 ≤ adjointBracketNorm (S.v (S.σ m)) := Real.sqrt_nonneg _
  have hbr : adjointBracketNorm (S.v (S.σ m)) ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hbr₀
      (S.adjointBracketNorm_v_le_one_principalLimit m) 2
  unfold graphJoinPhysicalRapidRow
  rw [abs_neg]
  exact h.trans ((mul_le_mul_of_nonneg_left hbr
    (div_nonneg hC (zero_le_one.trans hN))).trans_eq (mul_one _))

variable {n w : ℕ → ℝ} (hn : Tendsto n atTop atTop) {α : ℝ} (hα : 0 < α)
  {Q : WeylTestAmbient → ℝ}

/-- The reciprocal row of (8.35) at fixed `J`. Split the band symbol into a plateau part `qp`
(uniform amplitude bounds and lower threshold `(n_J - w_J) / A`, as in `exists_bandRapidRow_budget`)
and a transition part `qt`. Assume the transition row is eventually bounded by `Kop J * mass J m`,
with `mass J m → 0` for each fixed `J`. The budget is `c_J + o(1)` with `c_J → 0`. -/
theorem exists_bandRapidRow_budget_of_split {χ : ℕ → ℕ → ℝ → ℝ}
    (hw₁ : ∀ j, w j ≤ 1) {A M K R : ℝ} (hA : 0 < A) (hM : 0 ≤ M) (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hN : ∀ J, 1 ≤ (n J - w J) / A)
    (hb : ∀ m i j, Measurable (S.metric (S.σ m) i j))
    (hV : ∀ m, Measurable (S.rapidPotential (S.σ m)))
    (hbM : ∀ m t z ξ,
      ‖graphJoinMetricSignedAmplitude (fun i j x ↦ S.metric (S.σ m) i j (t, x)) false z ξ‖ ≤
        M * japaneseBracket ξ)
    (hp : ∀ m, ∃ hp : ∀ t, WeylAmplitudeBounds (fun z ξ ↦
        ((S.rapidPotential (S.σ m) t / 2 : ℝ) : ℂ) *
          graphJoinMetricSignedAmplitude (fun i j x ↦ S.metric (S.σ m) i j (t, x)) true z ξ) (-1),
      ∀ t, (hp t).C₀ ≤ R ∧ (hp t).C₁ ≤ R)
    {qp qt : ℕ → ℕ → Slice} {s : ℕ → ℕ → Set ℝ} {Kop : ℕ → ℝ} {mass : ℕ → ℕ → ℝ}
    (hsplit : ∀ J, ∀ᶠ m in atTop, S.bandAmplitude hn hα J w Q m (χ J m) = qp J m + qt J m)
    (hint : ∀ J, ∀ᶠ m in atTop,
      let l := S.σ m
      let P (t : ℝ) := graphJoinRapidReciprocalAmplitude (fun i j y ↦ S.metric l i j (t, y))
        (carrierScale (S.k l) δ t) (S.rapidPotential l t)
      let u := graphJoinPhysicalMixedMode (S.metric l) (S.drift l) (S.v l) (S.k l) δ true +
        graphJoinPhysicalMixedMode (S.metric l) (S.drift l) (S.v l) (S.k l) δ false
      Integrable (highPhysicalMidpointKernel id (qp J m) (graphJoinPhysicalApplyRow P u) u)
          (highSignedShiftMeasure.prod MFT) ∧
        Integrable (highPhysicalMidpointKernel id (qt J m) (graphJoinPhysicalApplyRow P u) u)
          (highSignedShiftMeasure.prod MFT))
    (hplat : ∀ J, ∀ᶠ m in atTop, IsCompact (s J m) ∧ (∀ t ∉ s J m, qp J m t = 0) ∧
      (∀ t z ξ, S.bandScale m t * japaneseBracket ξ < (n J - w J) / A → qp J m t z ξ = 0) ∧
      Measurable (fun x : ℝ × Space × Space ↦ qp J m x.1 x.2.1 x.2.2) ∧
      (∀ t z ξ, conj (qp J m t (-z) ξ) = qp J m t z ξ) ∧
      ∃ hq : ∀ t, WeylAmplitudeBounds (qp J m t) 0, ∀ t, (hq t).C₀ ≤ K ∧ (hq t).C₁ ≤ K)
    (htr : ∀ J, ∀ᶠ m in atTop,
      |graphJoinPhysicalRapidRow (S.metric (S.σ m)) (S.drift (S.σ m)) (S.v (S.σ m))
        (S.rapidPotential (S.σ m)) (S.k (S.σ m)) δ (qt J m)| ≤ Kop J * mass J m)
    (hmass : ∀ J, Tendsto (mass J) atTop (𝓝 0)) :
    ∃ C ≥ (0 : ℝ), Tendsto (fun J ↦ C / ((n J - w J) / A)) atTop (𝓝 0) ∧
      (∀ J, Tendsto (fun m ↦ Kop J * mass J m) atTop (𝓝 0)) ∧
      ∀ J, ∀ᶠ m in atTop, |S.bandRapidRow hn hα J w Q m (χ J m)| ≤
        C / ((n J - w J) / A) + Kop J * mass J m := by
  obtain ⟨C, hC, hest⟩ := S.exists_physicalRapidRow_plateau_budget hM hK hR hb hV hbM hp
  have hn' : Tendsto (fun J ↦ n J - 1) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1 : ℝ) hn
  have hdiv : Tendsto (fun J ↦ (n J - w J) / A) atTop atTop :=
    (tendsto_atTop_mono (fun J ↦ sub_le_sub_left (hw₁ J) (n J)) hn').atTop_div_const hA
  refine ⟨C, hC, tendsto_const_nhds.div_atTop hdiv,
    fun J ↦ by simpa only [mul_zero] using (hmass J).const_mul (Kop J), fun J ↦ ?_⟩
  filter_upwards [hsplit J, hint J, hplat J, htr J] with m hs hi hpl ht
  obtain ⟨hsc, hqs, hband, hqm, hqr, hq, hqK⟩ := hpl
  have hadd := graphJoinPhysicalRapidRow_add (S.metric (S.σ m)) (S.drift (S.σ m)) (S.v (S.σ m))
    (S.rapidPotential (S.σ m)) (S.k (S.σ m)) δ hi.1 hi.2
  have e : S.bandRapidRow hn hα J w Q m (χ J m) =
      graphJoinPhysicalRapidRow (S.metric (S.σ m)) (S.drift (S.σ m)) (S.v (S.σ m))
        (S.rapidPotential (S.σ m)) (S.k (S.σ m)) δ (qp J m + qt J m) := by
    rw [← hs]
    rfl
  rw [e, hadd]
  exact (abs_add_le _ _).trans (add_le_add (hest m (hN J) hsc hqs hband hqm hqr hq hqK) ht)

/-- (8.34) and (8.35): the double limit with the principal limit evaluated on a fixed comparison
pairing `W`. The band comparison pairing `V` (with the original band weights) enters the balance;
its distance to `W` is at most `e J + ρ J m` (the symbol comparison of (8.34), `e J → 0`, `ρ J m →
0`) and is charged to the replacement row together with the reciprocal row budget `d J + τ J m`.
Only `W` needs inner limits `ω J`, and only `ω` needs the outer limit `L`. -/
theorem eq_zero_of_bandActualBalance_of_comparison
    {χ : ℕ → ℕ → ℝ → ℝ} {V W rem r ρ τ : ℕ → ℕ → ℝ} {wlim c d e N : ℕ → ℝ} {D L : ℝ}
    (hW : ∀ J, Tendsto (W J) atTop (𝓝 (wlim J))) (hω : Tendsto wlim atTop (𝓝 L))
    (hbal : ∀ J, ∀ᶠ m in atTop,
      V J m + S.bandTransitionRow hn hα J w Q m (χ J m) +
        S.bandTopRow hn hα J w Q m (χ J m) +
        S.bandReplacementRow hn hα J w Q m (χ J m) (V J m) + rem J m = 0)
    (hcmp : ∀ J, ∀ᶠ m in atTop, |V J m - W J m| ≤ e J + ρ J m)
    (he : Tendsto e atTop (𝓝 0)) (hρ : ∀ J, Tendsto (ρ J) atTop (𝓝 0))
    (htrans : ∀ J, Tendsto (fun m ↦ S.bandTransitionRow hn hα J w Q m (χ J m)) atTop (𝓝 0))
    (hN : Tendsto N atTop atTop)
    (htop : ∀ J, ∀ᶠ m in atTop, |S.bandTopRow hn hα J w Q m (χ J m)| ≤ D / N m)
    (hc : Tendsto c atTop (𝓝 0)) (hr : ∀ J, Tendsto (r J) atTop (𝓝 0))
    (hprincipal : ∀ J, ∀ᶠ m in atTop,
      |S.bandPhysicalPrincipal hn hα J w Q m (χ J m) - V J m| ≤ c J + r J m)
    (hd : Tendsto d atTop (𝓝 0)) (hτ : ∀ J, Tendsto (τ J) atTop (𝓝 0))
    (hrapid : ∀ J, ∀ᶠ m in atTop, |S.bandRapidRow hn hα J w Q m (χ J m)| ≤ d J + τ J m)
    (hrem : ∀ J, Tendsto (rem J) atTop (𝓝 0)) : L = 0 := by
  refine eq_zero_of_logBand_balance (V := W)
    (repl := fun J m ↦ S.bandReplacementRow hn hα J w Q m (χ J m) (V J m) + (V J m - W J m))
    (c := fun J ↦ c J + d J + e J) (r := fun J m ↦ r J m + τ J m + ρ J m)
    hW hω ?_ htrans hN htop ?_ ?_ ?_ hrem
  · intro J
    filter_upwards [hbal J] with m h
    linarith only [h]
  · simpa only [add_zero] using (hc.add hd).add he
  · intro J
    simpa only [add_zero] using ((hr J).add (hτ J)).add (hρ J)
  · intro J
    filter_upwards [hprincipal J, hrapid J, hcmp J] with m h₁ h₂ h₃
    have h₀ : S.bandReplacementRow hn hα J w Q m (χ J m) (V J m) =
        (S.bandPhysicalPrincipal hn hα J w Q m (χ J m) - V J m) +
          S.bandRapidRow hn hα J w Q m (χ J m) := rfl
    have e₁ := abs_add_le (S.bandReplacementRow hn hα J w Q m (χ J m) (V J m)) (V J m - W J m)
    have e₂ := abs_add_le (S.bandPhysicalPrincipal hn hα J w Q m (χ J m) - V J m)
      (S.bandRapidRow hn hα J w Q m (χ J m))
    rw [← h₀] at e₂
    linarith only [e₁, e₂, h₁, h₂, h₃]

end GraphJoinFailureSequence
end NLW
