module

public import NLW.Acoustic.GraphJoinPlateauVanishing
public import NLW.Acoustic.LogFaceReciprocalBudget
public import NLW.Acoustic.PlateauPhysicalLogBalances

/-! # Polarized logarithmic transport on the plateau

We construct a common quantization slab for the extracted band tests and
localize the finite-face balance using the current of the two pushed-forward
sign measures.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff NNReal Topology

namespace NLW

local notation "Ray" => (Fin 11 → ℝ)
local notation "Carrier" o =>
  weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)
local notation "Op" =>
  Lp ℂ 2 (volume : Measure Space) →L[ℂ] Lp ℂ 2 (volume : Measure Space)

namespace GraphJoinFailureSequence

/-- In Section 8.9, one family of time cutoffs kills the slab derivative for every carrier test and
lower band index. The actual band test and its time derivative have the required quantization on
every sufficiently late member of the extraction. -/
theorem exists_common_plateau_band_quantization
    {δ h₀ c₀ c₁ a outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
    {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
    {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
    (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer ho rate L₁ L₂ Bcomp F g)
    (hδ : 0 ≤ δ) {n : ℕ → ℝ} (hn : Tendsto n atTop atTop)
    {α : ℝ} (hα : 0 < α) {w : ℕ → ℝ} (hw : ∀ j, 0 < w j)
    (hb : ∀ m i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j))
    {κ : ℝ} (hκ : 0 < κ)
    (hell : ∀ m t y (z : Fin 3 → ℝ),
      κ * ‖z‖ ^ 2 ≤ ∑ i, ∑ j, S.bandMetric m t y i j * (z i * z j)) :
    ∃ χ : ℕ → ℝ → ℝ,
      (∀ m, ContDiff ℝ ∞ (χ m) ∧ HasCompactSupport (χ m) ∧
        tsupport (χ m) ⊆ Ioi (0 : ℝ) ∧ range (χ m) ⊆ Icc (0 : ℝ) 1 ∧
        ∀ t ∈ S.bandTimeSupport m, χ m =ᶠ[𝓝 t] 1) ∧
      (∀ J Q m, S.bandPair m (S.bandSlabAmplitude hn hα J w Q m (χ m)) = 0) ∧
      ∀ᶠ m in atTop, ∀ J, (∀ j ≥ J, w j ≤ 1) →
        (∀ j ≥ J, n (j + 1) ≤ 2 * n j) →
        ∀ Q : WeylTestAmbient → ℝ, ContDiff ℝ ∞ Q → HasCompactSupport Q →
        ∀ s : Set ℝ, tsupport (χ m) ⊆ s →
        let q := S.bandAmplitude hn hα J w Q m (χ m)
        let qt := S.bandDerivativeAmplitude hn hα J w Q m (χ m)
        (∃ A : ℝ → Op, ContDiff ℝ 1 A ∧ tsupport A ⊆ s ∧
          (∀ t u, A t u =ᵐ[volume] weylFourierOp highSignedShiftMeasure (q t) u) ∧
          (∀ t u, deriv A t u =ᵐ[volume] weylFourierOp highSignedShiftMeasure (qt t) u) ∧
          (∀ t ∉ s, q t = 0 ∧ qt t = 0)) ∧
        (Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2) ∧
          Measurable (fun p : ℝ × Space × Space ↦ qt p.1 p.2.1 p.2.2)) ∧
        (∃ M : Space → ℝ, Integrable M highSignedShiftMeasure ∧
          ∀ t z ξ, ‖q t z ξ‖ ≤ M z ∧ ‖qt t z ξ‖ ≤ M z) ∧
        (∀ t z ξ, conj (q t (-z) ξ) = q t z ξ) := by
  obtain ⟨χ, hχ, hslab⟩ := S.exists_common_band_slab_cutoffs hn hα w
  refine ⟨χ, hχ, hslab, ?_⟩
  have hk : Tendsto (S.k ∘ S.σ) atTop (𝓝 0) :=
    S.tendsto_k.comp S.strictMono.tendsto_atTop
  filter_upwards [hk.eventually_lt_const (zero_lt_one : (0 : ℝ) < 1)] with m hm
  intro J hw₁ hgap Q hQ hQc s hs
  have hH (t : ℝ) (ht : t ∈ tsupport (χ m)) : S.bandScale m t < 1 :=
    ((carrierScale_mem_Icc (S.k_pos (S.σ m)).le hδ
      (show 0 ≤ t from ((hχ m).2.2.1 ht).le)).2).trans_lt hm
  exact S.bandActualBalance_quantization hn hα J m hs hQ hQc
    (hχ m).1 (hχ m).2.1 hH hw hw₁ hgap (hb m) hκ (hell m)

end GraphJoinFailureSequence

/-- In step 1 of the proof of Proposition 8.1, the trace and signed current balance on a physical
interval gives stationarity after cutoff at two gaps. The control is constructed from the sign
measures before the cutoff, so the same construction applies to either extraction. -/
theorem exists_plateau_finite_stationary_of_signed_current_balance
    {outer δ c : ℝ} (p m : Measure (Carrier outer)) [IsFiniteMeasure p] [IsFiniteMeasure m]
    (k mom : TorusRayPhase Space → ℝ) (Ω : ℝ × ℝ)
    {a lo hi d : ℝ} (ha : 0 < a) (hal : a < lo) (hhd : hi < d)
    (hA : Continuous (fun z : Ray × ℝ ↦ logFaceRayField k mom Ω δ c z.1 z.2)) :
    let D := graphJoinFiniteLogFace outer
    let e (x : Carrier outer) := graphJoinRayCoordinates graphJoinCompactMagnitude x.val
    let ν := Measure.map e ((p + m).restrict D)
    let P := Measure.map e (p.restrict D)
    let M := Measure.map e (m.restrict D)
    let L (f : Ray → ℝ) (v : ℝ) (x : Ray) :=
      fderiv ℝ f x (logFaceRayField k mom Ω δ c x v).1 +
        (logFaceRayField k mom Ω δ c x v).2 * f x
    (∀ᵐ x ∂ν, x 10 ∉ Icc a lo ∪ Icc hi d) →
    (∀ f : Ray → ℝ, ContDiff ℝ ∞ f → (∀ x, x 10 ∉ Icc a d → f x = 0) →
      let G := fun x ↦ L f 1 x - L f 0 x
      Integrable (L f 0) ν ∧ Integrable G ν ∧
        (∫ x, L f 0 x ∂ν) + ((∫ x, G x ∂P) - (∫ x, G x ∂M)) = 0) →
    ∃ (u : Ray → ℝ) (ψ : ℝ → ℝ≥0),
      Measurable u ∧ (∀ x, |u x| ≤ 1) ∧ Measurable ψ ∧ (∀ t, ψ t ≤ 1) ∧
        (∀ t, t / (1 - t) ∈ Icc lo hi → ψ t = 1) ∧
        let νψ := logFaceRescaledMeasure (p + m) D e (fun x ↦ ψ x.val.2.2.2.1)
        (∀ᵐ x ∂νψ, a ≤ x 10 ∧ |u x| ≤ 1) ∧
          ∀ f : Ray → ℝ, ContDiff ℝ ∞ f →
            ∫ x, L f (u x) x ∂νψ = 0 := by
  intro D e ν P M L hgap hbalance
  have he : Measurable e :=
    (measurable_graphJoinRayCoordinates measurable_graphJoinCompactMagnitude).comp
      measurable_subtypeVal
  have hsum : ν = P + M := by
    dsimp only [ν, P, M]
    rw [Measure.restrict_add, Measure.map_add _ _ he]
  have hP : IsFiniteMeasure P := by
    dsimp only [P]
    infer_instance
  have hM : IsFiniteMeasure M := by
    dsimp only [M]
    infer_instance
  obtain ⟨u, hum, hub, hcurrent⟩ := exists_graph_join_signed_current_control P M
  have hweak (f : Ray → ℝ) (hf : ContDiff ℝ ∞ f)
      (hs : ∀ x, x 10 ∉ Icc a d → f x = 0) : ∫ x, L f (u x) x ∂ν = 0 := by
    let G := fun x ↦ L f 1 x - L f 0 x
    obtain ⟨hfree, hG, hbal⟩ := hbalance f hf hs
    have hGν : Integrable G ν := hG
    have huG : Integrable (fun x ↦ u x * G x) ν :=
      hGν.bdd_mul hum.aestronglyMeasurable
        (.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hub x)
    have hc := hcurrent G (hsum ▸ hGν)
    rw [← hsum] at hc
    have hread (x : Ray) : L f (u x) x = L f 0 x + u x * G x := by
      let A := logFaceRayField k mom Ω δ c x
      have h := A.apply_lineMap (0 : ℝ) 1 (u x)
      rw [AffineMap.lineMap_apply_ring, mul_zero, zero_add, mul_one,
        AffineMap.lineMap_apply_module] at h
      change fderiv ℝ f x (A (u x)).1 + (A (u x)).2 * f x =
        fderiv ℝ f x (A 0).1 + (A 0).2 * f x +
          u x * ((fderiv ℝ f x (A 1).1 + (A 1).2 * f x) -
            (fderiv ℝ f x (A 0).1 + (A 0).2 * f x))
      simp only [h, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        map_add, map_smul, smul_eq_mul]
      ring
    simp_rw [hread]
    rw [integral_add hfree huG, ← hc]
    exact hbal
  obtain ⟨ψ, hψ, hψ₁, hψone, hmag, hstat⟩ :=
    exists_graphJoin_finiteLogFace_stationary_cutoff_of_gap_balance
      (p + m) k mom Ω ha hal hhd hum hA hgap hweak
  exact ⟨u, ψ, hum, hub, hψ, hψ₁, hψone, hmag.mono fun x hx ↦ ⟨hx, hub x⟩, hstat⟩

end NLW
