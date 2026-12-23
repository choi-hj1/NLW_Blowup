module

public import NLW.Acoustic.ShiftedOrderSolves

/-! # Periodic descent and actual coefficient array for shifted order solves

Theorem 3(i). Continues `NLW.Acoustic.ShiftedOrderSolves` by constructing the order-indexed periodic
coefficient array on `OuterTorus × Space` from the extended actual array of a periodic base graph, a
spatial cutoff equal to one on the physical ball, and a periodic reference array, and by restating
`graphJoinShiftedSolves_of_orderIndexedSolvers` with the array-agreement hypothesis `hactual`
discharged.
-/

public section

open Filter Function MeasureTheory Metric Set TemperedDistribution LineDeriv
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology SchwartzMap LineDeriv

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "ST" => ℝ × Space
local notation "Outer" => Angles × ℝ × Space
local notation "Index" => Option (Fin 3)
local notation "Order" => {n : ℕ // 3 ≤ n ∧ n ≤ 200}
local notation "Coord" => EuclideanSpace ℝ (Fin 5)

private lemma periodic_add_zsmul {β : Type*} {f : ℝ → β} (hf : ∀ x : ℝ, f (x + 1) = f x) :
    ∀ (k : ℤ) (x : ℝ), f (x + (k : ℝ)) = f x := by
  intro k x
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [← add_assoc, hf]
    simpa using ih
  | pred n ih =>
    have hstep := hf (x + ((-(n : ℤ) - 1 : ℤ) : ℝ))
    have heq : x + ((-(n : ℤ) - 1 : ℤ) : ℝ) + 1 = x + ((-(n : ℤ) : ℤ) : ℝ) := by
      push_cast
      ring
    rw [heq] at hstep
    exact hstep.symm.trans ih

private noncomputable def descendUnitCircle {β : Type*} (f : ℝ → β) : UnitAddCircle → β :=
  fun θ ↦ f (Classical.choose (Quotient.exists_rep θ))

private lemma descendUnitCircle_coe {β : Type*} {f : ℝ → β}
    (hf : ∀ x : ℝ, f (x + 1) = f x) (x : ℝ) :
    descendUnitCircle f (x : UnitAddCircle) = f x := by
  dsimp only [descendUnitCircle]
  set y : ℝ := Classical.choose (Quotient.exists_rep (x : UnitAddCircle))
  have hy : (y : UnitAddCircle) = (x : UnitAddCircle) :=
    Classical.choose_spec (Quotient.exists_rep (x : UnitAddCircle))
  have hsub : (((y - x : ℝ)) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, hy, sub_self]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ)) (x := y - x)).mp hsub
  have hyx : y = x + (k : ℝ) := by
    have hk' : (k : ℝ) = y - x := by simpa [zsmul_eq_mul] using hk
    linarith
  rw [hyx]
  exact periodic_add_zsmul hf k x

private noncomputable def descendOuterTorus {β : Type*} (f : Angles → β) : OuterTorus → β :=
  fun θ ↦ descendUnitCircle (fun t₁ ↦ descendUnitCircle (fun t₂ ↦ f (t₁, t₂)) θ.2) θ.1

private lemma descendOuterTorus_coe {β : Type*} {f : Angles → β}
    (hf₁ : ∀ t : Angles, f (t + (1, 0)) = f t)
    (hf₂ : ∀ t : Angles, f (t + (0, 1)) = f t) (t : Angles) :
    descendOuterTorus f ((t.1 : UnitAddCircle), (t.2 : UnitAddCircle)) = f t := by
  have hper₁ : ∀ t₁ : ℝ,
      descendUnitCircle (fun t₂ ↦ f (t₁, t₂)) (t.2 : UnitAddCircle) =
        descendUnitCircle (fun t₂ ↦ f (t₁ + 1, t₂)) (t.2 : UnitAddCircle) := by
    intro t₁
    rw [descendUnitCircle_coe (fun s ↦ by simpa using hf₂ (t₁, s)) t.2,
      descendUnitCircle_coe (fun s ↦ by simpa using hf₂ (t₁ + 1, s)) t.2]
    exact (by simpa using hf₁ (t₁, t.2) : f (t₁ + 1, t.2) = f (t₁, t.2)).symm
  dsimp only [descendOuterTorus]
  rw [descendUnitCircle_coe (fun t₁ ↦ (hper₁ t₁).symm) t.1,
    descendUnitCircle_coe (fun s ↦ by simpa using hf₂ (t.1, s)) t.2]

/-- Rescaled descent of a `(L₁, 0)`- and `(0, L₂)`-periodic function on the slow
cover to `OuterTorus × Space`, recovering its values on the scaled angle cover. -/
noncomputable def shiftedOrderPeriodicArray (L₁ L₂ : ℝ)
    (c : Order → Option Index → Option Index → Slow → ℝ) :
    Order → Option Index → Option Index → (OuterTorus × Space) → ℝ :=
  fun n i j p ↦ descendOuterTorus (fun t ↦ c n i j ((L₁ * t.1, L₂ * t.2), p.2)) p.1

/-- Theorem 3(i). The extended actual coefficient array of a `(L₁, 0)`- and `(0, L₂)`-periodic base
graph, blended with a periodic reference array by a spatial cutoff equal to `1` on `ball 0 ρ`,
descends to an order-indexed array on `OuterTorus × Space` that agrees with
`shiftedActualCoefficient` on `univ ×ˢ ball 0 ρ`. -/
theorem exists_orderIndexed_actualExtendedArray
    {L₁ L₂ α δ ρ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (rate : Angles) (e : OrthonormalBasis (Fin 3) ℝ Space)
    (g₀ : Slow → ℝ)
    (hg₁ : ∀ q : Slow, g₀ (q.1 + (L₁, 0), q.2) = g₀ q)
    (hg₂ : ∀ q : Slow, g₀ (q.1 + (0, L₂), q.2) = g₀ q)
    (χ : Space → ℝ) (hχ : ∀ x ∈ ball (0 : Space) ρ, χ x = 1)
    (A₀ : Option Index → Option Index → Slow → ℝ)
    (hA₁ : ∀ i j (q : Slow), A₀ i j (q.1 + (L₁, 0), q.2) = A₀ i j q)
    (hA₂ : ∀ i j (q : Slow), A₀ i j (q.1 + (0, L₂), q.2) = A₀ i j q) :
    ∃ a : Order → Option Index → Option Index → (OuterTorus × Space) → ℝ,
      ∀ n i j z, z ∈ (univ : Set Angles) ×ˢ ball (0 : Space) ρ →
        a n i j (periodicEnergyCover ((z.1.1 / L₁, z.1.2 / L₂), z.2)) =
          shiftedActualCoefficient α δ (((n.val - 1 : ℕ) : ℝ) * δ) e rate g₀ i j z := by
  let c : Order → Option Index → Option Index → Slow → ℝ :=
    fun n i j z ↦ shiftedActualExtendedCoefficient χ A₀ α δ (((n.val - 1 : ℕ) : ℝ) * δ)
      e rate g₀ i j z
  refine ⟨shiftedOrderPeriodicArray L₁ L₂ c, ?_⟩
  intro n i j z hz
  have hc₁ : ∀ q : Slow, c n i j (q.1 + (L₁, 0), q.2) = c n i j q :=
    shiftedActualExtendedCoefficient_add_angle χ α δ (((n.val - 1 : ℕ) : ℝ) * δ) e hg₁ hA₁ i j
  have hc₂ : ∀ q : Slow, c n i j (q.1 + (0, L₂), q.2) = c n i j q :=
    shiftedActualExtendedCoefficient_add_angle χ α δ (((n.val - 1 : ℕ) : ℝ) * δ) e hg₂ hA₂ i j
  have hf₁ : ∀ t : Angles,
      c n i j ((L₁ * (t + (1, 0)).1, L₂ * (t + (1, 0)).2), z.2) =
        c n i j ((L₁ * t.1, L₂ * t.2), z.2) := by
    intro t
    have heq : (L₁ * (t + (1, 0)).1, L₂ * (t + (1, 0)).2) =
        (L₁ * t.1, L₂ * t.2) + (L₁, 0) := by
      ext <;> simp [mul_add]
    rw [heq]
    exact hc₁ ((L₁ * t.1, L₂ * t.2), z.2)
  have hf₂ : ∀ t : Angles,
      c n i j ((L₁ * (t + (0, 1)).1, L₂ * (t + (0, 1)).2), z.2) =
        c n i j ((L₁ * t.1, L₂ * t.2), z.2) := by
    intro t
    have heq : (L₁ * (t + (0, 1)).1, L₂ * (t + (0, 1)).2) =
        (L₁ * t.1, L₂ * t.2) + (0, L₂) := by
      ext <;> simp [mul_add]
    rw [heq]
    exact hc₂ ((L₁ * t.1, L₂ * t.2), z.2)
  have hval : shiftedOrderPeriodicArray L₁ L₂ c n i j
      (periodicEnergyCover ((z.1.1 / L₁, z.1.2 / L₂), z.2)) =
      c n i j ((L₁ * (z.1.1 / L₁), L₂ * (z.1.2 / L₂)), z.2) := by
    change descendOuterTorus (fun t ↦ c n i j ((L₁ * t.1, L₂ * t.2), z.2))
      (((z.1.1 / L₁ : ℝ) : UnitAddCircle), ((z.1.2 / L₂ : ℝ) : UnitAddCircle)) = _
    exact descendOuterTorus_coe hf₁ hf₂ (z.1.1 / L₁, z.1.2 / L₂)
  rw [hval, mul_div_cancel₀ _ hL₁.ne', mul_div_cancel₀ _ hL₂.ne']
  exact shiftedActualExtendedCoefficient_of_cutoff_eq_one A₀ α δ
    (((n.val - 1 : ℕ) : ℝ) * δ) e rate g₀ i j (hχ z.2 hz.2)

/-- Theorem 3(i). Restatement of `graphJoinShiftedSolves_of_orderIndexedSolvers` with the
coefficient-array agreement hypothesis `hactual` discharged by
`exists_orderIndexed_actualExtendedArray` for a periodic base graph `g₀`, spatial cutoff `χ = 1` on
`ball 0 ρ`, and periodic reference array `A₀`. -/
theorem graphJoinShiftedSolves_of_actualExtendedArray
    {p : ℕ} (hpOdd : Odd p) (hp : conditionalBlowupThreshold ≤ p)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (ε : ℝ) (hε : ε ∈ Ioo 0 ε₀)
    {L₁ L₂ R R' R₀ δ L r₁ r r₂ ρ : ℝ} (rate Ω : Angles)
    (base g₀ : Slow → ℝ) (H d : ℝ → ℝ) (e : OrthonormalBasis (Fin 3) ℝ Space)
    {J : Set ℝ} (hJ : IsOpen J)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hR : 0 < R) (hRR' : R < R')
    (hL : 0 < L) (hLam : (2 / ((p : ℝ) - 1)) * L < 1)
    (hr : 0 < r) (hrUnit : r < 1) (hr₁ : 0 ≤ r₁) (h₁ : r₁ < r) (h₂ : r < r₂)
    (hρ : r / Real.sqrt (1 - r ^ 2) < ρ)
    (hg₁ : ∀ q : Slow, g₀ (q.1 + (L₁, 0), q.2) = g₀ q)
    (hg₂ : ∀ q : Slow, g₀ (q.1 + (0, L₂), q.2) = g₀ q)
    (χ : Space → ℝ) (hχ : ∀ x ∈ ball (0 : Space) ρ, χ x = 1)
    (A₀ : Option Index → Option Index → Slow → ℝ)
    (hA₁ : ∀ i j (q : Slow), A₀ i j (q.1 + (L₁, 0), q.2) = A₀ i j q)
    (hA₂ : ∀ i j (q : Slow), A₀ i j (q.1 + (0, L₂), q.2) = A₀ i j q)
    (src : Order → (Slow → ℝ) → Lp ℝ 2 (periodicEnergyMeasure R₀))
    (q : Order → (Slow → ℝ) → Slow → ℝ) :
    let α : ℝ := 2 / ((p : ℝ) - 1)
    let γ := fun n : Order ↦ ((n.val - 1 : ℕ) : ℝ) * δ
    let m := fun n : Order ↦ trialPhaseBallOrder (n.val - 1)
    let g : Angles → ST → ℝ := fun η ↦ graphTrialBallSlowSlice rate η g₀
    let dirs := shiftedPeriodicEnergyDirection (rate.1 / L₁, rate.2 / L₂) e
    let W : Set Slow := univ ×ˢ ball (0 : Space) ρ
    let U := conditionalBlowupSlowEquiv ⁻¹' W
    let cover := fun z : Slow ↦ periodicEnergyCover ((z.1.1 / L₁, z.1.2 / L₂), z.2)
    let periods : Set Slow := (fun t : Angles ↦ (t, (0 : Space))) '' {(L₁, 0), (0, L₂)}
    let a : Order → Option Index → Option Index → (OuterTorus × Space) → ℝ :=
      shiftedOrderPeriodicArray L₁ L₂ (fun n i j z ↦
        shiftedActualExtendedCoefficient χ A₀ α δ (γ n) e rate g₀ i j z)
    ∀ (ha : ∀ n i j, MemLp (a n i j) ∞ (periodicEnergyMeasure R₀)),
    let A : Order → PeriodicEnergyCoefficients Index R₀ :=
      fun n i j ↦ (ha n i j).toLp (a n i j)
    ∀ (G : Order → Lp ℝ 2 (periodicEnergyMeasure R₀) →L[ℝ]
        (periodicDirichletEnergy dirs R₀ : Type _))
      (_hG : ∀ n s v, periodicEnergyForm dirs R₀ (A n) (G n s) v =
        periodicEnergySourceTest dirs R₀ s v)
      (_hbase : ∀ η y, ‖y‖ ≤ r →
        graphTrialBallSlowSlice rate η base =ᶠ[𝓝 (0, y)] interiorSimilarityGraph (g η))
      (_hg : ∀ (η : Angles) (y : Space), ‖y‖ ≤ r →
        ContDiffAt ℝ 2 (g η) (0, similarityToHyperboloid y))
      (_hw : ∀ η y, ‖y‖ ≤ r →
        0 < seedSlope (acousticInteriorCartesianFirst e (g η) (0, similarityToHyperboloid y)))
      (_hW : ∀ η y, ‖y‖ ≤ r →
        0 < seedSpacelike (acousticInteriorCartesianFirst e (g η) (0, similarityToHyperboloid y)))
      (_hzero : ∀ η y, ‖y‖ < r → y ≠ 0 →
        graphTrialAcoustic α δ (fun t : ST × ℝ ↦ interiorSimilarityGraph (g η) t.1) ((0, y), 0) = 0)
      (_hfirst : ContinuousOn (shiftedInteriorChartGraphFirst e g) W)
      (_hsecond : ContinuousOn (shiftedInteriorChartGraphSecond e g) W)
      (_htensor : ContDiffOn ℝ 1 (fun z ↦ seedTensor α (shiftedInteriorChartGraphFirst e g z)) W)
      (_hspacelike : ∀ z ∈ W, seedSpacelike (shiftedInteriorChartGraphFirst e g z) ≠ 0)
      (_hslope : ∀ z ∈ W, seedSlope (shiftedInteriorChartGraphFirst e g z) ≠ 0)
      (_hq : ∀ n b B, 0 ≤ B → TrialSlowJets periods (trialWaveBallOrder n.val) b B →
        ContinuousOn (q n b) W ∧ ∀ η y, ‖y‖ ≤ r →
          q n b (η, similarityToHyperboloid y) = shiftedInteriorSourceWeight e (g η) y * b (η, y))
      (_hwords : ∀ n b B, 0 ≤ B → TrialSlowJets periods (trialWaveBallOrder n.val) b B →
        ∀ x ∈ U, ∃ (V : Set Coord) (v : Lp ℂ 2 volume)
          (basis : OrthonormalBasis (Fin 5) ℝ Coord)
          (D : Option (Fin 4) → Coord) (idx : Fin 5 → Option (Fin 4)),
          IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
          v =ᵐ[volume.restrict V] (fun y ↦
            (((G n (src n b)).val none) (cover (conditionalBlowupSlowEquiv y)) : ℂ)) ∧
          (∀ j, basis j = D (idx j)) ∧
          ∀ w, w.length ≤ m n + 4 →
            MemSobolev 0 2 (shiftedWeakWord D w (v : 𝓢'(Coord, ℂ))))
      (_hlocalize : ∀ (n : Order) (b : Slow → ℝ) (B : ℝ), 0 ≤ B →
        TrialSlowJets periods (trialWaveBallOrder n.val) b B →
        ∀ (u : periodicDirichletEnergy dirs R₀) (f : Slow → ℝ),
          ContDiffOn ℝ 2 f W →
          (f ∘ conditionalBlowupSlowEquiv) =ᵐ[volume.restrict U]
            (fun x ↦ (u.val none) (cover (conditionalBlowupSlowEquiv x))) →
          ∀ φ : Slow → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ W →
            ∃ v : periodicDirichletEnergy dirs R₀,
              (∫ z, shiftedInteriorWeakIntegrand α δ (γ n) rate e g f (q n b) φ z) =
                periodicEnergyForm dirs R₀ (A n) u v - periodicEnergySourceTest dirs R₀ (src n b) v)
      (_hHd : ∀ (n : Order) (z : Slow), r < ‖z.2‖ → ‖z.2‖ < R' →
        let t := shiftedCartesianNullChart α L z
        t.2.1 ∈ J ∧ ContDiffAt ℝ (m n) H t.2.1 ∧ ContDiffAt ℝ (m n) d t.2.1 ∧ d t.2.1 ≠ 0)
      (_hcontinue : ∀ n b B, 0 ≤ B → TrialSlowJets periods (trialWaveBallOrder n.val) b B →
        ∀ f : Slow → ℝ, ContDiffOn ℝ (m n) f W →
          Periodic f ((L₁, 0), 0) → Periodic f ((0, L₂), 0) →
          (f ∘ conditionalBlowupSlowEquiv) =ᵐ[volume.restrict U]
            (fun x ↦ ((G n (src n b)).val none) (cover (conditionalBlowupSlowEquiv x))) →
          ∃ F : Outer → ℝ,
            ContDiffOn ℝ (m n) F (univ ×ˢ (J ×ˢ sphere (0 : Space) 1)) ∧
            Periodic F ((L₁, 0), 0) ∧ Periodic F ((0, L₂), 0) ∧
            (∀ z : Slow, ‖z.2‖ ∈ Ioo r₁ r₂ →
              let t := shiftedCartesianNullChart α L z
              let t' : Outer := (t.1 + (H t.2.1 / ε) • Ω, t.2)
              d t.2.1 ≠ 0 ∧ F t' = d t'.2.1 * shiftedInteriorCartesian f
                (acousticTrialOuterPhysicalPoint α L ε Ω H id id t')) ∧
            ∀ η y, y ∈ closedBall (0 : Space) R → r < ‖y‖ →
              graphTrialShiftedPhaseLinearization α δ (γ n) (graphTrialBallSlowSlice rate η base)
                (graphTrialBallSlowSlice rate η (shiftedOuterCartesian α L ε Ω H d F))
                (0, y) = b (η, y)),
      GraphJoinShiftedSolves p rate L₁ L₂ δ R base := by
  intro α γ m g dirs W U cover periods a ha A G hG hbase hg hw hW hzero
    hfirst hsecond htensor hspacelike hslope hq hwords hlocalize hHd hcontinue
  have hactual : ∀ n i j z, z ∈ W →
      a n i j (cover z) = shiftedActualCoefficient α δ (γ n) e rate g₀ i j z := by
    intro n i j z hz
    have hc₁ : ∀ q : Slow, shiftedActualExtendedCoefficient χ A₀ α δ (γ n) e rate g₀ i j
        (q.1 + (L₁, 0), q.2) = shiftedActualExtendedCoefficient χ A₀ α δ (γ n) e rate g₀ i j q :=
      shiftedActualExtendedCoefficient_add_angle χ α δ (γ n) e hg₁ hA₁ i j
    have hc₂ : ∀ q : Slow, shiftedActualExtendedCoefficient χ A₀ α δ (γ n) e rate g₀ i j
        (q.1 + (0, L₂), q.2) = shiftedActualExtendedCoefficient χ A₀ α δ (γ n) e rate g₀ i j q :=
      shiftedActualExtendedCoefficient_add_angle χ α δ (γ n) e hg₂ hA₂ i j
    have hf₁ : ∀ t : Angles,
        shiftedActualExtendedCoefficient χ A₀ α δ (γ n) e rate g₀ i j
          ((L₁ * (t + (1, 0)).1, L₂ * (t + (1, 0)).2), z.2) =
        shiftedActualExtendedCoefficient χ A₀ α δ (γ n) e rate g₀ i j
          ((L₁ * t.1, L₂ * t.2), z.2) := by
      intro t
      have heq : (L₁ * (t + (1, 0)).1, L₂ * (t + (1, 0)).2) =
          (L₁ * t.1, L₂ * t.2) + (L₁, 0) := by
        ext <;> simp [mul_add]
      rw [heq]
      exact hc₁ ((L₁ * t.1, L₂ * t.2), z.2)
    have hf₂ : ∀ t : Angles,
        shiftedActualExtendedCoefficient χ A₀ α δ (γ n) e rate g₀ i j
          ((L₁ * (t + (0, 1)).1, L₂ * (t + (0, 1)).2), z.2) =
        shiftedActualExtendedCoefficient χ A₀ α δ (γ n) e rate g₀ i j
          ((L₁ * t.1, L₂ * t.2), z.2) := by
      intro t
      have heq : (L₁ * (t + (0, 1)).1, L₂ * (t + (0, 1)).2) =
          (L₁ * t.1, L₂ * t.2) + (0, L₂) := by
        ext <;> simp [mul_add]
      rw [heq]
      exact hc₂ ((L₁ * t.1, L₂ * t.2), z.2)
    have hval : a n i j (cover z) =
        shiftedActualExtendedCoefficient χ A₀ α δ (γ n) e rate g₀ i j
          ((L₁ * (z.1.1 / L₁), L₂ * (z.1.2 / L₂)), z.2) := by
      change descendOuterTorus
        (fun t ↦ shiftedActualExtendedCoefficient χ A₀ α δ (γ n) e rate g₀ i j
          ((L₁ * t.1, L₂ * t.2), z.2))
        (((z.1.1 / L₁ : ℝ) : UnitAddCircle), ((z.1.2 / L₂ : ℝ) : UnitAddCircle)) = _
      exact descendOuterTorus_coe hf₁ hf₂ (z.1.1 / L₁, z.1.2 / L₂)
    rw [hval, mul_div_cancel₀ _ hL₁.ne', mul_div_cancel₀ _ hL₂.ne']
    exact shiftedActualExtendedCoefficient_of_cutoff_eq_one A₀ α δ (γ n) e rate g₀ i j
      (hχ z.2 hz.2)
  exact graphJoinShiftedSolves_of_orderIndexedSolvers hpOdd hp hε₀ ε hε rate Ω base g₀ H d e
    hJ hL₁ hL₂ hR hRR' hL hLam hr hrUnit hr₁ h₁ h₂ hρ a ha src q G hG hactual
    hbase hg hw hW hzero hfirst hsecond htensor hspacelike hslope hq hwords
    (fun n b B hB hb _ ↦ hlocalize n b B hB hb) hHd hcontinue

end NLW
