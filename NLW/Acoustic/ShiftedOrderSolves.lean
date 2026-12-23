module

public import NLW.Acoustic.ShiftedActualCoefficients
public import NLW.Acoustic.ShiftedActualSolver
public import NLW.Acoustic.ShiftedTangentialOrders
public import NLW.Acoustic.ShiftedAxisInduction
public import NLW.Acoustic.ShiftedWeakToClassical
public import NLW.Acoustic.ShiftedSolvesFromPaired

/-! # Order-indexed shifted acoustic solves

Theorem 3(i). The order fixes the shift and hence the periodic form. The weak solver for that form
is used for the entire source problem at that order, including the interior readback and the matched
continuation.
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

section Transfer

variable {I : Type*} [Fintype I] (dirs : I → Slow) (R₀ : ℝ)
variable {R a b S ε : ℝ} {J Q ι : Type*} {l : Filter ι} [l.NeBot]
variable {ρb : C(BallForcingDomain R, ℝ)} {ρx : C(UnitSphere, ℝ)}

local notation "V" => (periodicDirichletEnergy dirs R₀ : Type _)
local notation "Core" => periodicDirichletCore R₀
local notation "S₂" => Lp ℝ 2 (periodicEnergyMeasure R₀)
local notation "Src" => JoinedL2Source R a b S ρb ρx
local notation "E" => JoinedPhysicalModalL2 R a b S
local notation "Hx" => JoinedPhysicalShellScalarL2 a b S

/-- Theorem 3(i). Apply the transfer of (5.40) for the joined problem to each order's form and
select its periodic solver. -/
theorem exists_orderIndexed_periodicEnergySolvers_of_joinedBasicB
    (hab : a < b)
    (test : Order → J → E →L[ℝ] ℝ)
    (lhs : Order → Q → E →L[ℝ] ℝ) (rhs : Order → Q → Src →L[ℝ] ℝ)
    (G : ∀ n, Src →L[ℝ] joinedDirichletEnergy (test n) (joinedPhysicalModalTrace hab))
    (hG : ∀ n f q, lhs n q (G n f : E) = rhs n q f)
    (L₀ : Order → Core → E →L[ℝ] ℝ) (F₀ : Order → Core → Src →L[ℝ] ℝ)
    (combine : Order → Core → ℕ → Q →₀ ℝ)
    (hL : ∀ n v u, Tendsto (fun j ↦ (combine n v j).sum fun q c ↦ c * lhs n q u)
      atTop (𝓝 (L₀ n v u)))
    (hF : ∀ n v f, Tendsto (fun j ↦ (combine n v j).sum fun q c ↦ c * rhs n q f)
      atTop (𝓝 (F₀ n v f)))
    (B : Order → ι → E →L[ℝ] Src) (hcompact : ∀ n i, IsCompactOperator (B n i))
    (Dsrc : Order → Set Src) (hDsrc : ∀ n, Dense (Dsrc n))
    (k Cb s ρ σ : Order → ℝ) (hε : 0 < ε) (hk : ∀ n, 0 ≤ k n)
    (hs : ∀ n, 0 ≤ s n) (hρ : ∀ n, 0 ≤ ρ n) (hσ : ∀ n, 0 ≤ σ n)
    (hbasicB : ∀ n i g, g ∈ Dsrc n → ∃ (U hx : Hx) (E₀ Sb : ℝ),
      ‖(G n g : E)‖ ≤ ρ n * ‖U‖ ∧
      ε * ‖U‖ ^ 2 ≤ E₀ ∧
      ‖hx‖ ≤ σ n * ‖g + B n i (G n g)‖ ∧
      Cb n * Sb ≤ s n * ‖hx‖ ∧
      ε * ((Real.sqrt ε)⁻¹ * Real.sqrt E₀) ≤ (k n * ‖hx‖ + Cb n * Sb) / (1 / 32))
    (Pdiv : Order → ι → Core → E →L[ℝ] ℝ)
    (Pdiv₀ Prest : Order → Core → E →L[ℝ] ℝ)
    (hdiv : ∀ n v, Tendsto (fun i ↦ Pdiv n i v) l (𝓝 (Pdiv₀ n v)))
    (Adj : Order → ι → E →L[ℝ] E) (w : Order → Core → E)
    (hAdj : ∀ n i v, (F₀ n v).comp (B n i) - Pdiv n i v = innerSL ℝ (Adj n i (w n v)))
    (hPrest : ∀ n v, Prest n v = innerSL ℝ (w n v))
    (C : Order → ℝ) (hAdjC : ∀ n i, ‖Adj n i‖ ≤ C n)
    (D : Order → Set E) (hD : ∀ n, Dense (D n))
    (hconv : ∀ n u, u ∈ D n → Tendsto (fun i ↦ Adj n i u) l (𝓝 u))
    (T : ∀ n, joinedDirichletEnergy (test n) (joinedPhysicalModalTrace hab) →L[ℝ] V)
    (embed : Order → V →L[ℝ] E) (hread : ∀ n u, embed n (T n u) = u.val)
    (F : Order → S₂ →L[ℝ] Src) (A : Order → PeriodicEnergyCoefficients I R₀)
    (hA : ∀ n (p v : Core),
      (L₀ n v + (Prest n v + Pdiv₀ n v)) (embed n (periodicDirichletCoreInclusion dirs R₀ p)) =
        periodicEnergyForm dirs R₀ (A n) (periodicDirichletCoreInclusion dirs R₀ p)
          (periodicDirichletCoreInclusion dirs R₀ v))
    (hsource : ∀ n f v, F₀ n v (F n f) =
      periodicEnergySourceTest dirs R₀ f (periodicDirichletCoreInclusion dirs R₀ v)) :
    ∃ H : Order → S₂ →L[ℝ] V,
      ∀ n f v, periodicEnergyForm dirs R₀ (A n) (H n f) v =
        periodicEnergySourceTest dirs R₀ f v := by
  classical
  have h (n : Order) : ∃ H : S₂ →L[ℝ] V,
      ∀ f v, periodicEnergyForm dirs R₀ (A n) (H f) v =
        periodicEnergySourceTest dirs R₀ f v := by
    obtain ⟨H, _, hH, _⟩ :=
      exists_equivariant_periodicEnergySolver_of_joinedBasicB dirs R₀ (l := l)
        hab (test n) (lhs n) (rhs n) (G n) (hG n) (L₀ n) (F₀ n) (combine n) (hL n) (hF n)
        (B n) (hcompact n) (hDsrc n) hε (hk n) (hs n) (hρ n) (hσ n) (hbasicB n)
        (Pdiv n) (Pdiv₀ n) (hdiv n) (Prest n) (Adj n) (w n) (hAdj n) (hPrest n)
        (hAdjC n) (hD n) (hconv n) (T n) (embed n) (hread n) (F n) (A n) (hA n) (hsource n)
    exact ⟨H, hH⟩
  choose H hH using h
  exact ⟨H, hH⟩

end Transfer

section Tangential

variable {I : Type*} [Fintype I] [DecidableEq I] (dirs : I → Slow) (R₀ : ℝ)

local notation "V" => (periodicDirichletEnergy dirs R₀ : Type _)
local notation "W" => PeriodicEnergySlots I R₀
local notation "S₂" => Lp ℝ 2 (periodicEnergyMeasure R₀)

/-- The tangential estimate with the empty word given by the solver at
the selected order and the given scalar source. -/
theorem sum_norm_tangentialOrder_le_of_orderIndexedSolver
    (A : Order → PeriodicEnergyCoefficients I R₀) (G : Order → S₂ →L[ℝ] V)
    (hG : ∀ n f, periodicEnergyForm dirs R₀ (A n) (G n f) =
      periodicEnergySourceTest dirs R₀ f)
    (n : Order) (f : S₂)
    (θ : I → ℝ →+ OuterTorus) (T : Finset I)
    {C τ B : ℝ} (hC : 0 ≤ C) (hτ : 0 ≤ τ) (hB : 0 ≤ B)
    (h0 : ∀ (w : V) (s : W), (∀ j ∈ T, s (some j) = 0) →
      periodicEnergyForm dirs R₀ (A n) w = periodicEnergySlotSource dirs R₀ s →
      ‖w‖ ≤ C * ‖s‖)
    (hθ : ∀ j ∈ T, ∀ t : ℝ, periodicEnergyCover (t • dirs j) = (θ j t, 0))
    (A' : List I → PeriodicEnergyCoefficients I R₀) (u' : List I → V)
    (s' : List I → W) (k : ℕ)
    (hu : u' [] = G n f) (hs : s' [] = PiLp.single 2 (none : Option I) f)
    (hA₁ : ∀ j ∈ T, Tendsto (fun t : ℝ ↦ t⁻¹ •
      (periodicEnergyCoefficientTranslate R₀ (θ j t) (A n) - A n)) (𝓝[≠] 0) (𝓝 (A' [j])))
    (hAentry : ∀ β : List I, 1 ≤ β.length → β.length ≤ k → (∀ j ∈ β, j ∈ T) →
      ∀ j ∈ T, ∀ i q : Option I, Tendsto (fun t : ℝ ↦ t⁻¹ •
        (periodicEnergyEntryTranslate R₀ (θ j t) (A' β i q) - A' β i q))
        (𝓝[≠] 0) (𝓝 (A' (j :: β) i q)))
    (hu' : ∀ β : List I, β.length < k → (∀ i ∈ β, i ∈ T) → ∀ j ∈ T,
      Tendsto (fun t : ℝ ↦ t⁻¹ • (periodicDirichletTranslate dirs R₀ (θ j t) (u' β) - u' β))
        (𝓝[≠] 0) (𝓝 (u' (j :: β))))
    (hs' : ∀ β : List I, β.length < k → (∀ i ∈ β, i ∈ T) → ∀ j ∈ T,
      Tendsto (fun t : ℝ ↦ t⁻¹ • (periodicEnergySlotTranslate R₀ (θ j t) (s' β) - s' β))
        (𝓝[≠] 0) (𝓝 (s' (j :: β))))
    (hsmallEntry : ∀ j ∈ T, ∀ q ∈ T, ∀ i : Option I, ‖A' [j] i (some q)‖ ≤ τ)
    (hAB : ∀ β : List I, 1 ≤ β.length → β.length ≤ k + 1 → (∀ j ∈ β, j ∈ T) →
      ∀ i q : Option I, ‖A' β i q‖ ≤ B)
    (hsmall : (k : ℝ) * C * τ * ((Fintype.card (Option I) : ℝ) * (T.card : ℝ)) < 1) :
    ∑ r ∈ Finset.range (k + 1), ∑ β ∈ tangentialWords T r, ‖u' β‖ ≤
      tangentialOrderConst (Fintype.card (Option I)) T.card C τ B k *
        ∑ r ∈ Finset.range (k + 1), ∑ β ∈ tangentialWords T r, ‖s' β‖ := by
  refine sum_norm_tangentialOrder_le_of_matchingDirections dirs R₀ (A n) θ T
    hC hτ hB h0 hθ A' u' s' k ?_ ?_ hA₁ hAentry hu' hs' hsmallEntry hAB hsmall
  · rw [hu, hs, periodicEnergySlotSource_single]
    exact hG n f
  · intro j _
    rw [hs, PiLp.single_eq_of_ne 2 (Option.some_ne_none j)]

end Tangential

/-- At an axis patch, read the angular words and spatial orbit derivatives
of a localized value slot as the mixed words required for embedding. -/
theorem shiftedOrder_axisWords
    {α ι σ H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (X : σ → AcousticTranslationFlow H) (read : H → Lp ℂ 2 (volume : Measure Coord))
    (da : α → Coord) (ds : σ → Coord) (dirs : Option ι → Coord) (tag : Option ι → α ⊕ σ)
    (htag : ∀ i, dirs i = (tag i).elim da ds)
    (hread : ∀ i (a b : H), HasDerivAt (fun t : ℝ ↦ (X i).act t a) b 0 →
      ∂_{ds i} (read a : 𝓢'(Coord, ℂ)) = (read b : 𝓢'(Coord, ℂ)))
    (n : Order) (v : List α → H)
    (ha : ∀ i β, ∂_{da i} (read (v β) : 𝓢'(Coord, ℂ)) = (read (v (i :: β)) : 𝓢'(Coord, ℂ)))
    (hs : ∀ β : List α, β.length ≤ trialPhaseBallOrder (n.val - 1) + 4 →
      ShiftedAxisOrbitRegular X (trialPhaseBallOrder (n.val - 1) + 4 - β.length) (v β)) :
    ∀ w : List (Option ι), w.length ≤ trialPhaseBallOrder (n.val - 1) + 4 →
      MemSobolev 0 2 (shiftedWeakWord dirs w (read (v []) : 𝓢'(Coord, ℂ))) :=
  shiftedWeakWord_memL2_of_axisOrbitRegular X read da ds dirs tag htag hread
    (trialPhaseBallOrder (n.val - 1) + 4) v ha hs

/-- On an annular patch, the divided normal equation recovers the mixed
words required for embedding at the selected order. -/
theorem shiftedOrder_annularWords {ι κ : Type*} (n : Order)
    (s : Finset κ) (dirs : Option ι → Coord) (p : κ → List (Option ι)) (a : κ → Coord → ℂ)
    {u F : 𝓢'(Coord, ℂ)}
    (heq : ∂_{dirs none} (∂_{dirs none} u) =
      F + ∑ j ∈ s, smulLeftCLM ℂ (a j) (shiftedWeakWord dirs (p j) u))
    (hp : ∀ j ∈ s, (p j).length ≤ 2 ∧ shiftedNormalCount (p j) ≤ 1)
    (ha : ∀ j ∈ s, (a j).HasTemperateGrowth)
    (hb : ∀ j ∈ s, ∀ w, w.length ≤ trialPhaseBallOrder (n.val - 1) + 2 →
      ∃ C : ℝ, ∀ x, ‖shiftedCoefficientWord dirs w (a j) x‖ ≤ C)
    (hF : ∀ w, w.length ≤ trialPhaseBallOrder (n.val - 1) + 2 →
      MemSobolev 0 2 (shiftedWeakWord dirs w F))
    (hu : ∀ w, w.length ≤ trialPhaseBallOrder (n.val - 1) + 4 → shiftedNormalCount w ≤ 1 →
      MemSobolev 0 2 (shiftedWeakWord dirs w u)) :
    ∀ w, w.length ≤ trialPhaseBallOrder (n.val - 1) + 4 →
      MemSobolev 0 2 (shiftedWeakWord dirs w u) := by
  have hN : trialPhaseBallOrder (n.val - 1) + 4 - 2 =
      trialPhaseBallOrder (n.val - 1) + 2 := by omega
  exact shiftedWeakWord_memL2_of_normalEquation s dirs p a
    (trialPhaseBallOrder (n.val - 1) + 4) heq hp ha (by simpa only [hN] using hb)
    (by simpa only [hN] using hF) hu

/-- Theorem 3(i). For each positive `ε < ε₀`, use the weak solver for the order's actual
coefficients, recover its periodic representative and pointwise interior equation, and glue the
matched continuation. The compact-test identity concerns the energy form on a representative before
the weak solver equation is used. -/
theorem graphJoinShiftedSolves_of_orderIndexedSolvers
    {p : ℕ} (_hpOdd : Odd p) (hp : conditionalBlowupThreshold ≤ p)
    {ε₀ : ℝ} (_hε₀ : 0 < ε₀) (ε : ℝ) (hε : ε ∈ Ioo 0 ε₀)
    {L₁ L₂ R R' R₀ δ L r₁ r r₂ ρ : ℝ} (rate Ω : Angles)
    (base g₀ : Slow → ℝ) (H d : ℝ → ℝ) (e : OrthonormalBasis (Fin 3) ℝ Space)
    {J : Set ℝ} (hJ : IsOpen J)
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hR : 0 < R) (hRR' : R < R')
    (hL : 0 < L) (hLam : (2 / ((p : ℝ) - 1)) * L < 1)
    (hr : 0 < r) (hrUnit : r < 1) (hr₁ : 0 ≤ r₁) (h₁ : r₁ < r) (h₂ : r < r₂)
    (hρ : r / Real.sqrt (1 - r ^ 2) < ρ)
    (a : Order → Option Index → Option Index → (OuterTorus × Space) → ℝ)
    (ha : ∀ n i j, MemLp (a n i j) ∞ (periodicEnergyMeasure R₀))
    (src : Order → (Slow → ℝ) → Lp ℝ 2 (periodicEnergyMeasure R₀))
    (q : Order → (Slow → ℝ) → Slow → ℝ) :
    let α : ℝ := 2 / ((p : ℝ) - 1)
    let γ := fun n : Order ↦ ((n.val - 1 : ℕ) : ℝ) * δ
    let m := fun n : Order ↦ trialPhaseBallOrder (n.val - 1)
    let g : Angles → ST → ℝ := fun η ↦ graphTrialBallSlowSlice rate η g₀
    let dirs := shiftedPeriodicEnergyDirection (rate.1 / L₁, rate.2 / L₂) e
    let A : Order → PeriodicEnergyCoefficients Index R₀ :=
      fun n i j ↦ (ha n i j).toLp (a n i j)
    let W : Set Slow := univ ×ˢ ball (0 : Space) ρ
    let U := conditionalBlowupSlowEquiv ⁻¹' W
    let cover := fun z : Slow ↦ periodicEnergyCover ((z.1.1 / L₁, z.1.2 / L₂), z.2)
    let periods : Set Slow := (fun t : Angles ↦ (t, (0 : Space))) '' {(L₁, 0), (0, L₂)}
    ∀ (G : Order → Lp ℝ 2 (periodicEnergyMeasure R₀) →L[ℝ]
        (periodicDirichletEnergy dirs R₀ : Type _))
      (hG : ∀ n s v, periodicEnergyForm dirs R₀ (A n) (G n s) v =
        periodicEnergySourceTest dirs R₀ s v)
      (hactual : ∀ n i j z, z ∈ W →
        a n i j (cover z) = shiftedActualCoefficient α δ (γ n) e rate g₀ i j z)
      (hbase : ∀ η y, ‖y‖ ≤ r →
        graphTrialBallSlowSlice rate η base =ᶠ[𝓝 (0, y)] interiorSimilarityGraph (g η))
      (hg : ∀ (η : Angles) (y : Space), ‖y‖ ≤ r →
        ContDiffAt ℝ 2 (g η) (0, similarityToHyperboloid y))
      (hw : ∀ η y, ‖y‖ ≤ r →
        0 < seedSlope (acousticInteriorCartesianFirst e (g η) (0, similarityToHyperboloid y)))
      (hW : ∀ η y, ‖y‖ ≤ r →
        0 < seedSpacelike (acousticInteriorCartesianFirst e (g η) (0, similarityToHyperboloid y)))
      (hzero : ∀ η y, ‖y‖ < r → y ≠ 0 →
        graphTrialAcoustic α δ (fun t : ST × ℝ ↦ interiorSimilarityGraph (g η) t.1) ((0, y), 0) = 0)
      (hfirst : ContinuousOn (shiftedInteriorChartGraphFirst e g) W)
      (hsecond : ContinuousOn (shiftedInteriorChartGraphSecond e g) W)
      (htensor : ContDiffOn ℝ 1 (fun z ↦ seedTensor α (shiftedInteriorChartGraphFirst e g z)) W)
      (hspacelike : ∀ z ∈ W, seedSpacelike (shiftedInteriorChartGraphFirst e g z) ≠ 0)
      (hslope : ∀ z ∈ W, seedSlope (shiftedInteriorChartGraphFirst e g z) ≠ 0)
      (hq : ∀ n b B, 0 ≤ B → TrialSlowJets periods (trialWaveBallOrder n.val) b B →
        ContinuousOn (q n b) W ∧ ∀ η y, ‖y‖ ≤ r →
          q n b (η, similarityToHyperboloid y) = shiftedInteriorSourceWeight e (g η) y * b (η, y))
      (hwords : ∀ n b B, 0 ≤ B → TrialSlowJets periods (trialWaveBallOrder n.val) b B →
        ∀ x ∈ U, ∃ (V : Set Coord) (v : Lp ℂ 2 volume)
          (basis : OrthonormalBasis (Fin 5) ℝ Coord)
          (D : Option (Fin 4) → Coord) (idx : Fin 5 → Option (Fin 4)),
          IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
          v =ᵐ[volume.restrict V] (fun y ↦
            (((G n (src n b)).val none) (cover (conditionalBlowupSlowEquiv y)) : ℂ)) ∧
          (∀ j, basis j = D (idx j)) ∧
          ∀ w, w.length ≤ m n + 4 →
            MemSobolev 0 2 (shiftedWeakWord D w (v : 𝓢'(Coord, ℂ))))
      (hlocalize : ∀ (n : Order) (b : Slow → ℝ) (B : ℝ), 0 ≤ B →
        TrialSlowJets periods (trialWaveBallOrder n.val) b B →
        (∀ i j z, z ∈ W →
          a n i j (cover z) = shiftedActualCoefficient α δ (γ n) e rate g₀ i j z) →
        ∀ (u : periodicDirichletEnergy dirs R₀) (f : Slow → ℝ),
          ContDiffOn ℝ 2 f W →
          (f ∘ conditionalBlowupSlowEquiv) =ᵐ[volume.restrict U]
            (fun x ↦ (u.val none) (cover (conditionalBlowupSlowEquiv x))) →
          ∀ φ : Slow → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ W →
            ∃ v : periodicDirichletEnergy dirs R₀,
              (∫ z, shiftedInteriorWeakIntegrand α δ (γ n) rate e g f (q n b) φ z) =
                periodicEnergyForm dirs R₀ (A n) u v - periodicEnergySourceTest dirs R₀ (src n b) v)
      (hHd : ∀ (n : Order) (z : Slow), r < ‖z.2‖ → ‖z.2‖ < R' →
        let t := shiftedCartesianNullChart α L z
        t.2.1 ∈ J ∧ ContDiffAt ℝ (m n) H t.2.1 ∧ ContDiffAt ℝ (m n) d t.2.1 ∧ d t.2.1 ≠ 0)
      (hcontinue : ∀ n b B, 0 ≤ B → TrialSlowJets periods (trialWaveBallOrder n.val) b B →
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
  intro α γ m g dirs A W U cover periods G hG hactual hbase hg hw hW hzero
    hfirst hsecond htensor hspacelike hslope hq hwords hlocalize hHd hcontinue
  have hp₁ : 1 < p := lt_of_lt_of_le (by decide : 1 < 7)
    (seven_le_conditionalBlowupThreshold.trans hp)
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp₁
  have hα : 0 < α := div_pos two_pos (sub_pos.mpr hpR)
  have hopen : IsOpen W := isOpen_univ.prod isOpen_ball
  refine graphJoinShiftedSolves_of_normalized_matched_charts
    rate Ω base H d e g hJ hL₁ hL₂ hR hRR' hL hp₁ hLam hε.1.ne' hr hrUnit hr₁ h₁ h₂ hρ
    hbase hg hw hW hzero ?_
  intro n hn hn' b B hB hb
  let j : Order := ⟨n, hn, hn'⟩
  let u := G j (src j b)
  obtain ⟨f, hf, hf₁, hf₂, hval⟩ :=
    exists_periodic_contDiffOn_of_shiftedEnergy_localSobolev dirs
      (m := m j) (ρ := ρ) hL₁.ne' hL₂.ne' u (by
        dsimp only
        intro x hx
        obtain ⟨V, v, basis, D, idx, hV, hxV, hVU, hv, hbasis, hword⟩ :=
          hwords j b B hB hb x hx
        exact ⟨V, v, hV, hxV, hVU, hv,
          memSobolev_of_shiftedWeakWords basis D idx hbasis (m := m j) hword⟩)
  have hm : 2 ≤ m j :=
    (shiftedSolve_order_budget (n := n) (by omega)).1
  have hm' : (2 : ℕ∞ω) ≤ (m j : ℕ∞ω) := by exact_mod_cast hm
  have hf₂diff : ContDiffOn ℝ 2 f W := hf.of_le hm'
  obtain ⟨hqcont, hqval⟩ := hq j b B hB hb
  have hweak (φ : Slow → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
      (hs : tsupport φ ⊆ W) :
      (∫ z, shiftedInteriorWeakIntegrand α δ (γ j) rate e g f (q j b) φ z) = 0 := by
    obtain ⟨v, hv⟩ := hlocalize j b B hB hb (hactual j) u f hf₂diff hval φ hφ hc hs
    exact hv.trans (sub_eq_zero.mpr (hG j (src j b) v))
  obtain ⟨F, hF, hF₁, hF₂, hmatch, hout⟩ := hcontinue j b B hB hb f hf hf₁ hf₂ hval
  refine ⟨f, F, hf, hHd j, hF, hf₁, hf₂, hF₁, hF₂, hmatch, ?_, hout⟩
  intro η y hy
  have hz : (η, similarityToHyperboloid y) ∈ W :=
    ⟨mem_univ _, mem_ball_zero_iff.mpr
      ((norm_similarityToHyperboloid_le hrUnit hy).trans_lt hρ)⟩
  exact (shiftedInteriorNormalizedOperator_eq_of_weak hopen hα.ne' hε.1.ne'
    rate e g hf₂diff hqcont hfirst hsecond htensor hspacelike hslope hweak hz).trans
      (hqval η y hy)

private theorem shiftedOrder_constFirst
    (e : OrthonormalBasis (Fin 3) ℝ Space) (c : ℝ) (z : ST) :
    acousticInteriorCartesianFirst e (fun _ ↦ c) z = 0 := by
  simp [acousticInteriorCartesianFirst, fderiv_const_apply, Pi.zero_def]

private theorem shiftedOrder_constSecond
    (e : OrthonormalBasis (Fin 3) ℝ Space) (c : ℝ) (z : ST) :
    acousticInteriorCartesianSecond e (fun _ ↦ c) z = 0 := by
  simp [acousticInteriorCartesianSecond, fderiv_fun_const, Pi.zero_def]

private theorem shiftedOrder_constOperator {α δ γ ε : ℝ} (hα : α ≠ 0) (hε : ε ≠ 0)
    (e : OrthonormalBasis (Fin 3) ℝ Space) (c : ℝ) (y : Space) :
    shiftedInteriorNormalizedOperator α δ γ ε e (fun _ ↦ 0) (fun _ ↦ c) y =
      ((1 + 2 * α) * γ * (δ - γ)) * c := by
  rw [shiftedInteriorNormalizedOperator_principalPart hα hε e
    (fun _ ↦ 0) (fun _ ↦ c) y contDiffAt_const]
  (simp [shiftedOrder_constFirst, shiftedOrder_constSecond, acousticInteriorVariation,
    seedContract_apply, seedTensor, seedSlope, seedSpacelike, seedSpacelikeVariation]; ring)

/-- The unit source has the required source jets at every order. In the
constant-background interior model, each shift has a constant response
to this source with the prescribed normalization. -/
theorem shiftedOrder_unitSource_constModel {α δ ε : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (hε : ε ≠ 0) (e : OrthonormalBasis (Fin 3) ℝ Space) (periods : Set Slow) :
    ∃ c : Order → ℝ, ∀ n,
      TrialSlowJets periods (trialWaveBallOrder n.val) (fun _ ↦ 1) 1 ∧
      ∀ y, shiftedInteriorNormalizedOperator α δ (((n.val - 1 : ℕ) : ℝ) * δ) ε
          e (fun _ ↦ 0) (fun _ ↦ c n) y =
        shiftedInteriorSourceWeight e (fun _ ↦ 0) y := by
  let γ := fun n : Order ↦ ((n.val - 1 : ℕ) : ℝ) * δ
  refine ⟨fun n ↦ ((1 + 2 * α) * γ n * (δ - γ n))⁻¹, ?_⟩
  intro n
  constructor
  · refine ⟨contDiff_const, fun _ _ _ ↦ rfl, ?_⟩
    intro x k _
    cases k with
    | zero => simp [norm_iteratedFDeriv_zero]
    | succ k => simp [iteratedFDeriv_succ_const]
  · intro y
    change shiftedInteriorNormalizedOperator α δ (γ n) ε e (fun _ ↦ 0)
      (fun _ ↦ ((1 + 2 * α) * γ n * (δ - γ n))⁻¹) y = _
    have hn := n.property.1
    have hcast : (2 : ℝ) ≤ ((n.val - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 2 ≤ n.val - 1 by omega)
    have hγ : δ < γ n := by
      dsimp only [γ]
      have hmul := mul_le_mul_of_nonneg_right hcast hδ.le
      linarith only [hmul, hδ]
    have hcoef : (1 + 2 * α) * γ n * (δ - γ n) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by positivity) (hδ.trans hγ).ne') (sub_ne_zero.mpr hγ.ne)
    rw [shiftedOrder_constOperator hα.ne' hε, mul_inv_cancel₀ hcoef]
    simp [shiftedInteriorSourceWeight, shiftedOrder_constFirst, seedSpacelike, seedSlope]

end NLW
