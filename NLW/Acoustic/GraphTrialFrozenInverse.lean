module

public import NLW.Acoustic.JoinedPerturbedInverse
public import NLW.Acoustic.GraphTrialSeedOperator

import all NLW.Radial.JoinedPhysicalCompletion

/-! # Frozen joined seed inverse

The order-zero physical energy is a repackaging of native trial slots. This
identification does not supply higher derivative regularity. The weak equation
also needs a separating family of source tests before it gives an equality in
the source space.
-/

public section

open MeasureTheory Set

namespace NLW

/-- Indices for the order-zero ball, shell scalar and shell angular slots. -/
abbrev SeedJoinedLowIndex := Unit ⊕ (Fin 3 ⊕ Unit)

/-- Domains of the native low slots. -/
abbrev SeedJoinedLowDomain : SeedJoinedLowIndex → Type
  | .inl _ => ℝ × (OuterTorus × UnitSphere)
  | .inr _ => ℝ

instance (i : SeedJoinedLowIndex) : MeasurableSpace (SeedJoinedLowDomain i) := by
  cases i <;> exact inferInstanceAs (MeasurableSpace _)

/-- Values in the low slots; the shell entries are transverse slices. -/
noncomputable abbrev SeedJoinedLowValue (S : ℝ) : SeedJoinedLowIndex → Type
  | .inl _ => WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3 × Fin 3))
  | .inr (.inl _) => Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure)
  | .inr (.inr _) =>
      Lp (EuclideanSpace ℝ (Fin 3 × Fin 3)) 2 (joinedAngularArea S • outerTransverseMeasure)

noncomputable instance (S : ℝ) (i : SeedJoinedLowIndex) :
    NormedAddCommGroup (SeedJoinedLowValue S i) := by
  rcases i with i | (i | i) <;> exact inferInstanceAs (NormedAddCommGroup _)

noncomputable instance (S : ℝ) (i : SeedJoinedLowIndex) :
    InnerProductSpace ℝ (SeedJoinedLowValue S i) := by
  rcases i with i | (i | i) <;> exact inferInstanceAs (InnerProductSpace ℝ _)

instance (S : ℝ) (i : SeedJoinedLowIndex) : CompleteSpace (SeedJoinedLowValue S i) := by
  rcases i with i | (i | i) <;> exact inferInstanceAs (CompleteSpace _)

/-- Reference measures for the native low slots. -/
noncomputable abbrev seedJoinedLowMeasure (R a b S : ℝ) :
    (i : SeedJoinedLowIndex) → Measure (SeedJoinedLowDomain i)
  | .inl _ => (volume.restrict (Ioc 0 R)).prod (joinedAngularArea S • outerTransverseMeasure)
  | .inr _ => shellIntervalMeasure a b

private noncomputable def unitPiLpIsometry (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : PiLp 2 (fun _ : Unit ↦ E) ≃ₗᵢ[ℝ] E where
  toLinearEquiv := (PiLp.equivOfUnique (p := 2) (𝕜 := ℝ) (fun _ : Unit ↦ E)).toLinearEquiv
  norm_map' u := by
    change ‖u ()‖ = ‖u‖
    rw [PiLp.norm_eq_of_L2]
    simp only [Finset.univ_unique, Finset.sum_singleton,
      Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]

/-- Repackaging the low trial slots as physical energy preserves the square
sum exactly, in both directions. -/
noncomputable def seedJoinedLowEnergyEquiv (R a b S : ℝ) :
    SeedJoinedSlots (SeedJoinedLowValue S) (seedJoinedLowMeasure R a b S) ≃ₗᵢ[ℝ]
      JoinedPhysicalModalL2 R a b S :=
  (PiLp.sumPiLpEquivProdLpPiLp 2 _).trans <|
    LinearIsometryEquiv.withLpProdCongr 2 (unitPiLpIsometry (JoinedPhysicalBallL2 R S)) <|
      (PiLp.sumPiLpEquivProdLpPiLp 2 _).trans <|
        LinearIsometryEquiv.withLpProdCongr 2
          (LinearIsometryEquiv.refl ℝ (PiLp 2 (fun _ : Fin 3 ↦ JoinedPhysicalShellScalarL2 a b S)))
          (unitPiLpIsometry (JoinedPhysicalShellGradientL2 a b S))

section LowSlots

variable {R a b S : ℝ} {J : Type*}

local notation "Energy" => JoinedPhysicalModalL2 R a b S
local notation "Low" => SeedJoinedSlots (SeedJoinedLowValue S) (seedJoinedLowMeasure R a b S)
local notation "pack" => seedJoinedLowEnergyEquiv R a b S

/-- The physical weak tests pulled back to native low slots. -/
noncomputable def seedJoinedLowTests (test : J → Energy →L[ℝ] ℝ) : J → Low →L[ℝ] ℝ :=
  fun j ↦ (test j).comp (pack).toContinuousLinearEquiv.toContinuousLinearMap

/-- On repackaging the low slots, both the physical weak tests and the
homogeneous exterior trace are preserved. -/
theorem seedJoinedLowEnergyEquiv_mem_dirichlet_iff (hab : a < b)
    (test : J → Energy →L[ℝ] ℝ) (u : Low) :
    pack u ∈ joinedDirichletEnergy test (joinedPhysicalModalTrace hab) ↔
      (∀ j, seedJoinedLowTests test j u = 0) ∧
        joinedPhysicalModalTrace hab (pack u) = 0 :=
  mem_joinedDirichletEnergy _ _ _

/-- The physical trace reads exactly the value and radial derivative slots of
 the native low product. -/
theorem seedJoinedLowEnergyEquiv_trace (hab : a < b) (u : Low) :
    joinedPhysicalModalTrace hab (pack u) =
      shellLeftTrace hab (u (.inr (.inl 0)), u (.inr (.inl 1))) := by
  rfl

variable {ρb : C(BallForcingDomain R, ℝ)} {ρx : C(UnitSphere, ℝ)}
variable {ε s t : ℝ} {Ω : ℝ × ℝ} {I : Type*}

local notation "Src" => JoinedL2Source R a b S ρb ρx
local notation "Collar" => JoinedCollarEquationTest ε Ω s t

/-- Section 5.6 and Section 6.1: transport the physical Neumann solver to the order-zero native
trial slots. `hOp` identifies the weak expression of the frozen operator, and `hsep` upgrades
equality on tests to equality of sources. The conclusion gives the exact four frozen inverse inputs
at order zero, with the physical energy as low space. -/
theorem exists_seedJoinedLowFrozenInverse (hab : a < b)
    (test : J → Energy →L[ℝ] ℝ) (lhs : Collar → Energy →L[ℝ] ℝ)
    (rhs : Collar → Src →L[ℝ] ℝ)
    (G : Src →L[ℝ] joinedDirichletEnergy test (joinedPhysicalModalTrace hab))
    (P : joinedDirichletEnergy test (joinedPhysicalModalTrace hab) →L[ℝ] Src)
    {M : ℝ} (hG : ‖G‖ ≤ M) (hsmall : ‖P‖ * M ≤ 1 / 2)
    (hGweak : ∀ f q, lhs q (G f : Energy) = rhs q f)
    (A : Low →ₗ[ℝ] Src)
    (hOp : ∀ (u : joinedDirichletEnergy test (joinedPhysicalModalTrace hab)) q,
      rhs q (A ((pack).symm u)) = lhs q (u : Energy) + rhs q (P u))
    (hsep : Function.Injective (fun f : Src ↦ fun q ↦ rhs q f))
    {ν : I → (j : SeedJoinedLowIndex) → Measure (SeedJoinedLowDomain j)}
    (weight : (i : I) → (j : SeedJoinedLowIndex) →
      Lp (SeedJoinedLowValue S j) 2 (seedJoinedLowMeasure R a b S j) →L[ℝ]
        Lp (SeedJoinedLowValue S j) 2 (ν i j))
    (bound : SeedJoinedLowIndex → ℝ) (hb : ∀ i j, ‖weight i j‖ ≤ bound j) :
    let forget := (pack).toContinuousLinearEquiv.toContinuousLinearMap
    ∃ Gi : Src →L[ℝ] Low,
      (∀ y, A (Gi y) = y) ∧
      (∀ y, forget (Gi y) ∈ joinedDirichletEnergy test (joinedPhysicalModalTrace hab)) ∧
      (∀ y j, seedJoinedLowTests test j (Gi y) = 0) ∧
      ∀ i y, seedJoinedCenterNorm weight i (Gi y) ≤ ((∑ j, bound j) * (2 * M)) * ‖y‖ := by
  obtain ⟨H, -, hH, hweak, -⟩ :=
    exists_joinedPhysicalPerturbedWeakInverse hab test lhs rhs G P hG hsmall hGweak
  let Gi := (pack).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((joinedDirichletEnergy test (joinedPhysicalModalTrace hab)).subtypeL.comp H)
  have hpack (y : Src) : pack (Gi y) = (H y : Energy) := (pack).apply_symm_apply _
  refine ⟨Gi, ?_, ?_, ?_, ?_⟩
  · intro y
    exact hsep (funext fun q ↦ (hOp (H y) q).trans (hweak y q))
  · intro y
    change pack (Gi y) ∈ _
    rw [hpack]
    exact (H y).property
  · intro y j
    exact ((seedJoinedLowEnergyEquiv_mem_dirichlet_iff hab test (Gi y)).mp
      (hpack y ▸ (H y).property)).1 j
  · intro i y
    have hn : ‖Gi y‖ ≤ (2 * M) * ‖y‖ := by
      change ‖(pack).symm (H y : Energy)‖ ≤ _
      rw [LinearIsometryEquiv.norm_map]
      exact (H.le_opNorm y).trans (mul_le_mul_of_nonneg_right hH (norm_nonneg y))
    rw [seedJoinedCenterNorm, mul_assoc, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ (weight i j).le_of_opNorm_le_of_le (hb i j)
      ((PiLp.norm_apply_le _ j).trans hn)

/-- A nonzero source mode invisible on both clock intervals prevents the
collar tests from separating the full physical source space. This applies
regardless of the coefficients in the two clock source normalizations. -/
theorem not_injective_seedJoinedCollarSource_of_invisibleMode
    (rhs : Collar → Src →L[ℝ] ℝ) {f : Src} (hf : f ≠ 0)
    {rc : ℝ} (hs : s ≤ rc) (ht : rc ≤ t)
    (Fb Fs B C : ℝ → ℂ) (hb : ∀ r ∈ Ioo s rc, Fb r = 0)
    (hx : ∀ r ∈ Ioo rc t, Fs r = 0)
    (eval : Collar → ℂ →L[ℝ] ℝ)
    (hread : ∀ q, rhs q f = eval q
      ((∫ r in s..rc, B r * Fb r * (q.radial r : ℂ)) +
        ∫ r in rc..t, C r * Fs r * (q.radial r : ℂ))) :
    ¬ Function.Injective (fun g : Src ↦ fun q ↦ rhs q g) := by
  intro hinj
  apply hf (hinj (funext fun q ↦ ?_))
  have h₁ : (∫ r in s..rc, B r * Fb r * (q.radial r : ℂ)) = 0 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hs (g := fun _ ↦ 0)
      (fun r hr ↦ by rw [hb r hr, mul_zero, zero_mul]), intervalIntegral.integral_zero]
  have h₂ : (∫ r in rc..t, C r * Fs r * (q.radial r : ℂ)) = 0 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le ht (g := fun _ ↦ 0)
      (fun r hr ↦ by rw [hx r hr, mul_zero, zero_mul]), intervalIntegral.integral_zero]
  change rhs q f = rhs q 0
  rw [hread, h₁, h₂, add_zero, map_zero, map_zero]

end LowSlots

section PullbackTests

variable {Y U W : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] {η : Measure Y} [IsLocallyFiniteMeasure η]
  {Ω : Set Y} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Pulling back both native readouts by the same comparison map preserves
vanishing of the derivative test. -/
theorem seedJoinedDerivativeTest_comp_eq_zero_iff
    (L : U →L[ℝ] W) (before after : W →L[ℝ] Lp ℝ 2 η) (d : Y)
    (φ : JoinedPhysicalTest Ω) (u : U) :
    seedJoinedDerivativeTest (before.comp L) (after.comp L) d φ u = 0 ↔
      seedJoinedDerivativeTest before after d φ (L u) = 0 := by
  rw [seedJoinedDerivativeTest_eq_zero_iff, seedJoinedDerivativeTest_eq_zero_iff]
  rfl

end PullbackTests

section DerivativeGraph

variable {S B T Y : Type*} [Fintype S]
  {X E : S → Type*} [∀ j, MeasurableSpace (X j)]
  [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℝ (E j)]
  {μ : (j : S) → Measure (X j)}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]
  {η : Measure Y} [IsLocallyFiniteMeasure η]

local notation "Slots" => SeedJoinedSlots E μ

/-- The low projection determines the high field on a derivative graph:
start with the low slots and apply distributional uniqueness along each
whole-chart derivative edge. Multiple scalar readouts may be needed to
separate a vector-valued slot. The conclusion is `hker` in
`exists_seedJoined_fixedPoint_of_frozen_inverse`. -/
theorem seedJoined_eq_zero_of_low_eq_zero_of_derivativeTests
    (forget : Slots →L[ℝ] B) (tests : T → Slots →L[ℝ] ℝ)
    (root : S → Prop) (parent : S → S) (order : S → ℕ)
    (hlt : ∀ j, ¬ root j → order (parent j) < order j)
    (low : (j : S) → B →L[ℝ] Lp (E j) 2 (μ j))
    (hlow : ∀ j, root j → ∀ u, low j (forget u) = u j)
    {K : S → Type*}
    (before : (j : S) → K j → Lp (E (parent j)) 2 (μ (parent j)) →L[ℝ] Lp ℝ 2 η)
    (after : (j : S) → K j → Lp (E j) 2 (μ j) →L[ℝ] Lp ℝ 2 η)
    (direction : (j : S) → K j → Y)
    (edge : (j : S) → K j → JoinedPhysicalTest (Set.univ : Set Y) → T)
    (hedge : ∀ j, ¬ root j → ∀ k φ, tests (edge j k φ) =
      seedJoinedDerivativeTest
        ((before j k).comp (PiLp.proj (𝕜 := ℝ) 2 (fun l ↦ Lp (E l) 2 (μ l)) (parent j)))
        ((after j k).comp (PiLp.proj (𝕜 := ℝ) 2 (fun l ↦ Lp (E l) 2 (μ l)) j)) (direction j k) φ)
    (hread : ∀ j, ¬ root j → Function.Injective (fun u k ↦ after j k u)) :
    ∀ u, forget u = 0 → (∀ t, tests t u = 0) → u = 0 := by
  classical
  intro u hu ht
  apply PiLp.ext
  intro j
  induction j using (measure order).wf.induction with
  | h j ih =>
    by_cases hj : root j
    · rw [← hlow j hj u, hu, map_zero, PiLp.zero_apply]
    · have hp := ih (parent j) (hlt j hj)
      apply hread j hj
      funext k
      let L : Slots →L[ℝ] Lp ℝ 2 η := (before j k).comp (PiLp.proj (𝕜 := ℝ) 2 _ (parent j))
      let R : Slots →L[ℝ] Lp ℝ 2 η := (after j k).comp (PiLp.proj (𝕜 := ℝ) 2 _ j)
      change R u = R 0
      apply seedJoinedDerivativeTest_unique L R (direction j k)
      · exact congrArg (before j k) hp
      · intro φ
        rw [← hedge j hj k φ]
        exact ht _
      · exact fun φ ↦ map_zero _

end DerivativeGraph

section HigherLift

open Filter
open scoped Topology

variable {S I T Q V : Type*} [Fintype S]
  {X E : S → Type*} [∀ j, MeasurableSpace (X j)]
  [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℝ (E j)]
  [∀ j, CompleteSpace (E j)]
  {μ : (j : S) → Measure (X j)} {ν : I → (j : S) → Measure (X j)}
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [AddCommGroup V] [Module ℝ V]
  {R a b S₀ ε s t : ℝ} {Ω : ℝ × ℝ} {J : Type*}
  {ρb : C(BallForcingDomain R, ℝ)} {ρx : C(UnitSphere, ℝ)}

local notation "Slots" => SeedJoinedSlots E μ
local notation "Energy" => JoinedPhysicalModalL2 R a b S₀
local notation "Src" => JoinedL2Source R a b S₀ ρb ρx
local notation "Collar" => JoinedCollarEquationTest ε Ω s t

/-- Section 5.6 and Section 6.1: complete a dense family of higher jets of the frozen physical
solutions. The center estimates are required on that family only. The bounded comparison with
physical energy then commutes with the inverse everywhere; tests and trace survive the limit.
Compatibility and separation are needed to turn the resulting physical weak identity into `hAG` for
the joined seed operator. -/
theorem exists_seedJoinedFrozenInverse_of_denseLift (hab : a < b)
    (test : J → Energy →L[ℝ] ℝ)
    (lhs : Collar → Energy →L[ℝ] ℝ) (rhs : Collar → Src →L[ℝ] ℝ)
    (H : Src →L[ℝ] joinedDirichletEnergy test (joinedPhysicalModalTrace hab))
    (P : joinedDirichletEnergy test (joinedPhysicalModalTrace hab) →L[ℝ] Src)
    (hweak : ∀ f q, lhs q (H f : Energy) + rhs q (P (H f)) = rhs q f)
    (toSource : Q →L[ℝ] Src)
    (forget : Slots →L[ℝ] Energy) (tests : T → Slots →L[ℝ] ℝ)
    (weight : (i : I) → (j : S) → Lp (E j) 2 (μ j) →L[ℝ] Lp (E j) 2 (ν i j))
    (ref : I) (href : ∀ j (u : Lp (E j) 2 (μ j)), ‖weight ref j u‖ = ‖u‖)
    (source : V →ₗ[ℝ] Q) (jet : V →ₗ[ℝ] Slots) (hdense : DenseRange source)
    (hmatch : ∀ v, forget (jet v) = (H (toSource (source v)) : Energy))
    (htest : ∀ v k, tests k (jet v) = 0)
    {g₀ : ℝ} (hg₀ : 0 ≤ g₀)
    (hcenter : ∀ i v, seedJoinedCenterNorm weight i (jet v) ≤ g₀ * ‖source v‖)
    (A : Slots →ₗ[ℝ] Q)
    (hOp : ∀ u (hu : forget u ∈ joinedDirichletEnergy test (joinedPhysicalModalTrace hab)),
      (∀ k, tests k u = 0) → ∀ q,
        rhs q (toSource (A u)) = lhs q (forget u) + rhs q (P ⟨forget u, hu⟩))
    (hsep : Function.Injective (fun f : Q ↦ fun q ↦ rhs q (toSource f))) :
    ∃ Gi : Q →L[ℝ] Slots, ‖Gi‖ ≤ g₀ ∧
      (∀ y, forget (Gi y) = (H (toSource y) : Energy)) ∧
      (∀ y, A (Gi y) = y) ∧
      (∀ y, forget (Gi y) ∈ joinedDirichletEnergy test (joinedPhysicalModalTrace hab)) ∧
      (∀ y k, tests k (Gi y) = 0) ∧
      (∀ i y, seedJoinedCenterNorm weight i (Gi y) ≤ g₀ * ‖y‖) := by
  have hnorm (v : V) : ‖jet v‖ ≤ g₀ * ‖source v‖ :=
    (norm_le_seedJoinedCenterNorm_of_ref weight ref href _).trans (hcenter ref v)
  let Gi := jet.extendOfNorm source
  have hGi (v : V) : Gi (source v) = jet v :=
    LinearMap.extendOfNorm_eq hdense ⟨g₀, hnorm⟩ v
  have hlim (y : Q) : ∃ seq : ℕ → V,
      Tendsto (fun n ↦ source (seq n)) atTop (𝓝 y) ∧
      Tendsto (fun n ↦ jet (seq n)) atTop (𝓝 (Gi y)) := by
    obtain ⟨seq, hseq, hy⟩ := mem_closure_iff_seq_limit.mp (hdense y)
    choose v hv using hseq
    have hs : Tendsto (fun n ↦ source (v n)) atTop (𝓝 y) :=
      hy.congr fun n ↦ (hv n).symm
    exact ⟨v, hs, ((Gi.continuous.tendsto y).comp hs).congr fun n ↦ hGi (v n)⟩
  have hm (y : Q) : forget (Gi y) = (H (toSource y) : Energy) := by
    obtain ⟨seq, hs, hu⟩ := hlim y
    let K := (joinedDirichletEnergy test (joinedPhysicalModalTrace hab)).subtypeL.comp
      (H.comp toSource)
    exact tendsto_nhds_unique ((forget.continuous.tendsto _).comp hu)
      (((K.continuous.tendsto y).comp hs).congr fun n ↦ (hmatch (seq n)).symm)
  have hdir (y : Q) : forget (Gi y) ∈ joinedDirichletEnergy test (joinedPhysicalModalTrace hab) :=
    hm y ▸ (H (toSource y)).property
  have ht (y : Q) (k : T) : tests k (Gi y) = 0 := by
    obtain ⟨seq, _, hu⟩ := hlim y
    exact tendsto_nhds_unique (((tests k).continuous.tendsto _).comp hu)
      (tendsto_const_nhds.congr fun n ↦ (htest (seq n) k).symm)
  refine ⟨Gi, Gi.opNorm_le_bound hg₀ (LinearMap.norm_extendOfNorm_apply_le hdense g₀ hnorm),
    hm, ?_, hdir, ht, ?_⟩
  · intro y
    apply hsep
    funext q
    have he : (⟨forget (Gi y), hdir y⟩ : joinedDirichletEnergy test
        (joinedPhysicalModalTrace hab)) = H (toSource y) := Subtype.ext (hm y)
    calc
      _ = lhs q (forget (Gi y)) + rhs q (P ⟨forget (Gi y), hdir y⟩) := hOp _ (hdir y) (ht y) q
      _ = _ := (congrArg₂ (· + ·) (congrArg (lhs q) (hm y))
        (congrArg (fun z ↦ rhs q (P z)) he)).trans (hweak _ _)
  · intro i y
    obtain ⟨seq, hs, hu⟩ := hlim y
    have hc : Continuous (seedJoinedCenterNorm weight i) :=
      continuous_finsetSum _ fun j _ ↦ ((weight i j).continuous.comp
        (PiLp.proj (𝕜 := ℝ) 2 _ j).continuous).norm
    exact le_of_tendsto_of_tendsto ((hc.tendsto _).comp hu)
      (by simpa only [Function.comp_apply] using hs.norm.const_mul g₀)
      (Eventually.of_forall fun n ↦ hcenter i (seq n))

end HigherLift

end NLW
