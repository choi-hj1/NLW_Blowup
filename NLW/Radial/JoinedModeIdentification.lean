module

public import NLW.Radial.JoinedConcreteJets

/-! # Identification of the joined inverse with the mode sums

Sections 5.5 and 5.6. The concrete frozen inverse `exists_seedJoinedFrozenInverse_of_concreteJets`
takes four inputs on the jets of separated sources:

* `hmatch`: the energy inverse applied to a separated source is the mode sum.
  Here it is derived from uniqueness of the weak solution: the mode-sum jet
  solves the equation (`A (jet v) = source v`), lies in the Dirichlet energy
  space and satisfies the jet tests, so by `hOp` it is a weak solution, and the
  uniqueness clause of the perturbed weak inverse
  (`exists_joinedPhysicalPerturbedWeakInverse`) identifies it with `H`.
* `htan`: tangential slots are bounded readouts of the source jets. A
  tangential slot of `v` is the order-zero readout of the jet of the
  differentiated core element `dt j v`; the source jet intertwines with the
  differentiation (`joinedSeparatedSourceLinear_intertwines`), and the
  identification above commutes the derivative through the inverse.
* `heq`: the pointwise identity on the shell, from
  `OuterHasDerivatives.radial_velocity_deriv` (the equation solved for the
  second radial derivative), with the lower slots collected by
  `joinedLowerSlotCoeff`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace NLW

section Coefficients

variable {S ι : Type*} [DecidableEq S]

/-- The coefficient on slot `k` collecting the coefficients `a i` of the
lower slots `κ i`. -/
@[expose] def joinedLowerSlotCoeff [Fintype ι] (κ : ι → S) (a : ι → ℝ) (k : S) : ℝ :=
  ∑ i, if k = κ i then a i else 0

theorem sum_joinedLowerSlotCoeff_mul [Fintype ι] (F : Finset S) (κ : ι → S)
    (hκ : ∀ i, κ i ∈ F) (a : ι → ℝ) (r : S → ℝ) :
    ∑ k ∈ F, joinedLowerSlotCoeff κ a k * r k = ∑ i, a i * r (κ i) := by
  simp only [joinedLowerSlotCoeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq' F (κ i) (fun k ↦ a i * r k)]
  simp [hκ i]

theorem abs_joinedLowerSlotCoeff_le [Fintype ι] (κ : ι → S) (a : ι → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (ha : ∀ i, |a i| ≤ M) (k : S) :
    |joinedLowerSlotCoeff κ a k| ≤ Fintype.card ι * M := by
  unfold joinedLowerSlotCoeff
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |if k = κ i then a i else 0| ≤ ∑ _i : ι, M :=
        Finset.sum_le_sum fun i _ ↦ by split_ifs <;> simp [ha i, hM]
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Coefficients

section Shell

/-- The four lower coefficients of the shell equation solved for `∂ₓU`. -/
@[expose] noncomputable def shellLowerCoeff (c : OuterCoefficients) (x : ℝ) : Fin 4 → ℝ :=
  ![deriv c.P x - c.eps * c.B, c.k, c.b x / 4, -c.q x]

/-- The four lower jets of the shell equation: `U`, `∂ₜU`, `Δ_* F`, `F`. -/
@[expose] noncomputable def shellLowerJet {E : Type*} (f : OuterFields E) (x t : ℝ) :
    Fin 4 → ℝ :=
  ![f.U x t, deriv (f.U x) t, f.lap x t, f.F x t]

/-- The shell equation solved for the second radial derivative, in the form
`P ∂ₓU = s - ∑ cᵢ (lower jet)ᵢ`. -/
theorem OuterHasDerivatives.principal_mul_radial_velocity_deriv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : OuterCoefficients} {f : OuterFields E} {x t s : ℝ}
    (h : OuterHasDerivatives c f x t) (hP : 0 < c.P x) (heq : c.operator f x t = s) :
    c.P x * deriv (fun y ↦ f.U y t) x =
      s - ∑ i, shellLowerCoeff c x i * shellLowerJet f x t i := by
  have e : ∑ i, shellLowerCoeff c x i * shellLowerJet f x t i =
      (deriv c.P x - c.eps * c.B) * f.U x t + c.k * deriv (f.U x) t +
        c.b x / 4 * f.lap x t + -c.q x * f.F x t := by
    rw [Fin.sum_univ_four]
    rfl
  rw [h.radial_velocity_deriv hP heq, mul_div_cancel₀ _ hP.ne', e]
  ring

/-- Section 5.5, shell recovery: the pointwise identity `heq` of
`exists_seedJoinedFrozenInverse_of_concreteJets` for a slot `r j` equal to the second radial
derivative and lower slots `r (κ i)` equal to the lower jets. -/
theorem joinedShell_pointwise_recovery {S : Type*} [Fintype S] [DecidableEq S]
    (order : S → ℕ) (j : S) (κ : Fin 4 → S) (hκ : ∀ i, order (κ i) < order j)
    {c : OuterCoefficients} {f : OuterFields ℝ} {x t s : ℝ} (r : S → ℝ)
    (h : OuterHasDerivatives c f x t) (hP : 0 < c.P x) (heq : c.operator f x t = s)
    (hj : r j = deriv (fun y ↦ f.U y t) x) (hlow : ∀ i, r (κ i) = shellLowerJet f x t i) :
    c.P x * r j = s - ∑ k ∈ Finset.univ.filter (fun k ↦ order k < order j),
      joinedLowerSlotCoeff κ (shellLowerCoeff c x) k * r k := by
  rw [sum_joinedLowerSlotCoeff_mul _ κ (fun i ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, hκ i⟩),
    hj]
  simp_rw [hlow]
  exact h.principal_mul_radial_velocity_deriv hP heq

end Shell

section FrozenInverse

variable {S T V X K : Type*} [Fintype S] [Fintype T] [AddCommGroup V]
  [Module ℝ V] [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]
  {R a b S₀ ε s t : ℝ} {Ω : ℝ × ℝ} {J : Type*}
  {ρb : C(BallForcingDomain R, ℝ)} {ρx : C(UnitSphere, ℝ)}

local notation "Energy" => JoinedPhysicalModalL2 R a b S₀
local notation "Src" => JoinedL2Source R a b S₀ ρb ρx
local notation "Collar" => JoinedCollarEquationTest ε Ω s t

/-- Section 5.6, identification by uniqueness: a jet in the Dirichlet energy space with vanishing
tests, solving the equation `A (jet v) = source v`, is the weak solution, hence equals the energy
inverse of its source. This is `hmatch` of `exists_seedJoinedFrozenInverse_of_concreteJets`. -/
theorem joinedConcreteJet_eq_inverse_of_unique (hab : a < b)
    (test : J → Energy →L[ℝ] ℝ)
    (lhs : Collar → Energy →L[ℝ] ℝ) (rhs : Collar → Src →L[ℝ] ℝ)
    (H : Src →L[ℝ] joinedDirichletEnergy test (joinedPhysicalModalTrace hab))
    (P : joinedDirichletEnergy test (joinedPhysicalModalTrace hab) →L[ℝ] Src)
    (huniq : ∀ f (u : joinedDirichletEnergy test (joinedPhysicalModalTrace hab)),
      (∀ q, lhs q (u : Energy) + rhs q (P u) = rhs q f) → H f = u)
    (rep : S → V →ₗ[ℝ] C(X, ℝ)) (srcRep : T → V →ₗ[ℝ] C(X, ℝ))
    (toSrc : JoinedChartSlots T μ →L[ℝ] Src)
    (forget : JoinedChartSlots S μ →L[ℝ] Energy) (tests : K → JoinedChartSlots S μ →L[ℝ] ℝ)
    (A : JoinedChartSlots S μ →ₗ[ℝ] joinedHigherSource (joinedConcreteJet μ srcRep))
    (hOp : ∀ u (hu : forget u ∈ joinedDirichletEnergy test (joinedPhysicalModalTrace hab)),
      (∀ k, tests k u = 0) → ∀ q,
        rhs q (toSrc (A u)) = lhs q (forget u) + rhs q (P ⟨forget u, hu⟩))
    (hmem : ∀ v, forget (joinedConcreteJet μ rep v) ∈
      joinedDirichletEnergy test (joinedPhysicalModalTrace hab))
    (htest : ∀ v k, tests k (joinedConcreteJet μ rep v) = 0)
    (hA : ∀ v, A (joinedConcreteJet μ rep v) = joinedHigherSourceOf (joinedConcreteJet μ srcRep) v)
    (v : V) :
    forget (joinedConcreteJet μ rep v) = (H (toSrc (joinedConcreteJet μ srcRep v)) : Energy) := by
  have h := huniq (toSrc (joinedConcreteJet μ srcRep v)) ⟨_, hmem v⟩ fun q ↦ by
    have := hOp _ (hmem v) (htest v) q
    rw [hA, coe_joinedHigherSourceOf] at this
    exact this.symm
  rw [h]

/-- Sections 5.5 and 5.6, the concrete frozen inverse with `hmatch`, `htan` and `heq` discharged:
`hmatch` by uniqueness of the weak solution (`joinedConcreteJet_eq_inverse_of_unique`), `htan` by
commuting the tangential derivative `dt j` through the inverse, and `heq` from the shell equation
(`joinedShell_pointwise_recovery`). -/
theorem exists_seedJoinedFrozenInverse_of_modeIdentification [DecidableEq S] (hab : a < b)
    (test : J → Energy →L[ℝ] ℝ)
    (lhs : Collar → Energy →L[ℝ] ℝ) (rhs : Collar → Src →L[ℝ] ℝ)
    (H : Src →L[ℝ] joinedDirichletEnergy test (joinedPhysicalModalTrace hab))
    (P : joinedDirichletEnergy test (joinedPhysicalModalTrace hab) →L[ℝ] Src)
    (hweak : ∀ f q, lhs q (H f : Energy) + rhs q (P (H f)) = rhs q f)
    (huniq : ∀ f (u : joinedDirichletEnergy test (joinedPhysicalModalTrace hab)),
      (∀ q, lhs q (u : Energy) + rhs q (P u) = rhs q f) → H f = u)
    (rep : S → V →ₗ[ℝ] C(X, ℝ)) (srcRep : T → V →ₗ[ℝ] C(X, ℝ))
    (toSrc : JoinedChartSlots T μ →L[ℝ] Src)
    (forget : JoinedChartSlots S μ →L[ℝ] Energy) (tests : K → JoinedChartSlots S μ →L[ℝ] ℝ)
    (A : JoinedChartSlots S μ →ₗ[ℝ] joinedHigherSource (joinedConcreteJet μ srcRep))
    (hOp : ∀ u (hu : forget u ∈ joinedDirichletEnergy test (joinedPhysicalModalTrace hab)),
      (∀ k, tests k u = 0) → ∀ q,
        rhs q (toSrc (A u)) = lhs q (forget u) + rhs q (P ⟨forget u, hu⟩))
    (hsep : Function.Injective
      (fun f : joinedHigherSource (joinedConcreteJet μ srcRep) ↦ fun q ↦ rhs q (toSrc f)))
    (hmem : ∀ v, forget (joinedConcreteJet μ rep v) ∈
      joinedDirichletEnergy test (joinedPhysicalModalTrace hab))
    (htest : ∀ v k, tests k (joinedConcreteJet μ rep v) = 0)
    (hA : ∀ v, A (joinedConcreteJet μ rep v) = joinedHigherSourceOf (joinedConcreteJet μ srcRep) v)
    (order : S → ℕ)
    (dt : S → V →ₗ[ℝ] V) (rd : S → Energy →L[ℝ] Lp ℝ 2 μ)
    (ι : S → JoinedChartSlots T μ →L[ℝ] JoinedChartSlots T μ) {Cr Cι : ℝ}
    (hrd : ∀ j, ‖rd j‖ ≤ Cr) (hι : ∀ j, ‖ι j‖ ≤ Cι)
    (hread : ∀ j, order j = 0 → ∀ v,
      joinedConcreteJet μ rep v j = rd j (forget (joinedConcreteJet μ rep (dt j v))))
    (hcomm : ∀ j, order j = 0 → ∀ v,
      joinedConcreteJet μ srcRep (dt j v) = ι j (joinedConcreteJet μ srcRep v))
    (σ : S → T) (κ : S → Fin 4 → S) (hκ : ∀ j, 0 < order j → ∀ i, order (κ j i) < order j)
    (coef : S → X → OuterCoefficients) (fld : S → V → X → OuterFields ℝ) (pos tm : S → X → ℝ)
    {p₀ M : ℝ} (hp₀ : 0 < p₀) (hM : 0 ≤ M)
    (hprin : ∀ j, 0 < order j → ∀ x, p₀ ≤ (coef j x).P (pos j x))
    (hcoef : ∀ j, 0 < order j → ∀ x i, |shellLowerCoeff (coef j x) (pos j x) i| ≤ M)
    (hder : ∀ j, 0 < order j → ∀ v x,
      OuterHasDerivatives (coef j x) (fld j v x) (pos j x) (tm j x))
    (hop : ∀ j, 0 < order j → ∀ v x,
      (coef j x).operator (fld j v x) (pos j x) (tm j x) = srcRep (σ j) v x)
    (hnormal : ∀ j, 0 < order j → ∀ v x,
      rep j v x = deriv (fun y ↦ (fld j v x).U y (tm j x)) (pos j x))
    (hlower : ∀ j, 0 < order j → ∀ v x i,
      rep (κ j i) v x = shellLowerJet (fld j v x) (pos j x) (tm j x) i) :
    ∃ Gi : joinedHigherSource (joinedConcreteJet μ srcRep) →L[ℝ] JoinedChartSlots S μ,
      ‖Gi‖ ≤ seedJoinedRecoveryConstant order (max (Cr * ‖H‖ * ‖toSrc‖ * Cι) p₀⁻¹)
        (p₀⁻¹ * (4 * M)) ∧
      (∀ y, forget (Gi y) = (H (toSrc y) : Energy)) ∧
      (∀ y, A (Gi y) = y) ∧
      (∀ y, forget (Gi y) ∈ joinedDirichletEnergy test (joinedPhysicalModalTrace hab)) ∧
      (∀ y k, tests k (Gi y) = 0) := by
  have hmatch := joinedConcreteJet_eq_inverse_of_unique hab test lhs rhs H P huniq rep srcRep
    toSrc forget tests A hOp hmem htest hA
  let E := joinedDirichletEnergy test (joinedPhysicalModalTrace hab)
  let tan : S → JoinedChartSlots T μ →L[ℝ] Lp ℝ 2 μ := fun j ↦
    (rd j).comp ((E.subtypeL.comp H).comp (toSrc.comp (ι j)))
  have htan : ∀ j, order j = 0 → ∀ v,
      joinedConcreteJet μ rep v j = tan j (joinedConcreteJet μ srcRep v) := by
    intro j hj v
    rw [hread j hj v, hmatch, hcomm j hj v]
    rfl
  have hEH : ‖E.subtypeL.comp H‖ ≤ ‖H‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg H) fun y ↦ H.le_opNorm y
  have hC : ∀ j, ‖tan j‖ ≤ Cr * ‖H‖ * ‖toSrc‖ * Cι := by
    intro j
    have hCr : 0 ≤ Cr := (norm_nonneg _).trans (hrd j)
    have hCι : 0 ≤ Cι := (norm_nonneg _).trans (hι j)
    have h1 : ‖toSrc.comp (ι j)‖ ≤ ‖toSrc‖ * Cι :=
      (toSrc.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (hι j) (norm_nonneg _))
    have h2 : ‖(E.subtypeL.comp H).comp (toSrc.comp (ι j))‖ ≤ ‖H‖ * (‖toSrc‖ * Cι) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hEH h1 (norm_nonneg _) (norm_nonneg H))
    calc ‖tan j‖ ≤ ‖rd j‖ * ‖(E.subtypeL.comp H).comp (toSrc.comp (ι j))‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ Cr * (‖H‖ * (‖toSrc‖ * Cι)) :=
          mul_le_mul (hrd j) h2 (norm_nonneg _) hCr
      _ = Cr * ‖H‖ * ‖toSrc‖ * Cι := by ring
  have hprin' : ∀ j x, p₀ ≤ (if 0 < order j then (coef j x).P (pos j x) else p₀) := by
    intro j x
    split_ifs with hj
    · exact hprin j hj x
    · exact le_rfl
  have hc : ∀ j k x, |(if 0 < order j then
      joinedLowerSlotCoeff (κ j) (shellLowerCoeff (coef j x) (pos j x)) k else 0)| ≤ 4 * M := by
    intro j k x
    split_ifs with hj
    · simpa using abs_joinedLowerSlotCoeff_le (κ j) _ hM (hcoef j hj x) k
    · simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hM
  have heq : ∀ j, 0 < order j → ∀ v x,
      (if 0 < order j then (coef j x).P (pos j x) else p₀) * rep j v x =
        srcRep (σ j) v x - ∑ k ∈ Finset.univ.filter (fun k ↦ order k < order j),
          (if 0 < order j then
            joinedLowerSlotCoeff (κ j) (shellLowerCoeff (coef j x) (pos j x)) k else 0) *
            rep k v x := by
    intro j hj v x
    simp only [hj, ↓reduceIte]
    exact joinedShell_pointwise_recovery order j (κ j) (hκ j hj) (fun k ↦ rep k v x)
      (hder j hj v x) (hp₀.trans_le (hprin j hj x)) (hop j hj v x) (hnormal j hj v x)
      (hlower j hj v x)
  exact exists_seedJoinedFrozenInverse_of_concreteJets hab test lhs rhs H P hweak rep srcRep
    toSrc forget tests hmatch htest order tan htan σ
    (fun j x ↦ if 0 < order j then (coef j x).P (pos j x) else p₀)
    (fun j k x ↦ if 0 < order j then
      joinedLowerSlotCoeff (κ j) (shellLowerCoeff (coef j x) (pos j x)) k else 0)
    hp₀ (mul_nonneg (by norm_num) hM) hprin' hc hC heq A hOp hsep

end FrozenInverse

end NLW
