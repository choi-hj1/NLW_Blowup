module

public import NLW.Scalar.WeylLpExtraction
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

import Mathlib.Topology.PartitionOfUnity
import all NLW.Scalar.FreeFrequency
import all NLW.Scalar.WeylSmoothJetApproximation
import all NLW.Scalar.WeylJointExtraction
import all NLW.Scalar.WeylLpExtraction
import all NLW.Scalar.WeylPolynomialTests

/-! # Weyl tests on the joint slow variables and fast circle -/

public section

namespace NLW

open Filter Function Set MeasureTheory TopologicalSpace
open scoped ComplexConjugate FourierTransform SchwartzMap ContDiff InnerProductSpace Topology ComplexOrder

/-- The measurable sets of the fast circle are its Borel sets. -/
noncomputable instance : MeasurableSpace Circle := borel Circle

/-- The fast circle carries its Borel measurable structure. -/
instance : BorelSpace Circle := ⟨rfl⟩

/-- A real lift of the fast phase, reduced to the unit circle at each time. -/
@[expose] noncomputable def fastWeylCircle {T : Type*} (θ : T → ℝ) (t : T) : Circle :=
  (θ t : Real.Angle).toCircle

/-- A nonnegative angular weight enters a quadratic pairing through its square root. -/
@[expose] noncomputable def fastWeylWeightedState {T X : Type*}
    (a : T → ℝ) (u : T × X → ℂ) (x : T × X) : ℂ :=
  (Real.sqrt (a x.1) : ℂ) * u x

/-- A measurable time weight preserves joint measurability. -/
theorem measurable_fastWeylWeightedState {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
    {a : T → ℝ} {u : T × X → ℂ} (ha : Measurable a) (hu : Measurable u) :
    Measurable (fastWeylWeightedState a u) :=
  (Complex.continuous_ofReal.measurable.comp
    (Real.continuous_sqrt.measurable.comp (ha.comp measurable_fst))).mul hu

/-- Time multiplication commutes pointwise with the spatial Weyl integral. -/
theorem timeWeylShiftIntegral_fastWeylWeightedState {T : Type*} (ν : Measure Space)
    (q : T × Space × Space → ℂ) (a : T → ℝ) (u : T × Space → ℂ) (x : T × Space) :
    timeWeylShiftIntegral ν q (fastWeylWeightedState a u) x =
      (Real.sqrt (a x.1) : ℂ) * timeWeylShiftIntegral ν q u x := by
  unfold timeWeylShiftIntegral weylShiftIntegral
  simp only [fastWeylWeightedState, mul_left_comm, integral_const_mul]

/-- The weighted quadratic density equals the angular weight times the original density. -/
theorem timeWeylShiftIntegral_fastWeylWeightedState_mul_conj {T : Type*}
    (ν : Measure Space) (q : T × Space × Space → ℂ)
    (a : T → ℝ) (ha : ∀ t, 0 ≤ a t) (u : T × Space → ℂ) (x : T × Space) :
    timeWeylShiftIntegral ν q (fastWeylWeightedState a u) x *
      conj (fastWeylWeightedState a u x) =
      (a x.1 : ℂ) * (timeWeylShiftIntegral ν q u x * conj (u x)) := by
  rw [timeWeylShiftIntegral_fastWeylWeightedState, fastWeylWeightedState, map_mul,
    Complex.conj_ofReal]
  have hs : (↑(Real.sqrt (a x.1)) : ℂ) ^ 2 = (a x.1 : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (ha x.1)]
  linear_combination timeWeylShiftIntegral ν q u x * conj (u x) * hs

/-- A bounded nonnegative time weight preserves bounded-frequency escape. -/
theorem free_of_bounded_frequencies_fastWeylWeightedState
    {T : Type*} [MeasurableSpace T] {μ : Measure (T × Space)}
    {a : ℕ → T → ℝ} {u : ℕ → T × Space → ℂ} {C : ℝ}
    (ha : ∀ n, Measurable (a n)) (haC : ∀ n t, a n t ≤ C)
    (hu : ∀ n, Measurable (u n)) (hfree : free_of_bounded_frequencies μ u) :
    free_of_bounded_frequencies μ (fun n ↦ fastWeylWeightedState (a n) (u n)) := by
  have hnorm (n) (v : T × Space → ℂ) (x : T × Space) :
      ‖fastWeylWeightedState (a n) v x‖ ≤ Real.sqrt C * ‖v x‖ := by
    rw [fastWeylWeightedState, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (haC n x.1)) (norm_nonneg _)
  have hbound (n) (v : T × Space → ℂ) (hv : Measurable v) (hv₂ : MemLp v 2 μ) :=
    memLp_and_lpNorm_le_of_bound (measurable_fastWeylWeightedState (ha n) hv).aestronglyMeasurable
      hv₂ (Real.sqrt_nonneg C) (hnorm n v)
  obtain ⟨M, hM⟩ := hfree.2.1
  refine ⟨fun n ↦ (hbound n (u n) (hu n) (hfree.1 n)).1, ⟨Real.sqrt C * M, fun n ↦
    (hbound n (u n) (hu n) (hfree.1 n)).2.trans
      (mul_le_mul_of_nonneg_left (hM n) (Real.sqrt_nonneg C))⟩, fun R ↦ ?_⟩
  let S : Set (T × Space) := {x | japaneseBracket x.2 ≤ R}
  have hS : MeasurableSet S := measurableSet_bracket_le R
  have he (n) : S.indicator (fastWeylWeightedState (a n) (u n)) =
      fastWeylWeightedState (a n) (S.indicator (u n)) := by
    funext x
    by_cases hx : x ∈ S <;> simp [fastWeylWeightedState, hx]
  have hlim := (hfree.2.2 R).const_mul (Real.sqrt C)
  rw [mul_zero] at hlim
  refine squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ ?_) hlim
  rw [he]
  exact (hbound n _ ((hu n).indicator hS) ((hfree.1 n).indicator hS.nullMeasurableSet)).2


/-- Spatial localization in joint (L^2) is preserved by bounded time weights. -/
theorem tendsto_fastWeylWeightedState_localization
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    (κ : 𝓢(Space, ℂ)) {a : ℕ → T → ℝ} {u : ℕ → T × Space → ℂ} {C : ℝ}
    (ha : ∀ n, Measurable (a n)) (haC : ∀ n t, a n t ≤ C)
    (hum : ∀ n, Measurable (u n)) (hu : ∀ n, MemLp (u n) 2 (τ.prod volume))
    (hloc : Tendsto (fun n ↦ lpNorm (timeWeylShiftIntegral volume
      (fun w : T × Space × Space ↦ 𝓕 (κ : Space → ℂ) w.2.1) (u n) - u n)
      2 (τ.prod volume)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ lpNorm (timeWeylShiftIntegral volume
      (fun w : T × Space × Space ↦ 𝓕 (κ : Space → ℂ) w.2.1)
      (fastWeylWeightedState (a n) (u n)) - fastWeylWeightedState (a n) (u n))
      2 (τ.prod volume)) atTop (𝓝 0) := by
  let q (w : T × Space × Space) := 𝓕 (κ : Space → ℂ) w.2.1
  have hq : Measurable q := by
    simpa only [q, ← SchwartzMap.fourier_coe] using
      (𝓕 κ).continuous.measurable.comp measurable_snd.fst
  let e (n : ℕ) := timeWeylShiftIntegral volume q (u n) - u n
  have hem n : Measurable (e n) := (measurable_timeWeylShiftIntegral hq (hum n)).sub (hum n)
  have he n : MemLp (e n) 2 (τ.prod volume) := by
    have h := memLp_timeWeylShiftIntegral (ν := (volume : Measure Space))
      (A := fun z ↦ ‖(𝓕 κ) z‖) 0 0 hq (hum n)
      (.of_forall fun t ↦ .of_forall fun z ξ ↦ by
        simp only [q, ← SchwartzMap.fourier_coe, Real.rpow_zero, mul_one, le_refl])
      (by simpa only [sub_zero, abs_zero, add_zero, Real.rpow_zero, mul_one]
        using (𝓕 κ).integrable.norm)
      (C := ∫ z : Space, ‖(𝓕 κ) z‖)
      (integral_nonneg fun z ↦ norm_nonneg ((𝓕 κ) z)) (by simp)
      (by simpa only [spatialFourierWeight_zero] using hu n)
    have h' : MemLp (timeWeylShiftIntegral volume q (u n)) 2 (τ.prod volume) := by
      simpa only [sub_zero, spatialFourierWeight_zero] using h.1
    exact h'.sub (hu n)
  have hcomm (n : ℕ) :
      timeWeylShiftIntegral volume q (fastWeylWeightedState (a n) (u n)) -
        fastWeylWeightedState (a n) (u n) = fastWeylWeightedState (a n) (e n) := by
    funext x
    rw [Pi.sub_apply, timeWeylShiftIntegral_fastWeylWeightedState]
    simp only [e, fastWeylWeightedState, Pi.sub_apply, mul_sub]
  have hlim := hloc.const_mul (Real.sqrt C)
  rw [mul_zero] at hlim
  refine squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ ?_) hlim
  change lpNorm (timeWeylShiftIntegral volume q (fastWeylWeightedState (a n) (u n)) -
    fastWeylWeightedState (a n) (u n)) 2 (τ.prod volume) ≤ _
  rw [hcomm]
  exact (memLp_and_lpNorm_le_of_bound
    (measurable_fastWeylWeightedState (ha n) (hem n)).aestronglyMeasurable (he n)
    (Real.sqrt_nonneg C) fun x ↦ by
      rw [fastWeylWeightedState, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (haC n x.1)) (norm_nonneg _)).2

/-- The slow compactified coordinates paired with the actual unit-circle phase. -/
abbrev FastWeylTestAmbient := Circle × WeylTestAmbient

/-- The real joint pairing evaluates the angle at the same time as the slow phase.
The spatial metric continues to depend only on the slow phase. -/
@[expose] noncomputable def evaluatedFastWeylPairing
    {T : Type*} [MeasurableSpace T] (τ : Measure T)
    (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (χ ρ : Space → ℝ)
    (Q : FastWeylTestAmbient → ℝ) (θ : T → Circle) (p : T → WeylPhaseAmbient)
    (H N : T → ℝ) (u : T × Space → ℂ) : ℝ :=
  evaluatedWeylPairing τ (fun x : (Circle × WeylPhaseAmbient) × Space ↦ B (x.1.2, x.2))
    χ ρ (fun x ↦ Q (x.1.1, x.1.2, x.2)) (fun t ↦ (θ t, p t)) H N u

/-- A nonnegative separated angular probe is realized by the same square-root
weight on both factors of the Weyl density. -/
theorem evaluatedFastWeylPairing_separated
    {T : Type*} [MeasurableSpace T] (τ : Measure T)
    (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (χ ρ : Space → ℝ)
    (q : WeylTestAmbient → ℝ) (a : Circle → ℝ) (ha : ∀ z, 0 ≤ a z)
    (θ : T → Circle) (p : T → WeylPhaseAmbient) (H N : T → ℝ) (u : T × Space → ℂ) :
    evaluatedFastWeylPairing τ B χ ρ (fun x ↦ a x.1 * q x.2) θ p H N u =
      evaluatedWeylPairing τ B χ ρ q p H N (fastWeylWeightedState (a ∘ θ) u) := by
  unfold evaluatedFastWeylPairing evaluatedWeylPairing
  congr 1
  apply integral_congr_ae
  refine .of_forall fun x ↦ ?_
  dsimp only
  rw [timeWeylShiftIntegral_fastWeylWeightedState_mul_conj _ _ (a ∘ θ) (fun t ↦ ha (θ t)), ← mul_assoc]
  congr 1
  unfold timeWeylShiftIntegral weylShiftIntegral
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun z ↦ ?_
  dsimp only
  rw [← mul_assoc]
  congr 1
  unfold compactWeylTestWithDirection compactWeylTest twoScaleCoordinates
  simp only [Complex.ofReal_mul, Real.fourier_eq, Function.comp_apply]
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun y ↦ by
    simp only [Circle.smul_def, smul_eq_mul]
    ring


/-- The fast phase on the unit circle is measurable whenever its real lift is measurable. -/
theorem measurable_fastWeylCircle {T : Type*} [MeasurableSpace T]
    {θ : T → ℝ} (hθ : Measurable θ) : Measurable (fastWeylCircle θ) :=
  Circle.exp.continuous.measurable.comp hθ

/-- The four Fourier polarizations commute with the same time weight. -/
theorem weylLpPolarization_fastWeylWeightedState
    {T X : Type*} (a : T → ℝ) (u v : T × X → ℂ) (j : Fin 4) :
    weylLpPolarization (fastWeylWeightedState a u) (fastWeylWeightedState a v) j =
      fastWeylWeightedState a (weylLpPolarization u v j) := by
  funext x
  fin_cases j <;> simp [weylLpPolarization, fastWeylWeightedState, mul_add, mul_left_comm]

/-- A finite continuous partition of unity on the fast circle with any prescribed
positive bound on the distance between a point of nonzero weight and its sample. -/
theorem exists_fastWeylCircle_partition {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (z : Fin m → Circle) (a : Fin m → C(Circle, ℝ)),
      (∀ x, ∑ i, a i x = 1) ∧
      (∀ i x, a i x ∈ Icc (0 : ℝ) 1) ∧
      ∀ i x, a i x ≠ 0 → dist x (z i) < ε := by
  classical
  obtain ⟨s, hs⟩ := (isCompact_univ : IsCompact (univ : Set Circle)).elim_finite_subcover
    (fun z ↦ Metric.ball z ε) (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ mem_iUnion.2 ⟨x, Metric.mem_ball_self hε⟩)
  let e := Fintype.equivFin (↑s : Type)
  let z (i : Fin (Fintype.card (↑s : Type))) : Circle := (e.symm i).val
  have hcover : (univ : Set Circle) ⊆ ⋃ i, Metric.ball (z i) ε := by
    intro x hx
    obtain ⟨y, hy⟩ := mem_iUnion.1 (hs hx)
    obtain ⟨hys, hxy⟩ := mem_iUnion.1 hy
    refine mem_iUnion.2 ⟨e ⟨y, hys⟩, ?_⟩
    simpa only [z, Equiv.symm_apply_apply] using hxy
  obtain ⟨a, hsupp, hsum, hw, _⟩ :=
    exists_continuous_sum_one_of_isOpen_isCompact
      (fun i ↦ Metric.isOpen_ball (x := z i) (ε := ε)) isCompact_univ hcover
  refine ⟨_, z, a, fun x ↦ ?_, hw, fun i x hx ↦ hsupp i (subset_closure hx)⟩
  simpa only [Finset.sum_apply, Pi.one_apply] using hsum (mem_univ x)

/-- Sampling a continuous normed-space-valued family with a positive circle
partition approximates the family uniformly. This applies to a family of spatial jets. -/
theorem exists_fastWeylCircle_partition_approximation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : C(Circle, E)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (z : Fin m → Circle) (a : Fin m → C(Circle, ℝ)),
      (∀ x, ∑ i, a i x = 1) ∧ (∀ i x, a i x ∈ Icc (0 : ℝ) 1) ∧
      ∀ x, ‖(∑ i, a i x • f (z i)) - f x‖ ≤ ε := by
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous f.continuous) ε hε
  obtain ⟨m, z, a, hsum, ha, hnear⟩ := exists_fastWeylCircle_partition hδ
  refine ⟨m, z, a, hsum, ha, fun x ↦ ?_⟩
  have he : (∑ i, a i x • f (z i)) - f x = ∑ i, a i x • (f (z i) - f x) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum x, one_smul]
  rw [he]
  calc
    _ ≤ ∑ i, ‖a i x • (f (z i) - f x)‖ := norm_sum_le _ _
    _ ≤ ∑ i, a i x * ε := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_of_nonneg (ha i x).1]
      by_cases hi : a i x = 0
      · simp only [hi, zero_mul]
        exact le_rfl
      · apply mul_le_mul_of_nonneg_left _ (ha i x).1
        rw [← dist_eq_norm]
        exact (hclose (by rw [dist_comm]; exact hnear i x hi)).le
    _ = ε := by rw [← Finset.sum_mul, hsum x, one_mul]


/-- For a countable family of nonnegative continuous angle weights, one
subsequence yields all four polarization measures of every weighted pairing. -/
theorem exists_diagonal_fastWeyl_weighted_matrix_measures
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {r R c ε Rρ : ℝ}
    (hXS : weylPolynomialTestSet r (Metric.closedBall 0 1) ⊆ weylPolynomialBox R)
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    (hc : 0 < c) (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχ₀ : ∀ y, 0 ≤ χ y)
    (hχK : tsupport χ ⊆ Metric.closedBall 0 r) (hρ : ContDiff ℝ ∞ ρ)
    (hρb : ∀ ξ, |ρ ξ| ≤ 1) (hε : 0 < ε) (hRρ : 0 ≤ Rρ)
    (hlo : ∀ ξ, ‖ξ‖ < ε → ρ ξ = 0) (hhi : ∀ ξ, Rρ ≤ ‖ξ‖ → ρ ξ = 1)
    {p : ℕ → T → WeylPhaseAmbient} {H N : ℕ → T → ℝ}
    (hp : ∀ n, Measurable (p n)) (hpA : ∀ n s, p n s ∈ weylPhaseTorus)
    (hHm : ∀ n, Measurable (H n)) (hH : ∀ n s, 0 ≤ H n s)
    (hNm : ∀ n, Measurable (N n)) (hN : ∀ n s, 0 < N n s)
    (κ : 𝓢(Space, ℂ)) (hκ : ∀ y, κ y = (χ y : ℂ))
    {θ : ℕ → T → Circle} (hθ : ∀ n, Measurable (θ n))
    (a : ℕ → C(Circle, ℝ)) (ha : ∀ k z, a k z ∈ Icc (0 : ℝ) 1)
    {u v : ℕ → T × Space → ℂ} (hum : ∀ n, Measurable (u n)) (hvm : ∀ n, Measurable (v n))
    (hu : free_of_bounded_frequencies (τ.prod volume) u)
    (hv : free_of_bounded_frequencies (τ.prod volume) v)
    (hloc : ∀ j : Fin 2,
      let f := (![u, v] : Fin 2 → ℕ → T × Space → ℂ) j
      Tendsto (fun n ↦ lpNorm (timeWeylShiftIntegral volume
        (fun w : T × Space × Space ↦ 𝓕 (κ : Space → ℂ) w.2.1) (f n) - f n)
        2 (τ.prod volume)) atTop (𝓝 0)) :
    let X := weylPolynomialTestSet r (Metric.closedBall 0 1)
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ k : ℕ,
      ∃ (μ : Fin 4 → Measure X) (E : ℝ), 0 ≤ E ∧
        (∀ j, IsFiniteMeasure (μ j)) ∧ (∀ j, (μ j).Regular) ∧
        (∀ s, MeasurableSet s → (weylMatrixMeasure μ s).PosSemidef) ∧
        (Matrix.trace (weylMatrixMeasure μ univ)).re = E ∧
        Tendsto (fun n ↦ lpNorm (fastWeylWeightedState (a k ∘ θ (σ n)) (u (σ n)))
            2 (τ.prod volume) ^ 2 +
          lpNorm (fastWeylWeightedState (a k ∘ θ (σ n)) (v (σ n)))
            2 (τ.prod volume) ^ 2) atTop (𝓝 E) ∧
        ∀ j {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
          Tendsto (fun n ↦ evaluatedFastWeylPairing τ B χ ρ (fun x ↦ a k x.1 * q x.2)
            (θ (σ n)) (p (σ n)) (H (σ n)) (N (σ n))
            (weylLpPolarization (u (σ n)) (v (σ n)) j)) atTop
            (𝓝 (∫ x : X, q x ∂μ j)) := by
  intro X
  let b (k n : ℕ) := a k ∘ θ n
  have hbm k n : Measurable (b k n) :=
    (a k).continuous.measurable.comp (hθ n)
  have hb₁ k n t : b k n t ≤ 1 := (ha k (θ n t)).2
  let U (k n : ℕ) := fastWeylWeightedState (b k n) (u n)
  let V (k n : ℕ) := fastWeylWeightedState (b k n) (v n)
  have hUm k n : Measurable (U k n) := measurable_fastWeylWeightedState (hbm k n) (hum n)
  have hVm k n : Measurable (V k n) := measurable_fastWeylWeightedState (hbm k n) (hvm n)
  have hU k : free_of_bounded_frequencies (τ.prod volume) (U k) :=
    free_of_bounded_frequencies_fastWeylWeightedState (hbm k) (hb₁ k) hum hu
  have hV k : free_of_bounded_frequencies (τ.prod volume) (V k) :=
    free_of_bounded_frequencies_fastWeylWeightedState (hbm k) (hb₁ k) hvm hv
  have hl (k : ℕ) (j : Fin 2) :
      let f := (![U k, V k] : Fin 2 → ℕ → T × Space → ℂ) j
      Tendsto (fun n ↦ lpNorm (timeWeylShiftIntegral volume
        (fun w : T × Space × Space ↦ 𝓕 (κ : Space → ℂ) w.2.1) (f n) - f n)
        2 (τ.prod volume)) atTop (𝓝 0) := by
    fin_cases j
    · exact tendsto_fastWeylWeightedState_localization κ (hbm k) (hb₁ k) hum hu.1 (hloc 0)
    · exact tendsto_fastWeylWeightedState_localization κ (hbm k) (hb₁ k) hvm hv.1 (hloc 1)
  obtain ⟨σ, hσ, h⟩ := exists_diagonal_weylLp_matrix_measures
    hXS hc hEll hB (fun _ ↦ hχ) (fun _ ↦ hχ₀) (fun _ ↦ hχK) (fun _ ↦ hρ)
    (fun _ ↦ hρb) (fun _ ↦ hε) (fun _ ↦ hRρ) (fun _ ↦ hlo) (fun _ ↦ hhi)
    hp hpA hHm hH hNm hN (fun _ ↦ κ) (fun _ ↦ hκ) hUm hVm hU hV hl
  refine ⟨σ, hσ, fun k ↦ ?_⟩
  obtain ⟨μ, E, hE, hfin, hreg, hPSD, hmass, hEn, hlim⟩ := h k
  refine ⟨μ, E, hE, hfin, hreg, hPSD, hmass, hEn, fun j q hq ↦ ?_⟩
  refine (hlim j hq).congr fun n ↦ ?_
  rw [evaluatedFastWeylPairing_separated _ _ _ _ _ _ (fun z ↦ (ha k z).1)]
  rw [show U k (σ n) = fastWeylWeightedState (b k (σ n)) (u (σ n)) from rfl,
    show V k (σ n) = fastWeylWeightedState (b k (σ n)) (v (σ n)) from rfl,
    weylLpPolarization_fastWeylWeightedState]


/-- The real trace pairing with a fast-angle-dependent matrix probe. -/
@[expose] noncomputable def evaluatedFastWeylMatrixPairing
    {T : Type*} [MeasurableSpace T] (τ : Measure T)
    (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (χ ρ : Space → ℝ)
    (Q : FastWeylTestAmbient → Matrix (Fin 2) (Fin 2) ℂ)
    (θ : T → Circle) (p : T → WeylPhaseAmbient) (H N : T → ℝ) (u v : T × Space → ℂ) : ℝ :=
  ∑ j, evaluatedFastWeylPairing τ B χ ρ (weylMatrixTraceProbe Q j) θ p H N
    (weylLpPolarization u v j)

/-- Scalar convergence on a common subsequence gives joint matrix trace convergence,
including when the probe is the principal frozen covariance symbol. -/
theorem tendsto_evaluatedFastWeylMatrixPairing
    {T : Type*} [MeasurableSpace T] {τ : Measure T} {X : Set WeylTestAmbient}
    (μ : Fin 4 → Measure (Circle × X))
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    {θ : ℕ → T → Circle} {p : ℕ → T → WeylPhaseAmbient} {H N : ℕ → T → ℝ}
    {u v : ℕ → T × Space → ℂ}
    (Q : FastWeylTestAmbient → Matrix (Fin 2) (Fin 2) ℂ)
    (hlim : ∀ j, Tendsto (fun n ↦ evaluatedFastWeylPairing τ B χ ρ
      (weylMatrixTraceProbe Q j) (θ n) (p n) (H n) (N n)
      (weylLpPolarization (u n) (v n) j)) atTop
      (𝓝 (∫ x : Circle × X, weylMatrixTraceProbe Q j (x.1, x.2) ∂μ j))) :
    Tendsto (fun n ↦ evaluatedFastWeylMatrixPairing τ B χ ρ Q
      (θ n) (p n) (H n) (N n) (u n) (v n)) atTop
      (𝓝 (weylMatrixMeasureTraceIntegral μ (fun x : Circle × X ↦ Q (x.1, x.2)))) :=
  tendsto_finsetSum Finset.univ fun j _ ↦ hlim j


private noncomputable def fastWeylSymbol {T : Type*}
    (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (χ ρ : Space → ℝ)
    (q : FastWeylTestAmbient → ℝ) (θ : T → Circle) (p : T → WeylPhaseAmbient)
    (H N : T → ℝ) (t : T) (ξ : Space) : Space → ℂ :=
  smoothWeylSymbol B χ ρ (fun x ↦ q (θ t, x)) p H N t ξ

private noncomputable def fastWeylAmplitude {T : Type*}
    (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (χ ρ : Space → ℝ)
    (q : FastWeylTestAmbient → ℝ) (θ : T → Circle) (p : T → WeylPhaseAmbient)
    (H N : T → ℝ) (w : T × Space × Space) : ℂ :=
  𝓕 (fastWeylSymbol B χ ρ q θ p H N w.1 w.2.2) w.2.1

private theorem exists_fastWeylPairing_bounds
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {S : Set WeylTestAmbient} (hS : IsCompact S) {r c : ℝ}
    (hXS : weylPolynomialTestSet r (Metric.closedBall 0 1) ⊆ S)
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    (hc : 0 < c) (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ)
    (hχK : tsupport χ ⊆ Metric.closedBall 0 r)
    (hρ : Measurable ρ) (hρb : ∀ ξ, |ρ ξ| ≤ 1) :
    ∃ C ≥ 0, ∀ (q : FastWeylTestAmbient → ℝ), Measurable q →
      (∀ z, ContDiff ℝ ∞ (fun x ↦ q (z, x))) → ∀ M ≥ 0,
      (∀ z, ∀ j ≤ 8, ∀ x ∈ S, ‖iteratedFDeriv ℝ j (fun y ↦ q (z, y)) x‖ ≤ M) →
      ∀ {θ : T → Circle}, Measurable θ →
      ∀ {p : T → WeylPhaseAmbient} {H N : T → ℝ}, Measurable p →
      (∀ t, p t ∈ weylPhaseTorus) → Measurable H → (∀ t, 0 ≤ H t) →
      Measurable N → (∀ t, 0 < N t) →
      ∀ {u : T × Space → ℂ}, Measurable u → MemLp u 2 (τ.prod volume) →
      let a := fastWeylAmplitude B χ ρ q θ p H N
      (‖evaluatedFastWeylPairing τ B χ ρ q θ p H N u‖ ≤ C * M * lpNorm u 2 (τ.prod volume) ^ 2) ∧
      MemLp (timeWeylShiftIntegral volume a u) 2 (τ.prod volume) ∧
      (∀ t ξ, Integrable (fastWeylSymbol B χ ρ q θ p H N t ξ)) ∧
      (∀ᵐ x ∂(τ.prod volume),
        Integrable (fun z ↦ a (x.1, z, x.2 - (1 / 2 : ℝ) • z) * u (x.1, x.2 - z))) := by
  let K : Set Space := Metric.closedBall 0 r
  have hK : IsCompact K := isCompact_closedBall _ _
  let χc (y : Space) : ℂ := χ y
  let ρc (ξ : Space) : ℂ := (ρ ξ : ℂ) ^ 2
  have hχc : ContDiff ℝ ∞ χc := Complex.ofRealCLM.contDiff.comp hχ
  have hχcK : tsupport χc ⊆ K := by
    apply subset_trans _ hχK
    apply closure_mono
    intro y hy hz
    exact hy (by simp [χc, hz])
  have hρc (ξ : Space) : ‖ρc ξ‖ ≤ 1 := by
    simp only [ρc, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hρb ξ) 2
  obtain ⟨D, hD, hj⟩ := exists_uniform_spatial_jet_weylSmoothTest
    hS hXS hc hEll hB hχc hχcK hρc
  let W (z : Space) := compactFourierDecayConstant 4 K * japaneseBracket z ^ (-8 : ℤ)
  have hW (z : Space) : 0 ≤ W z := by
    apply mul_nonneg _ (zpow_nonneg (japaneseBracket_pos z).le _)
    unfold compactFourierDecayConstant
    positivity
  let J := ∫ z : Space, W z
  have hI : 0 ≤ J := integral_nonneg hW
  refine ⟨J * D, mul_nonneg hI hD, ?_⟩
  intro q hqm hq M hM₀ hM θ hθ p H N hp hpA hHm hH hNm hN u hu hu₂
  let Q (x : FastWeylTestAmbient) : ℂ := q x
  let f := fastWeylSymbol B χ ρ q θ p H N
  have hQ (z : Circle) : ContDiff ℝ ∞ (fun x ↦ Q (z, x)) :=
    Complex.ofRealCLM.contDiff.comp (hq z)
  have hf : Measurable (fun w : (T × Space) × Space ↦ f w.1.1 w.1.2 w.2) := by
    have hχm := hχc.continuous.measurable
    have hQm : Measurable Q := Complex.continuous_ofReal.measurable.comp hqm
    have hθm : Measurable (fun w : (T × Space) × Space ↦ θ w.1.1) := hθ.comp measurable_fst.fst
    have hρm : Measurable ρc := (Complex.continuous_ofReal.measurable.comp hρ).pow_const 2
    have hbe : Continuous (fun w : (WeylPhaseAmbient × Space) × Space ↦ B w.1 w.2) :=
      (hB.continuous.comp continuous_fst).clm_apply continuous_snd
    have hb := hbe.measurable.comp
      (((hp.comp measurable_fst.fst).prodMk measurable_snd).prodMk measurable_fst.snd)
    have hq : Measurable (fun w : (T × Space) × Space ↦
        Real.sqrt (1 + ⟪w.1.2, B (p w.1.1, w.2) w.1.2⟫_ℝ)) :=
      Real.continuous_sqrt.measurable.comp (measurable_const.add
        (continuous_inner.measurable.comp (measurable_fst.snd.prodMk hb)))
    change Measurable (fun w : (T × Space) × Space ↦
      compactWeylTestWithDirection B χc ρc (fun x ↦ Q (θ w.1.1, x)) (p w.1.1) (H w.1.1) (N w.1.1) w.1.2 w.2)
    unfold compactWeylTestWithDirection compactWeylTest twoScaleCoordinates
    fun_prop
  have hs (t : T) (ξ : Space) : ContDiff ℝ 8 (f t ξ) := by
    have hb : ContDiff ℝ ∞ (fun y ↦ B (p t, y) ξ) :=
      (hB.comp (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const
    have hq : ContDiff ℝ ∞ (fun y ↦ 1 + ⟪ξ, B (p t, y) ξ⟫_ℝ) :=
      contDiff_const.add (contDiff_const.inner ℝ hb)
    have hell (y : Space) : 0 ≤ ⟪ξ, B (p t, y) ξ⟫_ℝ :=
      (mul_nonneg hc.le (sq_nonneg ‖ξ‖)).trans (hEll (p t) (hpA t) y ξ)
    have hlen := hq.sqrt (fun y ↦ (show 0 < 1 + ⟪ξ, B (p t, y) ξ⟫_ℝ from
      add_pos_of_pos_of_nonneg zero_lt_one (hell y)).ne')
    let k (y : Space) := H t * Real.sqrt (1 + ⟪ξ, B (p t, y) ξ⟫_ℝ)
    have hk : ContDiff ℝ ∞ k := contDiff_const.mul hlen
    have hkn (y : Space) : 0 ≤ k y := mul_nonneg (hH t) (Real.sqrt_nonneg _)
    have hl : ContDiff ℝ ∞ (fun y ↦ k y / N t) := hk.div_const _
    have hln (y : Space) : 0 ≤ k y / N t := div_nonneg (hkn y) (hN t).le
    have hscale₁ := hk.div (contDiff_const.add hk)
      (fun y ↦ (add_pos_of_pos_of_nonneg zero_lt_one (hkn y)).ne')
    have hscale₂ := hl.div (contDiff_const.add hl)
      (fun y ↦ (add_pos_of_pos_of_nonneg zero_lt_one (hln y)).ne')
    have hF : ContDiff ℝ ∞ (f t ξ) :=
      contDiff_const.mul (hχc.mul ((hQ (θ t)).comp (contDiff_const.prodMk
        (contDiff_id.prodMk (contDiff_const.prodMk (hscale₁.prodMk hscale₂))))))
    exact hF.of_le (by simp)
  have hsf (t : T) (ξ : Space) : tsupport (f t ξ) ⊆ K :=
    (tsupport_mul_subset_right.trans tsupport_mul_subset_left).trans hχcK
  have hb (t : T) (ξ : Space) (j : ℕ) (hle : j ≤ 8) (y : Space) :
      ‖iteratedFDeriv ℝ j (f t ξ) y‖ ≤ D * M :=
    hj (fun x ↦ q (θ t, x)) (hq (θ t)) M hM₀ (hM (θ t)) (p t) (hpA t) (H t) (hH t) (N t) (hN t) ξ j hle y
  let a := fastWeylAmplitude B χ ρ q θ p H N
  have hV := memLp_timeWeylShiftIntegral_of_uniform_spatial_jet hK
    (mul_nonneg hD hM₀) hf hs hsf hb hu hu₂
  have hfactor : (∫ z : Space, compactFourierDecayConstant 4 K * (D * M) *
      japaneseBracket z ^ (-8 : ℤ)) = J * (D * M) := by
    change _ = (∫ z : Space, W z) * (D * M)
    rw [← integral_mul_const]
    apply integral_congr_ae
    exact .of_forall fun z ↦ by dsimp [W]; ring
  change MemLp (timeWeylShiftIntegral volume a u) 2 (τ.prod volume) ∧
    lpNorm (timeWeylShiftIntegral volume a u) 2 (τ.prod volume) ≤
      (∫ z : Space, compactFourierDecayConstant 4 K * (D * M) *
        japaneseBracket z ^ (-8 : ℤ)) * lpNorm u 2 (τ.prod volume) at hV
  rw [hfactor] at hV
  have hfi (t : T) (ξ : Space) : Integrable (f t ξ) :=
    (hs t ξ).continuous.integrable_of_hasCompactSupport
      (hK.of_isClosed_subset isClosed_closure (hsf t ξ))
  have hae := ae_integrable_timeWeylShiftKernel_of_spatial_jets hK
    (mul_nonneg hD hM₀) hf hs hsf hb hu hu₂
  refine ⟨?_, hV.1, hfi, hae⟩
  rw [Real.norm_eq_abs, evaluatedFastWeylPairing, evaluatedWeylPairing]
  exact (abs_re_integral_mul_conj_le hV.1 hu₂).trans
    ((mul_le_mul_of_nonneg_right hV.2 lpNorm_nonneg).trans_eq (by ring))


/-- A fixed sequence of positive circle partitions approximates the joint probe
uniformly in its slow jets on a compact set. -/
theorem tendsto_fastWeylCircle_partition_jets
    {S : Set WeylTestAmbient} (hS : IsCompact S)
    {Q : FastWeylTestAmbient → ℝ}
    (hQ : ∀ z, ContDiff ℝ ∞ (fun x ↦ Q (z, x)))
    (hjet : ∀ j ≤ 8, ContinuousOn (fun w : FastWeylTestAmbient ↦
      iteratedFDeriv ℝ j (fun x ↦ Q (w.1, x)) w.2) (univ ×ˢ S))
    {m : ℕ → ℕ} (z : ∀ n, Fin (m n) → Circle)
    (a : ∀ n, Fin (m n) → C(Circle, ℝ))
    (hsum : ∀ n x, ∑ i, a n i x = 1)
    (ha : ∀ n i x, 0 ≤ a n i x)
    (hnear : ∀ n i x, a n i x ≠ 0 → dist x (z n i) < 1 / ((n : ℝ) + 1)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x : Circle, ∀ j ≤ 8, ∀ y ∈ S,
      ‖iteratedFDeriv ℝ j (fun t ↦ ∑ i, a n i x * Q (z n i, t)) y -
        iteratedFDeriv ℝ j (fun t ↦ Q (x, t)) y‖ ≤ ε := by
  intro ε hε
  have hδ (j : Fin 9) : ∃ δ > 0, ∀ x z : Circle, dist x z < δ → ∀ y ∈ S,
      ‖iteratedFDeriv ℝ (j : ℕ) (fun t ↦ Q (z, t)) y -
        iteratedFDeriv ℝ (j : ℕ) (fun t ↦ Q (x, t)) y‖ < ε := by
    obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp
      ((isCompact_univ.prod hS).uniformContinuousOn_of_continuous
        (hjet j (Nat.le_of_lt_succ j.isLt))) ε hε
    refine ⟨δ, hδ, fun x z hx y hy ↦ ?_⟩
    rw [← dist_eq_norm]
    exact hclose (z, y) ⟨mem_univ _, hy⟩ (x, y) ⟨mem_univ _, hy⟩
      (by simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm z x] using hx)
  choose δ hδ hδclose using hδ
  have hdec : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hd : ∀ᶠ n : ℕ in atTop, ∀ j : Fin 9, 1 / ((n : ℝ) + 1) < δ j :=
    (Filter.eventually_all).2 fun j ↦ hdec.eventually_lt_const (hδ j)
  filter_upwards [hd] with n hn
  intro x j hj y hy
  let F (z : Circle) := iteratedFDeriv ℝ j (fun t ↦ Q (z, t)) y
  have he : iteratedFDeriv ℝ j (fun t ↦ ∑ i, a n i x * Q (z n i, t)) y =
      ∑ i, a n i x • F (z n i) := by
    rw [iteratedFDeriv_fun_sum_apply]
    · apply Finset.sum_congr rfl
      intro i _
      exact iteratedFDeriv_const_smul_apply (a := a n i x) ((hQ (z n i)).contDiffAt.of_le (by simp))
    · intro i _
      exact (contDiff_const.mul (hQ (z n i))).contDiffAt.of_le (by simp)
  rw [he]
  change ‖(∑ i, a n i x • F (z n i)) - F x‖ ≤ ε
  rw [show (∑ i, a n i x • F (z n i)) - F x = ∑ i, a n i x • (F (z n i) - F x) by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum n x, one_smul]]
  calc
    _ ≤ ∑ i, ‖a n i x • (F (z n i) - F x)‖ := norm_sum_le _ _
    _ ≤ ∑ i, a n i x * ε := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_of_nonneg (ha n i x)]
      by_cases hi : a n i x = 0
      · simp only [hi, zero_mul, le_refl]
      · refine mul_le_mul_of_nonneg_left ?_ (ha n i x)
        exact (hδclose ⟨j, Nat.lt_succ_of_le hj⟩ _ _ ((hnear n i x hi).trans
          (hn ⟨j, Nat.lt_succ_of_le hj⟩)) y hy).le
    _ = ε := by rw [← Finset.sum_mul, hsum n x, one_mul]


/-- A uniformly small error in the slow jets gives a uniformly small error in
the joint pairings, even though the angular parameter varies with time. -/
theorem exists_bound_sub_evaluatedFastWeylPairing
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {S : Set WeylTestAmbient} (hS : IsCompact S) {r c : ℝ}
    (hXS : weylPolynomialTestSet r (Metric.closedBall 0 1) ⊆ S)
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    (hc : 0 < c) (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ)
    (hχK : tsupport χ ⊆ Metric.closedBall 0 r)
    (hρ : Measurable ρ) (hρb : ∀ ξ, |ρ ξ| ≤ 1) :
    ∃ C ≥ 0, ∀ (q q' : FastWeylTestAmbient → ℝ), Continuous q → Continuous q' →
      (∀ z, ContDiff ℝ ∞ (fun x ↦ q (z, x))) →
      (∀ z, ContDiff ℝ ∞ (fun x ↦ q' (z, x))) →
      (∀ j ≤ 8, ContinuousOn (fun w : FastWeylTestAmbient ↦
        iteratedFDeriv ℝ j (fun x ↦ q (w.1, x)) w.2) (univ ×ˢ S)) →
      (∀ j ≤ 8, ContinuousOn (fun w : FastWeylTestAmbient ↦
        iteratedFDeriv ℝ j (fun x ↦ q' (w.1, x)) w.2) (univ ×ˢ S)) →
      ∀ M ≥ 0, (∀ z, ∀ j ≤ 8, ∀ x ∈ S,
        ‖iteratedFDeriv ℝ j (fun y ↦ q (z, y)) x -
          iteratedFDeriv ℝ j (fun y ↦ q' (z, y)) x‖ ≤ M) →
      ∀ {θ : T → Circle}, Measurable θ →
      ∀ {p : T → WeylPhaseAmbient} {H N : T → ℝ}, Measurable p →
      (∀ t, p t ∈ weylPhaseTorus) → Measurable H → (∀ t, 0 ≤ H t) →
      Measurable N → (∀ t, 0 < N t) →
      ∀ {u : T × Space → ℂ}, Measurable u → MemLp u 2 (τ.prod volume) →
      ‖evaluatedFastWeylPairing τ B χ ρ q θ p H N u -
        evaluatedFastWeylPairing τ B χ ρ q' θ p H N u‖ ≤ C * M * lpNorm u 2 (τ.prod volume) ^ 2 := by
  obtain ⟨C, hC, hb⟩ := exists_fastWeylPairing_bounds (τ := τ) hS hXS hc hEll hB hχ hχK hρ hρb
  refine ⟨C, hC, fun q q' hqm hq'm hq hq' hj hj' M hM₀ hM θ hθ p H N hp hpA hHm hH hNm hN u hu hu₂ ↦ ?_⟩
  have hbound (f : FastWeylTestAmbient → ℝ)
      (h : ∀ j ≤ 8, ContinuousOn (fun w : FastWeylTestAmbient ↦
        iteratedFDeriv ℝ j (fun x ↦ f (w.1, x)) w.2) (univ ×ˢ S)) :
      ∃ A ≥ 0, ∀ z, ∀ j ≤ 8, ∀ x ∈ S, ‖iteratedFDeriv ℝ j (fun y ↦ f (z, y)) x‖ ≤ A := by
    have hf (j : Fin 9) := ((isCompact_univ : IsCompact (univ : Set Circle)).prod hS)
      |>.exists_bound_of_continuousOn (h j (Nat.le_of_lt_succ j.isLt))
    choose b hb using hf
    refine ⟨∑ j, max (b j) 0, Finset.sum_nonneg fun j _ ↦ le_max_right _ _, fun z j hj x hx ↦ ?_⟩
    let i : Fin 9 := ⟨j, Nat.lt_succ_of_le hj⟩
    exact ((hb i (z, x) ⟨mem_univ _, hx⟩).trans (le_max_left _ _)).trans
      (Finset.single_le_sum (fun k _ ↦ le_max_right (b k) 0) (Finset.mem_univ i))
  obtain ⟨A, hA, hqA⟩ := hbound q hj
  obtain ⟨A', hA', hqA'⟩ := hbound q' hj'
  have h₁ := hb q hqm.measurable hq A hA hqA hθ hp hpA hHm hH hNm hN hu hu₂
  have h₂ := hb q' hq'm.measurable hq' A' hA' hqA' hθ hp hpA hHm hH hNm hN hu hu₂
  have hsub (z : Circle) (j : ℕ) (hj : j ≤ 8) (x : WeylTestAmbient) (hx : x ∈ S) :
      ‖iteratedFDeriv ℝ j (fun y ↦ (q - q') (z, y)) x‖ ≤ M := by
    change ‖iteratedFDeriv ℝ j ((fun y ↦ q (z, y)) - (fun y ↦ q' (z, y))) x‖ ≤ M
    rw [iteratedFDeriv_sub_apply ((hq z).contDiffAt.of_le (by simp)) ((hq' z).contDiffAt.of_le (by simp))]
    exact hM z j hj x hx
  have h₃ := hb (q - q') (hqm.sub hq'm).measurable (fun z ↦ (hq z).sub (hq' z))
    M hM₀ hsub hθ hp hpA hHm hH hNm hN hu hu₂
  let a := fun Q ↦ fastWeylAmplitude B χ ρ Q θ p H N
  let v := fun Q ↦ timeWeylShiftIntegral volume (a Q) u
  have hsym (t : T) (ξ : Space) : fastWeylSymbol B χ ρ (q - q') θ p H N t ξ =
      fastWeylSymbol B χ ρ q θ p H N t ξ - fastWeylSymbol B χ ρ q' θ p H N t ξ := by
    funext y
    simp only [fastWeylSymbol, smoothWeylSymbol, compactWeylTestWithDirection, compactWeylTest,
      Pi.sub_apply, Complex.ofReal_sub, mul_sub]
  have ha (w : T × Space × Space) : a (q - q') w = a q w - a q' w := by
    change 𝓕 (fastWeylSymbol B χ ρ (q - q') θ p H N w.1 w.2.2) w.2.1 = _
    rw [hsym]
    simp only [a, fastWeylAmplitude, Real.fourier_eq, Pi.sub_apply, smul_sub]
    exact integral_sub ((Real.fourierIntegral_convergent_iff w.2.1).2 (h₁.2.2.1 w.1 w.2.2))
      ((Real.fourierIntegral_convergent_iff w.2.1).2 (h₂.2.2.1 w.1 w.2.2))
  have hv : ∀ᵐ x ∂(τ.prod volume), v (q - q') x = v q x - v q' x := by
    filter_upwards [h₁.2.2.2, h₂.2.2.2] with x hx hx'
    simp only [v, timeWeylShiftIntegral, weylShiftIntegral, ha, sub_mul]
    exact integral_sub hx hx'
  have hcu : MemLp (fun x ↦ conj (u x)) 2 (τ.prod volume) :=
    hu₂.mono (Complex.continuous_conj.comp_aestronglyMeasurable hu₂.aestronglyMeasurable)
      (.of_forall fun _ ↦ (Complex.norm_conj _).le)
  have heq : evaluatedFastWeylPairing τ B χ ρ (q - q') θ p H N u =
      evaluatedFastWeylPairing τ B χ ρ q θ p H N u -
        evaluatedFastWeylPairing τ B χ ρ q' θ p H N u := by
    change (∫ x, v (q - q') x * conj (u x) ∂(τ.prod volume)).re =
      (∫ x, v q x * conj (u x) ∂(τ.prod volume)).re -
        (∫ x, v q' x * conj (u x) ∂(τ.prod volume)).re
    have hi₁ : Integrable (fun x ↦ v q x * conj (u x)) (τ.prod volume) := h₁.2.1.integrable_mul hcu
    have hi₂ : Integrable (fun x ↦ v q' x * conj (u x)) (τ.prod volume) := h₂.2.1.integrable_mul hcu
    rw [integral_congr_ae (hv.mono fun x hx ↦ by rw [hx, sub_mul]),
      integral_sub hi₁ hi₂, Complex.sub_re]
  rw [← heq]
  exact h₃.1


private theorem evaluatedFastWeylPairing_sample_sum
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ] {r c : ℝ}
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    (hc : 0 < c) (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ)
    (hχK : tsupport χ ⊆ Metric.closedBall 0 r)
    (hρ : Measurable ρ) (hρb : ∀ ξ, |ρ ξ| ≤ 1)
    {θ : T → Circle} (hθ : Measurable θ)
    {p : T → WeylPhaseAmbient} {H N : T → ℝ} (hp : Measurable p)
    (hpA : ∀ t, p t ∈ weylPhaseTorus) (hHm : Measurable H) (hH : ∀ t, 0 ≤ H t)
    (hNm : Measurable N) (hN : ∀ t, 0 < N t) {u : T × Space → ℂ}
    (hum : Measurable u) (hu : MemLp u 2 (τ.prod volume))
    {m : ℕ} (a : Fin m → C(Circle, ℝ)) (q : Fin m → WeylTestAmbient → ℝ)
    (hq : ∀ i, ContDiff ℝ ∞ (q i)) :
    evaluatedFastWeylPairing τ B χ ρ (fun x ↦ ∑ i, a i x.1 * q i x.2) θ p H N u =
      ∑ i, evaluatedFastWeylPairing τ B χ ρ (fun x ↦ a i x.1 * q i x.2) θ p H N u := by
  let S := weylPolynomialTestSet r (Metric.closedBall 0 1)
  have hS : IsCompact S := isCompact_weylPolynomialTestSet r (isCompact_closedBall _ _)
  obtain ⟨C, _, hb⟩ := exists_fastWeylPairing_bounds (τ := τ) hS Subset.rfl hc hEll hB hχ hχK hρ hρb
  let f (i : Fin m) (x : FastWeylTestAmbient) := a i x.1 * q i x.2
  let g (x : FastWeylTestAmbient) := ∑ i, f i x
  have hdata (i : Fin m) :
      let A := fastWeylAmplitude B χ ρ (f i) θ p H N
      MemLp (timeWeylShiftIntegral volume A u) 2 (τ.prod volume) ∧
      (∀ t ξ, Integrable (fastWeylSymbol B χ ρ (f i) θ p H N t ξ)) ∧
      (∀ᵐ x ∂(τ.prod volume),
        Integrable (fun z ↦ A (x.1, z, x.2 - (1 / 2 : ℝ) • z) * u (x.1, x.2 - z))) := by
    obtain ⟨M, hM, hMb⟩ := exists_ambient_jet_bound hS (hq i) 8
    have hA : 0 ≤ ‖a i‖ := norm_nonneg _
    have hf (z : Circle) : ContDiff ℝ ∞ (fun x ↦ f i (z, x)) :=
      (contDiff_const (c := a i z)).mul (hq i)
    refine (hb (f i) (((a i).continuous.comp continuous_fst).mul
      ((hq i).continuous.comp continuous_snd)).measurable hf
      (‖a i‖ * M) (mul_nonneg hA hM) (fun z j hj x hx ↦ ?_) hθ hp hpA hHm hH hNm hN hum hu).2
    change ‖iteratedFDeriv ℝ j (a i z • q i) x‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply ((hq i).contDiffAt.of_le (by simp)), norm_smul]
    exact mul_le_mul (ContinuousMap.norm_coe_le_norm (a i) z) (hMb j hj x hx) (norm_nonneg _) hA
  let A := fun Q ↦ fastWeylAmplitude B χ ρ Q θ p H N
  let V := fun Q ↦ timeWeylShiftIntegral volume (A Q) u
  have hs (t : T) (ξ : Space) : fastWeylSymbol B χ ρ g θ p H N t ξ =
      ∑ i, fastWeylSymbol B χ ρ (f i) θ p H N t ξ := by
    funext y
    simp only [fastWeylSymbol, smoothWeylSymbol, compactWeylTestWithDirection, compactWeylTest,
      g, Finset.sum_apply, Complex.ofReal_sum, Finset.mul_sum]
  have hA (w : T × Space × Space) : A g w = ∑ i, A (f i) w := by
    change 𝓕 (fastWeylSymbol B χ ρ g θ p H N w.1 w.2.2) w.2.1 = _
    rw [hs]
    simp only [A, fastWeylAmplitude, Real.fourier_eq, Finset.sum_apply, Finset.smul_sum]
    exact integral_finsetSum _ fun i _ ↦
      (Real.fourierIntegral_convergent_iff w.2.1).2 ((hdata i).2.1 w.1 w.2.2)
  have hV : ∀ᵐ x ∂(τ.prod volume), V g x = ∑ i, V (f i) x := by
    filter_upwards [(Filter.eventually_all).2 (fun i ↦ (hdata i).2.2)] with x hx
    simp only [V, timeWeylShiftIntegral, weylShiftIntegral, hA, Finset.sum_mul]
    exact integral_finsetSum _ fun i _ ↦ hx i
  have hcu : MemLp (fun x ↦ conj (u x)) 2 (τ.prod volume) :=
    hu.mono (Complex.continuous_conj.comp_aestronglyMeasurable hu.aestronglyMeasurable)
      (.of_forall fun _ ↦ (Complex.norm_conj _).le)
  change (∫ x, V g x * conj (u x) ∂(τ.prod volume)).re =
    ∑ i, (∫ x, V (f i) x * conj (u x) ∂(τ.prod volume)).re
  have hi (i : Fin m) : Integrable (fun x ↦ V (f i) x * conj (u x)) (τ.prod volume) :=
    (hdata i).1.integrable_mul hcu
  rw [integral_congr_ae (hV.mono fun x hx ↦ by rw [hx, Finset.sum_mul]),
    integral_finsetSum _ (fun i _ ↦ hi i), Complex.re_sum]


private theorem polarization_integral_nonnegative
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Fin 4 → Measure X) [∀ j, IsFiniteMeasure (μ j)]
    (hμ : ∀ s, MeasurableSet s → (weylMatrixMeasure μ s).PosSemidef)
    (a b : ℂ) (f : C(X, ℝ)) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ ∑ j, weylPolarizationWeights a b j * ∫ x, f x ∂μ j := by
  let c := weylPolarizationWeights a b
  let μplus := ∑ j, ENNReal.ofReal (c j) • μ j
  let μminus := ∑ j, ENNReal.ofReal (-c j) • μ j
  have hfin (d : Fin 4 → ℝ) : IsFiniteMeasure (∑ j, ENNReal.ofReal (d j) • μ j) := by
    constructor
    rw [_root_.sum_apply Finset.univ _ (univ : Set X)]
    exact ENNReal.sum_lt_top.mpr (fun j _ ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (measure_lt_top (μ j) univ))
  let : IsFiniteMeasure μplus := hfin c
  let : IsFiniteMeasure μminus := hfin (fun j ↦ -c j)
  have coeff (r : ℝ) : max r 0 - max (-r) 0 = r := by
    rcases le_total 0 r with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  have hle : μminus ≤ μplus := by
    apply Measure.le_iff.2
    intro s hs
    have hp := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hμ s hs)).2 ![a, b]
    have hn : 0 ≤ ∑ j, c j * (μ j).real s := by
      simpa only [weylMatrixMeasure, polarization_quadratic] using (Complex.nonneg_iff.mp hp).1
    have hr : μminus.real s ≤ μplus.real s := by
      rw [← sub_nonneg, weighted_measure_apply μ c, weighted_measure_apply μ (fun j ↦ -c j),
        ← Finset.sum_sub_distrib]
      convert hn using 1
      apply Finset.sum_congr rfl
      intro j _
      rw [← sub_mul, coeff]
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 hr
  have h := integral_mono_measure hle (.of_forall hf) (integrable_test (μ := μplus) f)
  rw [← sub_nonneg, weighted_measure_integral μ c, weighted_measure_integral μ (fun j ↦ -c j),
    ← Finset.sum_sub_distrib] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← sub_mul, coeff]


/-- Bounded positive matrix measures carried by finite angle samples have a
common subsequential limit on the product with the circle. -/
theorem exists_subseq_fastWeyl_sample_matrix_measures
    {X : Type*} [TopologicalSpace X] [MetrizableSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [SeparableSpace C(Circle × X, ℝ)]
    {m : ℕ → ℕ} (z : ∀ n, Fin (m n) → Circle)
    (μ : ∀ n, Fin (m n) → Fin 4 → Measure X)
    [∀ n i j, IsFiniteMeasure (μ n i j)]
    (hμ : ∀ n i s, MeasurableSet s → (weylMatrixMeasure (μ n i) s).PosSemidef)
    {M E : ℝ} (hM : 0 ≤ M) (hb : ∀ n j, ∑ i, (μ n i j).real univ ≤ M)
    (hE : Tendsto (fun n ↦ (∑ i, (μ n i 0).real univ) + ∑ i, (μ n i 1).real univ)
      atTop (𝓝 E)) :
    ∃ (σ : ℕ → ℕ) (ν : Fin 4 → Measure (Circle × X)), StrictMono σ ∧
      (∀ j, IsFiniteMeasure (ν j)) ∧ (∀ j, (ν j).Regular) ∧
      (∀ s, MeasurableSet s → (weylMatrixMeasure ν s).PosSemidef) ∧
      (Matrix.trace (weylMatrixMeasure ν univ)).re = E ∧
      ∀ j (f : C(Circle × X, ℝ)),
        Tendsto (fun n ↦ ∑ i, ∫ x, f (z (σ n) i, x) ∂μ (σ n) i j)
          atTop (𝓝 (∫ x, f x ∂ν j)) := by
  let R (z : Circle) (f : C(Circle × X, ℝ)) : C(X, ℝ) :=
    ⟨fun x ↦ f (z, x), f.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let L (n : ℕ) (j : Fin 4) : C(Circle × X, ℝ) →ₗ[ℝ] ℝ :=
    ∑ i, { toFun := fun f ↦ ∫ x, R (z n i) f x ∂μ n i j
           map_add' := fun f g ↦ integral_add
             (integrable_test (R (z n i) f)) (integrable_test (R (z n i) g))
           map_smul' := fun r f ↦ by
             simp only [RingHom.id_apply]
             exact integral_smul r _ }
  have hL (n j f) : L n j f = ∑ i, ∫ x, f (z n i, x) ∂μ n i j := by
    simp only [L, LinearMap.sum_apply]
    rfl
  have hLb (n j) (f : C(Circle × X, ℝ)) : ‖L n j f‖ ≤ M * ‖f‖ := by
    rw [hL]
    calc
      _ ≤ ∑ i, ‖∫ x, f (z n i, x) ∂μ n i j‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖f‖ * (μ n i j).real univ := Finset.sum_le_sum fun i _ ↦
        norm_integral_le_of_norm_le_const (.of_forall fun x ↦ f.norm_coe_le_norm (z n i, x))
      _ ≤ _ := by
        rw [← Finset.mul_sum, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hb n j) (norm_nonneg f)
  have hpos (a b : ℚ × ℚ) (f : C(Circle × X, ℝ)) (hf : ∀ x, 0 ≤ f x) (n : ℕ) :
      0 ≤ ∑ j, weylPolarizationWeights ⟨a.1, a.2⟩ ⟨b.1, b.2⟩ j * L n j f := by
    simp_rw [hL, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_nonneg
    intro i _
    exact polarization_integral_nonnegative (μ n i) (hμ n i) _ _ (R (z n i) f)
      (fun x ↦ hf (z n i, x))
  have ht : Tendsto (fun n ↦ L n 0 1 + L n 1 1) atTop (𝓝 E) := by
    simpa only [hL, one_apply, integral_const, smul_eq_mul, mul_one] using hE
  obtain ⟨σ, ν, hσ, hfin, hreg, hlim, hPSD, hmass⟩ := exists_joint_polarized_measure
    (ContinuousLinearMap.id ℝ C(Circle × X, ℝ)) denseRange_id 1 rfl L hM hLb
    (fun a b f hf δ hδ ↦ .of_forall fun n ↦ (neg_nonpos.mpr hδ.le).trans (hpos a b f hf n)) ht
  exact ⟨σ, ν, hσ, hfin, hreg, hPSD, hmass, fun j f ↦ by simpa only [hL, ContinuousLinearMap.id_apply] using hlim j f⟩


/-- Circle sampling preserves continuity of the slow jets. -/
theorem continuous_fastWeylCircle_sample_jet
    {m : ℕ} (a : Fin m → C(Circle, ℝ))
    (q : Fin m → WeylTestAmbient → ℝ) (hq : ∀ i, ContDiff ℝ ∞ (q i)) (j : ℕ) :
    Continuous (fun w : FastWeylTestAmbient ↦
      iteratedFDeriv ℝ j (fun x ↦ ∑ i, a i w.1 * q i x) w.2) := by
  have he (w : FastWeylTestAmbient) :
      iteratedFDeriv ℝ j (fun x ↦ ∑ i, a i w.1 * q i x) w.2 =
        ∑ i, a i w.1 • iteratedFDeriv ℝ j (q i) w.2 := by
    rw [iteratedFDeriv_fun_sum_apply]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact iteratedFDeriv_const_smul_apply (a := a i w.1) ((hq i).contDiffAt.of_le (by simp))
    · exact fun i _ ↦ (contDiff_const.mul (hq i)).contDiffAt.of_le (by simp)
  simp only [he]
  exact continuous_finsetSum _ fun i _ ↦
    ((a i).continuous.comp continuous_fst).smul
      (((hq i).continuous_iteratedFDeriv (by simp)).comp continuous_snd)

private theorem tendsto_of_sample_approximation {x : ℕ → ℝ} {y : ℕ → ℕ → ℝ}
    {L : ℕ → ℝ} {l : ℝ}
    (hL : Tendsto L atTop (𝓝 l)) (hy : ∀ m, Tendsto (y m) atTop (𝓝 (L m)))
    (hxy : ∀ ε > 0, ∀ᶠ m in atTop, ∀ n, ‖x n - y m n‖ ≤ ε) :
    Tendsto x atTop (𝓝 l) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  have hx := hxy (ε / 3) (by positivity)
  have hz := (Metric.tendsto_atTop.1 hL) (ε / 3) (by positivity)
  obtain ⟨m, hm, hm'⟩ := (hx.and (eventually_atTop.2 hz)).exists
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 (hy m)) (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  calc
    dist (x n) l ≤ dist (x n) (y m n) + (dist (y m n) (L m) + dist (L m) l) :=
      (dist_triangle _ _ _).trans (add_le_add (le_refl _) (dist_triangle _ _ _))
    _ < ε := by
      have hb := hm n
      rw [← dist_eq_norm] at hb
      linarith only [hb, hN n hn, hm']


private theorem separableSpace_fastWeyl_continuousMap
    (S : Set WeylTestAmbient) [CompactSpace S] : SeparableSpace C(Circle × S, ℝ) := by
  let A := Metric.sphere (0 : ℂ) 1
  let K := A ×ˢ S
  let : CompactSpace K := isCompact_iff_compactSpace.mp
    ((isCompact_sphere (0 : ℂ) 1).prod (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace S)))
  let coords := prodCoordinates complexCoordinates weylTestCoordinates
  let V := PolynomialJetSpace coords K 0
  have : SeparableSpace V := instSeparablePolynomialJetSpace coords K 0
  let i : V →L[ℝ] C(K, ℝ) := polynomialJetRestriction coords Subset.rfl 0
  have hi : DenseRange i :=
    denseRange_polynomialJetRestriction coords Subset.rfl 0
      (fun _ _ he ↦ Subtype.ext (injective_prodCoordinates injective_complexCoordinates injective_weylTestCoordinates he))
  let : SeparableSpace C(K, ℝ) := hi.separableSpace i.continuous
  let e : K ≃ₜ Circle × S := Homeomorph.Set.prod A S
  let f (g : C(K, ℝ)) : C(Circle × S, ℝ) := g.comp e.symm.toContinuousMap
  have hf : Surjective f := by
    intro g
    exact ⟨g.comp e.toContinuousMap, by ext x; exact congrArg g (e.apply_symm_apply x)⟩
  exact hf.denseRange.separableSpace (ContinuousMap.continuous_precomp e.symm.toContinuousMap)

/-- Joint extraction on the actual fast circle. A single subsequence carries
all four polarizations, identifies the slow marginal and preserves the trace. -/
theorem exists_subseq_fastWeyl_matrix_measure
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {r R c ε Rρ : ℝ}
    (hXS : weylPolynomialTestSet r (Metric.closedBall 0 1) ⊆ weylPolynomialBox R)
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    (hc : 0 < c) (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχ₀ : ∀ y, 0 ≤ χ y)
    (hχK : tsupport χ ⊆ Metric.closedBall 0 r) (hρ : ContDiff ℝ ∞ ρ)
    (hρb : ∀ ξ, |ρ ξ| ≤ 1) (hε : 0 < ε) (hRρ : 0 ≤ Rρ)
    (hlo : ∀ ξ, ‖ξ‖ < ε → ρ ξ = 0) (hhi : ∀ ξ, Rρ ≤ ‖ξ‖ → ρ ξ = 1)
    {p : ℕ → T → WeylPhaseAmbient} {H N : ℕ → T → ℝ}
    (hp : ∀ n, Measurable (p n)) (hpA : ∀ n s, p n s ∈ weylPhaseTorus)
    (hHm : ∀ n, Measurable (H n)) (hH : ∀ n s, 0 ≤ H n s)
    (hNm : ∀ n, Measurable (N n)) (hN : ∀ n s, 0 < N n s)
    (κ : 𝓢(Space, ℂ)) (hκ : ∀ y, κ y = (χ y : ℂ))
    {θ : ℕ → T → Circle} (hθ : ∀ n, Measurable (θ n))
    {u v : ℕ → T × Space → ℂ} (hum : ∀ n, Measurable (u n)) (hvm : ∀ n, Measurable (v n))
    (hu : free_of_bounded_frequencies (τ.prod volume) u)
    (hv : free_of_bounded_frequencies (τ.prod volume) v)
    (hloc : ∀ j : Fin 2,
      let f := (![u, v] : Fin 2 → ℕ → T × Space → ℂ) j
      Tendsto (fun n ↦ lpNorm (timeWeylShiftIntegral volume
        (fun w : T × Space × Space ↦ 𝓕 (κ : Space → ℂ) w.2.1) (f n) - f n)
        2 (τ.prod volume)) atTop (𝓝 0)) :
    let X := weylPolynomialTestSet r (Metric.closedBall 0 1)
    ∃ (σ : ℕ → ℕ) (ν : Fin 4 → Measure (Circle × X)) (μ : Fin 4 → Measure X) (E : ℝ),
      StrictMono σ ∧ 0 ≤ E ∧ (∀ j, IsFiniteMeasure (ν j)) ∧ (∀ j, (ν j).Regular) ∧
      (∀ s, MeasurableSet s → (weylMatrixMeasure ν s).PosSemidef) ∧
      (Matrix.trace (weylMatrixMeasure ν univ)).re = E ∧
      Tendsto (fun n ↦ lpNorm (u (σ n)) 2 (τ.prod volume) ^ 2 +
        lpNorm (v (σ n)) 2 (τ.prod volume) ^ 2) atTop (𝓝 E) ∧
      (∀ j, (ν j).map Prod.snd = μ j) ∧
      (∀ j {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
        Tendsto (fun n ↦ evaluatedWeylPairing τ B χ ρ q (p (σ n)) (H (σ n)) (N (σ n))
          (weylLpPolarization (u (σ n)) (v (σ n)) j)) atTop (𝓝 (∫ x : X, q x ∂μ j))) ∧
      ∀ j {q : FastWeylTestAmbient → ℝ}, Continuous q →
        (∀ z, ContDiff ℝ ∞ (fun x ↦ q (z, x))) →
        (∀ k ≤ 8, ContinuousOn (fun w : FastWeylTestAmbient ↦
          iteratedFDeriv ℝ k (fun x ↦ q (w.1, x)) w.2) (univ ×ˢ weylPolynomialBox R)) →
        Tendsto (fun n ↦ evaluatedFastWeylPairing τ B χ ρ q (θ (σ n))
          (p (σ n)) (H (σ n)) (N (σ n)) (weylLpPolarization (u (σ n)) (v (σ n)) j))
          atTop (𝓝 (∫ x : Circle × X, q (x.1, x.2) ∂ν j)) := by
  intro X
  let : CompactSpace X := isCompact_iff_compactSpace.mp
    (isCompact_weylPolynomialTestSet r (isCompact_closedBall (0 : Space) 1))
  classical
  have hparts (m : ℕ) := exists_fastWeylCircle_partition
    (ε := 1 / ((m : ℝ) + 1)) (by positivity)
  choose d z a hsum ha hnear using hparts
  let I := Σ m : ℕ, Fin (d m)
  let a' (k : ℕ) : C(Circle, ℝ) :=
    match k with
    | 0 => 1
    | k + 1 => (Encodable.decode (α := I) k).elim 1 (fun i ↦ a i.1 i.2)
  let code (m : ℕ) (i : Fin (d m)) := Encodable.encode (⟨m, i⟩ : I) + 1
  have ha' (k : ℕ) (x : Circle) : a' k x ∈ Icc (0 : ℝ) 1 := by
    cases k with
    | zero => exact ⟨zero_le_one, le_rfl⟩
    | succ k =>
        change ((Encodable.decode (α := I) k).elim 1 (fun i ↦ a i.1 i.2)) x ∈ _
        cases Encodable.decode (α := I) k with
        | none => exact ⟨zero_le_one, le_rfl⟩
        | some i => exact ha i.1 i.2 x
  have hcode (m i) : a' (code m i) = a m i := by
    simp only [code, a', Encodable.encodek, Option.elim_some]
  obtain ⟨σ, hσ, h⟩ := exists_diagonal_fastWeyl_weighted_matrix_measures
    hXS hc hEll hB hχ hχ₀ hχK hρ hρb hε hRρ hlo hhi hp hpA hHm hH hNm hN κ hκ
    hθ a' ha' hum hvm hu hv hloc
  choose μ E hE hμfin hμreg hμpsd hμmass hEnergy hlim using h
  let (k : ℕ) (j : Fin 4) : IsFiniteMeasure (μ k j) := hμfin k j
  let U (j : Fin 4) (n : ℕ) := weylLpPolarization (u n) (v n) j
  have hUm (j : Fin 4) (n : ℕ) : Measurable (U j n) := by
    fin_cases j
    · exact hum n
    · exact hvm n
    · exact (hum n).add (hvm n)
    · exact (hum n).add ((hvm n).const_smul (-Complex.I))
  have hU (j : Fin 4) : free_of_bounded_frequencies (τ.prod volume) (U j) := by
    fin_cases j
    · exact hu
    · exact hv
    · simpa only [U, weylLpPolarization, Matrix.cons_val_succ', Matrix.cons_val_zero', one_smul]
        using free_frequency_linear_combination hu hv 1 1
    · simpa only [U, weylLpPolarization, Matrix.cons_val_succ', Matrix.cons_val_zero', one_smul]
        using free_frequency_linear_combination hu hv 1 (-Complex.I)
  let J (q : FastWeylTestAmbient → ℝ) (j : Fin 4) (n : ℕ) :=
    evaluatedFastWeylPairing τ B χ ρ q (θ (σ n)) (p (σ n)) (H (σ n)) (N (σ n)) (U j (σ n))
  have hslow (j : Fin 4) {q : WeylTestAmbient → ℝ} (hq : ContDiff ℝ ∞ q) :
      Tendsto (J (q ∘ Prod.snd) j) atTop (𝓝 (∫ x : X, q x ∂μ 0 j)) := by
    change Tendsto (J (fun x ↦ q x.2) j) atTop (𝓝 (∫ x : X, q x ∂μ 0 j))
    simpa only [J, U, a', one_apply, one_mul] using hlim 0 j hq
  have hsample (m : ℕ) (q : Fin (d m) → WeylTestAmbient → ℝ)
      (hq : ∀ i, ContDiff ℝ ∞ (q i)) (j : Fin 4) :
      Tendsto (J (fun x ↦ ∑ i, a m i x.1 * q i x.2) j)
        atTop (𝓝 (∑ i, ∫ x : X, q i x ∂μ (code m i) j)) := by
    have hi (i : Fin (d m)) := hlim (code m i) j (hq i)
    simp only [hcode] at hi
    refine (tendsto_finsetSum Finset.univ fun i _ ↦ hi i).congr fun n ↦ ?_
    exact (evaluatedFastWeylPairing_sample_sum hc hEll hB hχ hχK hρ.continuous.measurable hρb
      (hθ _) (hp _) (hpA _) (hHm _) (hH _) (hNm _) (hN _)
      (hUm _ _) ((hU j).1 _) (a m) q hq).symm
  have hmargin (m : ℕ) (j : Fin 4) {q : WeylTestAmbient → ℝ} (hq : ContDiff ℝ ∞ q) :
      (∑ i, ∫ x : X, q x ∂μ (code m i) j) = ∫ x : X, q x ∂μ 0 j := by
    refine tendsto_nhds_unique ((hsample m (fun _ ↦ q) (fun _ ↦ hq) j).congr fun n ↦ ?_) (hslow j hq)
    congr 1
    funext x
    rw [← Finset.sum_mul, hsum m, one_mul, Function.comp_apply]
  have hmass (m : ℕ) (j : Fin 4) :
      ∑ i, (μ (code m i) j).real univ = (μ 0 j).real univ := by
    have h := hmargin m j (q := fun _ ↦ 1) contDiff_const
    change (∑ i, ∫ _ : X, (1 : ℝ) ∂μ (code m i) j) = ∫ _ : X, (1 : ℝ) ∂μ 0 j at h
    have hone (m : Measure X) : (∫ _ : X, (1 : ℝ) ∂m) = m.real univ := by
      rw [MeasureTheory.integral_const, smul_eq_mul, mul_one]
    simp only [hone] at h
    exact h
  let M := ∑ j, (μ 0 j).real univ
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hMb (m : ℕ) (j : Fin 4) : ∑ i, (μ (code m i) j).real univ ≤ M := by
    rw [hmass]
    exact Finset.single_le_sum (f := fun j ↦ (μ 0 j).real univ)
      (fun _ _ ↦ measureReal_nonneg) (Finset.mem_univ j)
  have ht : Tendsto (fun m ↦ (∑ i, (μ (code m i) 0).real univ) +
      ∑ i, (μ (code m i) 1).real univ) atTop (𝓝 (E 0)) := by
    refine (tendsto_const_nhds (x := E 0)).congr fun m ↦ ?_
    rw [hmass, hmass, ← hμmass 0, trace_re_weylMatrixMeasure, measureReal_add_apply]
  let : SeparableSpace C(Circle × X, ℝ) := separableSpace_fastWeyl_continuousMap X
  obtain ⟨ψ, ν, hψ, hνfin, hνreg, hνpsd, hνmass, hν⟩ :=
    exists_subseq_fastWeyl_sample_matrix_measures z (fun m i ↦ μ (code m i))
      (fun m i ↦ hμpsd (code m i)) hM hMb ht
  let (j : Fin 4) : IsFiniteMeasure (ν j) := hνfin j
  have hνmargin (j : Fin 4) {q : WeylTestAmbient → ℝ} (hq : ContDiff ℝ ∞ q) :
      (∫ x : Circle × X, q x.2 ∂ν j) = ∫ x : X, q x ∂μ 0 j :=
    tendsto_nhds_unique (hν j ⟨fun x ↦ q x.2,
      hq.continuous.comp (continuous_subtypeVal.comp continuous_snd)⟩)
      (tendsto_const_nhds.congr fun n ↦ (hmargin (ψ n) j hq).symm)
  have hmap (j : Fin 4) : (ν j).map Prod.snd = μ 0 j := by
    let : (μ 0 j).Regular := hμreg 0 j
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    change (∫ x, f.toContinuousMap x ∂(ν j).map Prod.snd) = ∫ x, f.toContinuousMap x ∂μ 0 j
    rw [integral_map measurable_snd.aemeasurable f.continuous.aestronglyMeasurable]
    let i := polynomialJetRestriction weylTestCoordinates
      (Subset.rfl : weylPolynomialTestSet r (Metric.closedBall 0 1) ⊆ _) 0
    have hi : DenseRange i := denseRange_weylPolynomialRestriction Subset.rfl 0
    let R (v : C(X, ℝ)) : C(Circle × X, ℝ) := ⟨v ∘ Prod.snd, v.continuous.comp continuous_snd⟩
    have hR : Continuous R := ContinuousMap.continuous_of_continuous_uncurry R
      (by exact continuous_eval.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
    apply hi.induction_on
      (p := fun g : C(X, ℝ) ↦ (∫ x, R g x ∂ν j) = ∫ x, g x ∂μ 0 j) f.toContinuousMap
      (isClosed_eq ((continuous_integral_test (ν j)).comp hR) (continuous_integral_test (μ 0 j)))
    intro v
    simp only [R, i, ContinuousMap.coe_mk, Function.comp_apply, polynomialJetRestriction_apply]
    exact hνmargin j (contDiff_weylPolynomialTest v)
  have hEn : Tendsto (fun n ↦ lpNorm (u (σ n)) 2 (τ.prod volume) ^ 2 +
        lpNorm (v (σ n)) 2 (τ.prod volume) ^ 2) atTop (𝓝 (E 0)) := by
    have hOne (n : ℕ) (w : T × Space → ℂ) : fastWeylWeightedState (a' 0 ∘ θ n) w = w := by
      funext x
      simp only [a', one_apply, fastWeylWeightedState, Function.comp_apply, Real.sqrt_one,
        Complex.ofReal_one, one_mul]
    simpa only [hOne] using hEnergy 0
  refine ⟨σ, ν, μ 0, E 0, hσ, hE 0, hνfin, hνreg, hνpsd, hνmass, hEn, hmap,
    fun j q hq ↦ ?_, fun j q hqc hq hqj ↦ ?_⟩
  · exact (hslow j hq).congr fun n ↦ by
      change evaluatedFastWeylPairing τ B χ ρ (fun x ↦ q x.2) (θ (σ n))
        (p (σ n)) (H (σ n)) (N (σ n)) (U j (σ n)) = _
      have he := evaluatedFastWeylPairing_separated τ B χ ρ q (fun _ ↦ 1) (fun _ ↦ zero_le_one)
        (θ (σ n)) (p (σ n)) (H (σ n)) (N (σ n)) (U j (σ n))
      have hw : fastWeylWeightedState ((fun _ : Circle ↦ (1 : ℝ)) ∘ θ (σ n)) (U j (σ n)) = U j (σ n) := by
        funext x
        simp only [fastWeylWeightedState, Function.comp_apply, Real.sqrt_one, Complex.ofReal_one, one_mul]
      simpa only [one_mul, hw, U] using he
  · let f : C(Circle × X, ℝ) := ⟨fun x ↦ q (x.1, x.2),
      hqc.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))⟩
    let qₘ (m : ℕ) (w : FastWeylTestAmbient) := ∑ i, a m i w.1 * q (z m i, w.2)
    have hₘ (m : ℕ) : Continuous (qₘ m) :=
      continuous_finsetSum _ fun i _ ↦ ((a m i).continuous.comp continuous_fst).mul
        ((hq (z m i)).continuous.comp continuous_snd)
    have hₘs (m : ℕ) (x : Circle) : ContDiff ℝ ∞ (fun y ↦ qₘ m (x, y)) :=
      ContDiff.sum fun i _ ↦ (contDiff_const (c := a m i x)).mul (hq (z m i))
    let y (m n : ℕ) := J (qₘ (ψ m)) j n
    have hy (m : ℕ) := hsample (ψ m) (fun i x ↦ q (z (ψ m) i, x)) (fun i ↦ hq _) j
    apply tendsto_of_sample_approximation (hν j f) hy
    obtain ⟨C, hC, hb⟩ := exists_bound_sub_evaluatedFastWeylPairing (τ := τ)
      (isCompact_weylPolynomialBox R) hXS hc hEll hB hχ hχK hρ.continuous.measurable hρb
    obtain ⟨K, hK⟩ := (hU j).2.1
    intro ε hε
    let δ := ε / (1 + C * K ^ 2)
    have hδ : 0 < δ := div_pos hε (by positivity)
    have hjets := tendsto_fastWeylCircle_partition_jets (isCompact_weylPolynomialBox R)
      hq hqj z a hsum (fun m i x ↦ (ha m i x).1) hnear δ hδ
    filter_upwards [hψ.tendsto_atTop.eventually hjets] with m hm
    intro n
    have hbound := hb q (qₘ (ψ m)) hqc (hₘ _) hq (hₘs _) hqj
      (fun k _ ↦ (continuous_fastWeylCircle_sample_jet (a (ψ m))
        (fun i x ↦ q (z (ψ m) i, x)) (fun i ↦ hq _) k).continuousOn) δ hδ.le
      (fun x k hk s hs ↦ by rw [norm_sub_rev]; exact hm x k hk s hs)
      (hθ (σ n)) (hp (σ n)) (hpA (σ n)) (hHm (σ n)) (hH (σ n))
      (hNm (σ n)) (hN (σ n)) (hUm j (σ n)) ((hU j).1 (σ n))
    exact hbound.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ lpNorm_nonneg (hK (σ n)) 2) (mul_nonneg hC hδ.le)).trans (by
        dsimp only [δ]
        calc
          _ = (C * K ^ 2) * (ε / (1 + C * K ^ 2)) := by ring
          _ ≤ (1 + C * K ^ 2) * (ε / (1 + C * K ^ 2)) :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hδ.le
          _ = ε := mul_div_cancel₀ _ (by positivity)))


/-- The entrywise Fourier amplitude uses the actual angle at the time of the spatial integral. -/
@[expose] noncomputable def evaluatedFastWeylMatrixAmplitude
    {T : Type*} (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (χ ρ : Space → ℝ)
    (Q : FastWeylTestAmbient → Matrix (Fin 2) (Fin 2) ℂ)
    (θ : T → Circle) (p : T → WeylPhaseAmbient) (H N : T → ℝ)
    (w : T × Space × Space) (i j : Fin 2) : ℂ :=
  evaluatedWeylLpMatrixAmplitude B χ ρ (fun x ↦ Q (θ w.1, x)) p H N w i j

/-- The real polarized Weyl pairing is the actual entrywise matrix Weyl
pairing of a smooth Hermitian test on the two joint Fourier representatives. -/
theorem evaluatedFastWeylMatrixPairing_eq_frozenWeylMatrixAction
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ] {r c : ℝ}
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    {Q : FastWeylTestAmbient → Matrix (Fin 2) (Fin 2) ℂ}
    (hc : 0 < c) (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ Metric.closedBall 0 r)
    (hρ : Measurable ρ) (hρb : ∀ ξ, |ρ ξ| ≤ 1)
    (hQ : ∀ x, (Q x).IsHermitian)
    (hqm : ∀ k, Measurable (weylMatrixTraceProbe Q k))
    (hs : ∀ k z, ContDiff ℝ ∞ (fun x ↦ weylMatrixTraceProbe Q k (z, x)))
    (hsj : ∀ k j, j ≤ 8 → ContinuousOn (fun w : FastWeylTestAmbient ↦
      iteratedFDeriv ℝ j (fun x ↦ weylMatrixTraceProbe Q k (w.1, x)) w.2)
      (univ ×ˢ weylPolynomialTestSet r (Metric.closedBall 0 1)))
    {θ : T → Circle} (hθ : Measurable θ)
    {p : T → WeylPhaseAmbient} {H N : T → ℝ} (hp : Measurable p)
    (hpA : ∀ s, p s ∈ weylPhaseTorus) (hHm : Measurable H) (hH : ∀ s, 0 ≤ H s)
    (hNm : Measurable N) (hN : ∀ s, 0 < N s)
    {u v : T × Space → ℂ} (hu : Measurable u) (hv : Measurable v)
    (hu₂ : MemLp u 2 (τ.prod volume)) (hv₂ : MemLp v 2 (τ.prod volume)) :
    let F : Fin 2 → T × Space → ℂ := ![u, v]
    evaluatedFastWeylMatrixPairing τ B χ ρ Q θ p H N u v =
      (∫ x, ∑ i, frozenWeylMatrixAction volume
        (fun z ξ ↦ evaluatedFastWeylMatrixAmplitude B χ ρ Q θ p H N (x.1, z, ξ))
        (fun j ξ ↦ F j (x.1, ξ)) i x.2 * conj (F i x) ∂(τ.prod volume)).re := by
  intro F
  let d := weylLpPolarizationCoefficients
  let a (k : Fin 4) := fastWeylAmplitude B χ ρ (weylMatrixTraceProbe Q k) θ p H N
  let V (k : Fin 4) := timeWeylShiftIntegral volume (a k) (weylLpPolarization u v k)
  have hum (k : Fin 4) : Measurable (weylLpPolarization u v k) := by
    fin_cases k
    · exact hu
    · exact hv
    · exact hu.add hv
    · exact hu.add (hv.const_smul (-Complex.I))
  have hmem (k : Fin 4) : MemLp (weylLpPolarization u v k) 2 (τ.prod volume) := by
    fin_cases k
    · exact hu₂
    · exact hv₂
    · exact hu₂.add hv₂
    · exact hu₂.add (hv₂.const_smul (-Complex.I))
  let S := weylPolynomialTestSet r (Metric.closedBall 0 1)
  have hS : IsCompact S := isCompact_weylPolynomialTestSet r (isCompact_closedBall _ _)
  obtain ⟨C, _, hBnd⟩ := exists_fastWeylPairing_bounds (τ := τ) hS Subset.rfl hc hEll hB hχ hχK hρ hρb
  have hdata (k : Fin 4) {w : T × Space → ℂ} (hwm : Measurable w)
      (hw : MemLp w 2 (τ.prod volume)) :
      MemLp (timeWeylShiftIntegral volume (a k) w) 2 (τ.prod volume) ∧
      ∀ᵐ x ∂(τ.prod volume),
        Integrable (fun z ↦ a k (x.1, z, x.2 - (1 / 2 : ℝ) • z) * w (x.1, x.2 - z)) := by
    have hf (j : Fin 9) := ((isCompact_univ : IsCompact (univ : Set Circle)).prod hS)
      |>.exists_bound_of_continuousOn (hsj k j (Nat.le_of_lt_succ j.isLt))
    choose b hb using hf
    let M := ∑ j, max (b j) 0
    have hM : 0 ≤ M := Finset.sum_nonneg fun j _ ↦ le_max_right _ _
    have hMb (z : Circle) (j : ℕ) (hj : j ≤ 8) (x : WeylTestAmbient) (hx : x ∈ S) :
        ‖iteratedFDeriv ℝ j (fun y ↦ weylMatrixTraceProbe Q k (z, y)) x‖ ≤ M := by
      let i : Fin 9 := ⟨j, Nat.lt_succ_of_le hj⟩
      exact ((hb i (z, x) ⟨mem_univ _, hx⟩).trans (le_max_left _ _)).trans
        (Finset.single_le_sum (fun k _ ↦ le_max_right (b k) 0) (Finset.mem_univ i))
    have h := hBnd _ (hqm k) (hs k) M hM hMb hθ hp hpA hHm hH hNm hN hwm hw
    exact ⟨h.2.1, h.2.2.2⟩
  have hV (k : Fin 4) : MemLp (V k) 2 (τ.prod volume) :=
    (hdata k (hum k) (hmem k)).1
  have hF (j : Fin 2) : MemLp (F j) 2 (τ.prod volume) := by
    fin_cases j
    · exact hu₂
    · exact hv₂
  have hFm (j : Fin 2) : Measurable (F j) := by
    fin_cases j
    · exact hu
    · exact hv
  let U (k : Fin 4) (j : Fin 2) := timeWeylShiftIntegral volume (a k) (F j)
  have hrow (i j : Fin 2) :
      (fun x : T × Space ↦ weylFourierOp volume
        (fun z ξ ↦ evaluatedFastWeylMatrixAmplitude B χ ρ Q θ p H N (x.1, z, ξ) i j)
        (fun ξ ↦ F j (x.1, ξ)) x.2) =ᵐ[τ.prod volume]
      (fun x ↦ ∑ k, (conj (d k i) * d k j) * U k j x) := by
    have he (w : T × Space × Space) :
        evaluatedFastWeylMatrixAmplitude B χ ρ Q θ p H N w i j =
          ∑ k, (conj (d k i) * d k j) * a k w :=
      evaluatedWeylLpMatrixAmplitude_expand (ρ := ρ) hc hEll hB hχ hχK
        (Q := fun x ↦ Q (θ w.1, x)) (fun x ↦ hQ _) (fun k ↦ hs k (θ w.1)) hpA hH hN w i j
    filter_upwards [ae_all_iff.2 (fun k ↦ (hdata k (hFm j) (hF j)).2)] with x hx
    simp only [weylFourierOp, weylShiftIntegral, timeWeylShiftIntegral, U, he, Finset.sum_mul]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro k _
      simp only [mul_assoc, integral_const_mul]
    · intro k _
      simpa only [mul_assoc] using (hx k).const_mul (conj (d k i) * d k j)
  have hVeq (k : Fin 4) : V k =ᵐ[τ.prod volume] fun x ↦ ∑ j, d k j * U k j x := by
    filter_upwards [ae_all_iff.2 (fun j ↦ (hdata k (hFm j) (hF j)).2)] with x hx
    change (∫ z, a k (x.1, z, x.2 - (1 / 2 : ℝ) • z) * weylLpPolarization u v k (x.1, x.2 - z)) =
      ∑ j, d k j * ∫ z, a k (x.1, z, x.2 - (1 / 2 : ℝ) • z) * F j (x.1, x.2 - z)
    have he (z : Space) :
        a k (x.1, z, x.2 - (1 / 2 : ℝ) • z) * weylLpPolarization u v k (x.1, x.2 - z) =
        ∑ j, d k j * (a k (x.1, z, x.2 - (1 / 2 : ℝ) • z) * F j (x.1, x.2 - z)) := by
      simp only [weylLpPolarization_eq_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      change _ * (d k j * F j (x.1, x.2 - z)) = _
      ring
    simp_rw [he]
    rw [integral_finsetSum]
    · simp only [integral_const_mul]
    · intro j _
      exact (hx j).const_mul _
  let G (k : Fin 4) (x : T × Space) := V k x * conj (weylLpPolarization u v k x)
  have hG (k : Fin 4) : Integrable (G k) (τ.prod volume) :=
    (hV k).integrable_mul (memLp_joint_conj (hmem k))
  have he : (fun x : T × Space ↦ ∑ i, frozenWeylMatrixAction volume
      (fun z ξ ↦ evaluatedFastWeylMatrixAmplitude B χ ρ Q θ p H N (x.1, z, ξ))
      (fun j ξ ↦ F j (x.1, ξ)) i x.2 * conj (F i x)) =ᵐ[τ.prod volume]
      (fun x ↦ ∑ k, G k x) := by
    filter_upwards [ae_all_iff.2 (fun i ↦ ae_all_iff.2 (hrow i)), ae_all_iff.2 hVeq] with x hx hVx
    simp only [frozenWeylMatrixAction, hx, G, hVx, weylLpPolarization_eq_sum,
      Finset.sum_mul, Finset.mul_sum, map_sum, map_mul]
    simp only [Fin.sum_univ_succ]
    ring
  rw [integral_congr_ae he, integral_finsetSum Finset.univ (fun k _ ↦ hG k)]
  simp only [Complex.re_sum, evaluatedFastWeylMatrixPairing]
  rfl


/-- Joint scalar convergence identifies the limit of the entrywise Weyl pairing
of the frozen covariance symbol evaluated at the actual fast angle. -/
theorem tendsto_frozenWeylMatrixAction_of_fastWeyl_limit
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {X : Set WeylTestAmbient} (ν : Fin 4 → Measure (Circle × X)) {r c : ℝ}
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    (hc : 0 < c) (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ Metric.closedBall 0 r)
    (hρ : Measurable ρ) (hρb : ∀ ξ, |ρ ξ| ≤ 1)
    {θ : ℕ → T → Circle} (hθ : ∀ n, Measurable (θ n))
    {p : ℕ → T → WeylPhaseAmbient} {H N : ℕ → T → ℝ}
    (hp : ∀ n, Measurable (p n)) (hpA : ∀ n s, p n s ∈ weylPhaseTorus)
    (hHm : ∀ n, Measurable (H n)) (hH : ∀ n s, 0 ≤ H n s)
    (hNm : ∀ n, Measurable (N n)) (hN : ∀ n s, 0 < N n s)
    {u v : ℕ → T × Space → ℂ} (hu : ∀ n, Measurable (u n)) (hv : ∀ n, Measurable (v n))
    (hu₂ : ∀ n, MemLp (u n) 2 (τ.prod volume)) (hv₂ : ∀ n, MemLp (v n) 2 (τ.prod volume))
    (Q Qθ A : FastWeylTestAmbient → Matrix (Fin 2) (Fin 2) ℂ)
    (hQ : ∀ x, (Q x).IsHermitian) (hQθ : ∀ x, (Qθ x).IsHermitian) :
    let S (x : FastWeylTestAmbient) := Qθ x + (star (A x) * Q x + Q x * A x)
    (∀ k, Measurable (weylMatrixTraceProbe S k)) →
    (∀ k z, ContDiff ℝ ∞ (fun x ↦ weylMatrixTraceProbe S k (z, x))) →
    (∀ k j, j ≤ 8 → ContinuousOn (fun w : FastWeylTestAmbient ↦
      iteratedFDeriv ℝ j (fun x ↦ weylMatrixTraceProbe S k (w.1, x)) w.2)
      (univ ×ˢ weylPolynomialTestSet r (Metric.closedBall 0 1))) →
    (∀ j, Tendsto (fun n ↦ evaluatedFastWeylPairing τ B χ ρ (weylMatrixTraceProbe S j)
      (θ n) (p n) (H n) (N n) (weylLpPolarization (u n) (v n) j)) atTop
      (𝓝 (∫ x : Circle × X, weylMatrixTraceProbe S j (x.1, x.2) ∂ν j))) →
    let F (n : ℕ) : Fin 2 → T × Space → ℂ := ![u n, v n]
    Tendsto (fun n ↦ (∫ x, ∑ i, frozenWeylMatrixAction volume
        (fun z ξ ↦ evaluatedFastWeylMatrixAmplitude B χ ρ S (θ n) (p n) (H n) (N n) (x.1, z, ξ))
        (fun j ξ ↦ F n j (x.1, ξ)) i x.2 * conj (F n i x) ∂(τ.prod volume)).re)
      atTop (𝓝 (weylMatrixMeasureTraceIntegral ν (fun x : Circle × X ↦ S (x.1, x.2)))) := by
  intro S hSm hSs hSj hlim F
  have hS (x : FastWeylTestAmbient) : (S x).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSelfAdjoint]
    change star (S x) = S x
    simp only [S, star_add, star_mul, star_star, (hQ x).star_eq, (hQθ x).star_eq]
    rw [add_comm (star (A x) * Q x)]
  refine (tendsto_evaluatedFastWeylMatrixPairing ν S hlim).congr fun n ↦ ?_
  exact evaluatedFastWeylMatrixPairing_eq_frozenWeylMatrixAction
    hc hEll hB hχ hχK hρ hρb hS hSm hSs hSj (hθ n)
    (hp n) (hpA n) (hHm n) (hH n) (hNm n) (hN n) (hu n) (hv n) (hu₂ n) (hv₂ n)

end NLW
