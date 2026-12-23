module

public import NLW.Acoustic.FinitePhysicalTrialEnergyLimit
public import NLW.Acoustic.FinitePhysicalInitialEnergyLimit
public import NLW.Acoustic.FinitePhysicalStrongInitial
public import NLW.Acoustic.FinitePhysicalMassContinuity
public import NLW.Acoustic.FinitePhysicalLimitWords
import all NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.FiniteNonlinearUniqueness
import all NLW.Acoustic.FiniteNonlinearLifespan
import all NLW.Acoustic.FiniteNonlinearTame

/-! # Reflected acoustic coefficients and their local Galerkin IVP

The trial coordinates and all tangential generators are unchanged. In the
reflected time variable, the mass keeps its sign and the entire right-hand
side of the mass-inverted equation changes sign.
-/

public section

namespace NLW

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff InnerProductSpace Matrix NNReal Topology

local notation "X" => OuterTorus × UnitSphere
local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "Trial" => shiftedAcousticTrial

local instance : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- Keep the time block and negate the flux, lower matrix and forcing. -/
def finiteAcousticReverseSections (C : FiniteAcousticSectionCoefficients) :
    FiniteAcousticSectionCoefficients :=
  (C.1, fun j => -C.2.1 j, -C.2.2.1, -C.2.2.2)

private theorem contDiff_finiteAcousticReverseSections :
    ContDiff ℝ ∞ finiteAcousticReverseSections :=
  contDiff_fst.prodMk ((contDiff_pi.mpr fun j =>
    ((contDiff_pi.mp contDiff_snd.fst) j).neg).prodMk
    (contDiff_snd.snd.fst.neg.prodMk contDiff_snd.snd.snd.neg))

/-- The reversed sections are evaluated at the original time `s - r`
and at exactly the same trial state. -/
noncomputable def finiteAcousticReversedTrialCoefficients (N : ℕ) (mode : FiniteGraphNormalization)
    {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ s : ℝ) (B : ℝ → C(X, FiniteAcousticBackground))
    (q : ℝ × Trial N) : FiniteAcousticSectionCoefficients :=
  finiteAcousticReverseSections
    (finiteAcousticTrialCoefficients N mode hε α ℓ δ γ B (s - q.1, q.2))

private theorem contDiff_reflect_trialTime (N : ℕ) (s : ℝ) :
    ContDiff ℝ ∞ (fun q : ℝ × Trial N => (s - q.1, q.2)) :=
  (contDiff_const.sub contDiff_fst).prodMk contDiff_snd

/-- Joint time/state smoothness on the reflected secant domain. -/
theorem contDiffAt_finiteAcousticReversedTrialCoefficients (N : ℕ)
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ s : ℝ)
    {B : ℝ → C(X, FiniteAcousticBackground)} (hB : ContDiff ℝ ∞ B)
    {q : ℝ × Trial N}
    (hq : (s - q.1, q.2) ∈ finiteAcousticTrialDomain N mode ε α ℓ γ B) :
    ContDiffAt ℝ ∞ (finiteAcousticReversedTrialCoefficients N mode hε α ℓ δ γ s B) q := by
  let ρ := fun p : ℝ × Trial N => (s - p.1, p.2)
  let C := finiteAcousticTrialCoefficients N mode hε α ℓ δ γ B
  have hc : ContDiffAt ℝ ∞ C (ρ q) :=
    contDiffAt_finiteAcousticTrialCoefficients N mode hε α ℓ δ γ hB hq
  have hρ : ContDiffAt ℝ ∞ ρ q := (contDiff_reflect_trialTime N s).contDiffAt
  exact contDiff_finiteAcousticReverseSections.contDiffAt.comp q (hc.comp q hρ)

private theorem acousticTrialSectionRhs_reverse (N : ℕ) (J : ℝ) (Ω : ℝ × ℝ)
    (C : FiniteAcousticSectionCoefficients) (u : Trial N) :
    acousticTrialSectionRhs N J Ω (finiteAcousticReverseSections C) u =
      -acousticTrialSectionRhs N J Ω C u := by
  simp only [acousticTrialSectionRhs, finiteAcousticReverseSections, map_neg,
    neg_apply, Finset.sum_neg_distrib]
  abel

/-- The compressed mass inverse is unchanged and the projected field is negated. -/
theorem finiteAcousticTrialField_reversed (N : ℕ) (J : ℝ) (Ω : ℝ × ℝ)
    (C : ℝ × Trial N → FiniteAcousticSectionCoefficients) (s : ℝ) (q : ℝ × Trial N) :
    finiteAcousticTrialField N J Ω
      (fun p => finiteAcousticReverseSections (C (s - p.1, p.2))) q =
        -finiteAcousticTrialField N J Ω C (s - q.1, q.2) := by
  unfold finiteAcousticTrialField
  rw [acousticTrialSectionRhs_reverse, map_neg, map_neg]
  rfl

/-- The reflected mass and spatial fluxes are symmetric on the trial domain. -/
theorem finiteAcousticReversedTrialCoefficients_isSymm (N : ℕ)
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ s : ℝ)
    (B : ℝ → C(X, FiniteAcousticBackground)) {q : ℝ × Trial N}
    (hq : (s - q.1, q.2) ∈ finiteAcousticTrialDomain N mode ε α ℓ γ B) (x : X) :
    let C := finiteAcousticReversedTrialCoefficients N mode hε α ℓ δ γ s B q
    (Matrix.of (C.1 x)).IsSymm ∧ ∀ j, (Matrix.of (C.2.1 j x)).IsSymm := by
  have he := finiteAcousticTrialCoefficients_apply N mode hε α ℓ δ γ B hq x
  obtain ⟨hM, hS⟩ := finite_point_coefficients_symmetric mode ε α ℓ δ γ
    (finiteAcousticTrialPoint N B (s - q.1, q.2) x)
  refine ⟨?_, fun j => ?_⟩
  · exact (congrArg (fun C => (Matrix.of C.1).IsSymm) he).mpr hM
  · have hj := (congrArg (fun C => (Matrix.of (C.2.1 j)).IsSymm) he).mpr (hS j)
    exact hj.neg

/-- The system (6.6), left traces: the actual reflected coefficients give a local Galerkin solution
at a fixed cutoff, by the forward section IVP. -/
theorem exists_finiteAcousticReversedTrial_ivp (N : ℕ) (mode : FiniteGraphNormalization)
    {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ J s : ℝ) (Ω : ℝ × ℝ)
    {B : ℝ → C(X, FiniteAcousticBackground)} (hB : ContDiff ℝ ∞ B) (g : H)
    (hg : (s, (Trial N).orthogonalProjectionOnto g) ∈
      finiteAcousticPositiveTube N mode hε α ℓ δ γ B) :
    let C := finiteAcousticReversedTrialCoefficients N mode hε α ℓ δ γ s B
    ∃ u : ℝ → Trial N, u 0 = (Trial N).orthogonalProjectionOnto g ∧
      ∃ T > (0 : ℝ), ∀ r ∈ Icc 0 T,
        (s - r, u r) ∈ finiteAcousticPositiveTube N mode hε α ℓ δ γ B ∧
        HasDerivAt u (-finiteAcousticNonlinearField N mode hε α ℓ δ γ J Ω B (s - r, u r)) r ∧
        FiniteAcousticProjectedEquation N J Ω (C (r, u r)) (u r)
          (-finiteAcousticNonlinearField N mode hε α ℓ δ γ J Ω B (s - r, u r)) := by
  intro C
  let U := (fun q : ℝ × Trial N => (s - q.1, q.2)) ⁻¹'
    finiteAcousticPositiveTube N mode hε α ℓ δ γ B
  have hU : IsOpen U := (isOpen_finiteAcousticPositiveTube N mode hε α ℓ δ γ hB).preimage
    (contDiff_reflect_trialTime N s).continuous
  have hzero : (0, (Trial N).orthogonalProjectionOnto g) ∈ U := by
    change (s - 0, (Trial N).orthogonalProjectionOnto g) ∈
      finiteAcousticPositiveTube N mode hε α ℓ δ γ B
    rwa [sub_zero]
  obtain ⟨u, hu, T, hT, hsol⟩ := exists_finiteAcousticTrial_ivp N J Ω C hU g hzero
    (fun q hq => contDiffAt_finiteAcousticReversedTrialCoefficients N mode hε α ℓ δ γ s hB
      (show (s - q.1, q.2) ∈ finiteAcousticPositiveTube N mode hε α ℓ δ γ B from hq).1)
    (fun q hq => finiteAcousticPositiveTube_mass_unit N mode hε α ℓ δ γ
      (show (s - q.1, q.2) ∈ finiteAcousticPositiveTube N mode hε α ℓ δ γ B from hq))
  refine ⟨u, hu, T, hT, fun r hr => ?_⟩
  obtain ⟨hp, hd, he⟩ := hsol r hr
  change FiniteAcousticProjectedEquation N J Ω (C (r, u r)) (u r)
    (finiteAcousticTrialField N J Ω C (r, u r)) at he
  have hf : finiteAcousticTrialField N J Ω C (r, u r) =
      -finiteAcousticNonlinearField N mode hε α ℓ δ γ J Ω B (s - r, u r) :=
    finiteAcousticTrialField_reversed N J Ω _ s _
  rw [hf] at hd he
  exact ⟨hp, hd, he⟩

/-- The system (6.6), left traces: the secant and mass margins of the actual trace give a reversed
Galerkin IVP at every sufficiently large cutoff. -/
theorem exists_finiteAcousticReversedTrials_of_wordBound
    (m : ℕ) (hm : 4 ≤ m) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ : ℝ) {J : ℝ} (hJ : 4 ≤ J) (Ω : ℝ × ℝ) (s : ℝ)
    {B : ℝ → C(X, FiniteAcousticBackground)} (hB : ContDiff ℝ ∞ B)
    (g : C(X, Fin 6 → ℝ)) {Q : ℝ}
    (hg : FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 g) Q)
    (hD : ∀ x, (B s x, g x) ∈ finiteAcousticPointDomain mode ε α ℓ γ)
    {c : ℝ} (hc : 0 < c)
    (hM : ∀ x (z : Fin 6 → ℝ), c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ (B s x, g x)).1 *ᵥ z)) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ u : ℝ → Trial N,
      u 0 = (Trial N).orthogonalProjectionOnto (shiftedAcousticArrayToL2 g) ∧
      ∃ T > (0 : ℝ), ∀ r ∈ Icc 0 T,
        (s - r, u r) ∈ finiteAcousticPositiveTube N mode hε α ℓ δ γ B ∧
        HasDerivAt u (-finiteAcousticNonlinearField N mode hε α ℓ δ γ J Ω B (s - r, u r)) r ∧
        FiniteAcousticProjectedEquation N J Ω
          (finiteAcousticReversedTrialCoefficients N mode hε α ℓ δ γ s B (r, u r)) (u r)
          (-finiteAcousticNonlinearField N mode hε α ℓ δ γ J Ω B (s - r, u r)) := by
  obtain ⟨d, hd, _⟩ := hg
  have htrace := tendsto_shiftedAcousticArrayLift_trace
    (fun _ z => norm_shiftedAcousticTrialArrayLift_le hJ z) g d
    (fun w hw => hd w (hw.trans hm))
  obtain ⟨N₀, K, _, hKD, hinit, hmass⟩ :=
    exists_finiteAcousticInitialPointMargin_of_tendsto mode hε α ℓ δ γ B s
      (shiftedAcousticArrayToL2 g) g htrace hD hc hM
  refine ⟨N₀, fun N hN => exists_finiteAcousticReversedTrial_ivp N mode hε α ℓ δ γ J s Ω hB
    (shiftedAcousticArrayToL2 g) ?_⟩
  exact mem_finiteAcousticPositiveTube_of_pointwise N mode hε α ℓ δ γ
    (fun x => hKD (hinit N hN x)) (half_pos hc) (fun x => hmass _ (hinit N hN x))

/-- At the section limit, reversing the derivative and the three non-mass
blocks is equivalent to the original pointwise equation. -/
theorem finiteAcoustic_pointEquation_reverse_iff (C : FiniteAcousticSectionCoefficients)
    (x : X) (u v : Fin 6 → ℝ) (d : Fin 4 → Fin 6 → ℝ) :
    let Cr := finiteAcousticReverseSections C
    (Matrix.of (Cr.1 x) *ᵥ (-v) + ∑ j, Matrix.of (Cr.2.1 j x) *ᵥ d j =
      Matrix.of (Cr.2.2.1 x) *ᵥ u + Cr.2.2.2 x) ↔
    (Matrix.of (C.1 x) *ᵥ v + ∑ j, Matrix.of (C.2.1 j x) *ᵥ d j =
      Matrix.of (C.2.2.1 x) *ᵥ u + C.2.2.2 x) := by
  have hn (A : C(X, Fin 6 → Fin 6 → ℝ)) : Matrix.of ((-A) x) = -Matrix.of (A x) := rfl
  change (Matrix.of (C.1 x) *ᵥ (-v) + ∑ j, Matrix.of ((-C.2.1 j) x) *ᵥ d j =
    Matrix.of ((-C.2.2.1) x) *ᵥ u + (-C.2.2.2) x) ↔ _
  simp only [hn, Matrix.mulVec_neg, Matrix.neg_mulVec, Finset.sum_neg_distrib]
  rw [show (-C.2.2.2) x = -(C.2.2.2 x) from rfl, ← neg_add, ← neg_add, neg_inj]

local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "D" => shiftedAcousticTrialTangentialDeriv

/-- The projected word energy estimate controls the absolute rate, not
merely the upper rate, so it can be used with either time orientation. -/
theorem exists_hasDerivAt_finiteAcousticTrialEnergy_abs_le
    (N m : ℕ) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ J : ℝ) (Ω : ℝ × ℝ) {B : ℝ → C(X, FiniteAcousticBackground)}
    {u : ℝ → Trial N} {t : ℝ} {v : Trial N} (hu : HasDerivAt u v t)
    (hp : (t, u t) ∈ finiteAcousticTrialDomain N mode ε α ℓ γ B)
    {A' : H →L[ℝ] H}
    (hA : HasDerivAt (fun s => finiteAcousticTrialMassOperator N mode hε α ℓ δ γ B (s, u s)) A' t)
    {P' : Letter → H →L[ℝ] H} {R T L G : ℝ}
    (hAt : ‖A'‖ ≤ T) (hP' : ∀ j, ‖P' j‖ ≤ L)
    (hword : shiftedProjectedWordNorm J m (u t) ≤ R)
    (hflux : ∀ j, HasShiftedCoefficientDeriv J j
      (continuousMatrixMultiplier (finiteAcousticGeneratorFlux Ω
        (finiteAcousticTrialCoefficients N mode hε α ℓ δ γ B (t, u t)).2.1 j)) (P' j))
    (heq : FiniteAcousticProjectedEquation N J Ω
      (finiteAcousticTrialCoefficients N mode hε α ℓ δ γ B (t, u t)) (u t) v)
    (hComm : ∀ w : List Letter, w.length ≤ m →
      ‖finiteAcousticTrialCommutedSource N J Ω
        (finiteAcousticTrialCoefficients N mode hε α ℓ δ γ B (t, u t)) (u t) v w‖ ≤ G) :
    ∃ e', HasDerivAt (fun s => finiteAcousticTrialEnergy N m mode hε α ℓ δ γ J B (s, u s)) e' t ∧
      |e'| ≤ (graphWordsThrough Letter m).card * ((T + 5 * L) * R ^ 2 + 2 * G * R) := by
  classical
  let V := Trial N
  let C := finiteAcousticTrialCoefficients N mode hε α ℓ δ γ B (t, u t)
  let P := continuousMatrixMultiplier (ν := outerTransverseMeasure)
  let M := graphGalerkinCompression V (P C.1)
  let S (x : V) := ∑ j, finiteAcousticTrialGeneratorFlux N Ω C j (D N J j x)
  let f := V.orthogonalProjectionOnto (P C.2.2.1 (u t : H) + shiftedAcousticArrayToL2 C.2.2.2)
  let g := finiteAcousticTrialCommutedSource N J Ω C (u t) v
  have he : M v + S (u t) = f := finiteAcousticProjectedEquation_expanded N J Ω C (u t) v heq
  obtain ⟨hsM, hsS⟩ := finiteAcousticTrialOperators_symmetric N mode hε α ℓ δ γ B hp
  have hsS' (i : Letter) : ((P (finiteAcousticGeneratorFlux Ω C.2.1 i)) : H →ₗ[ℝ] H).IsSymmetric := by
    rcases i with i | i
    · refine Fin.cases ?_ (fun j => ?_) i
      · simp only [finiteAcousticGeneratorFlux_inl_zero, map_smul]
        exact (hsS 0).smul (c := Ω.1) (by simp)
      · rw [show j.succ = (1 : Fin 2) by fin_cases j; rfl,
          finiteAcousticGeneratorFlux_inl_one, map_smul]
        exact (hsS 0).smul (c := Ω.2) (by simp)
    · simpa only [finiteAcousticGeneratorFlux_inr] using hsS i.succ
  have hsingle (w : List Letter) := by
    let W := graphTangentialWord (D N J) w
    have hwe : M (W v) + S (W (u t)) = g w := by
      change _ = W f - (W (M v) - M (W v)) - (W (S (u t)) - S (W (u t)))
      rw [← he, map_add]
      abel
    exact hasDerivWithinAt_graph_projected_word_energy V (s := univ) hA.hasDerivWithinAt
      (W.hasFDerivAt.comp_hasDerivAt t hu).hasDerivWithinAt hsM hsS'
      (inner_shiftedAcousticTrialTangentialDeriv_eq_neg N J)
      (fun j x => (shifted_trial_deriv_compression (hflux j) N x).trans (add_comm _ _)) hwe
  let W := graphWordsThrough Letter m
  let rate (w : List Letter) :=
    let z := graphTangentialWord (D N J) w (u t)
    inner ℝ (z : H) (A' z) + (∑ j, inner ℝ (z : H) (P' j z)) + 2 * inner ℝ z (g w)
  refine ⟨∑ w ∈ W, rate w, ?_, ?_⟩
  · apply HasDerivAt.fun_sum
    intro w _
    exact (hsingle w).1.hasDerivAt univ_mem
  · have hsum : ‖A'‖ + (∑ j, ‖P' j‖) ≤ T + 5 * L := by
      apply add_le_add hAt
      calc
        _ ≤ ∑ _ : Letter, L := Finset.sum_le_sum fun j _ => hP' j
        _ = _ := by simp
    calc
      |∑ w ∈ W, rate w| ≤ ∑ w ∈ W, |rate w| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ W, ((T + 5 * L) * R ^ 2 + 2 * G * R) := by
        apply Finset.sum_le_sum
        intro w hw
        let z := graphTangentialWord (D N J) w (u t)
        have hz : ‖z‖ ≤ R :=
          (norm_shifted_projected_word_le_word_norm (mem_graphWordsThrough.mp hw) (u t)).trans hword
        have hT := (norm_nonneg _).trans hAt
        have hL := (norm_nonneg _).trans (hP' (Sum.inl 0))
        have hG := (norm_nonneg _).trans (hComm w (mem_graphWordsThrough.mp hw))
        exact (hsingle w).2.trans (add_le_add
          (mul_le_mul hsum (pow_le_pow_left₀ (norm_nonneg z) hz 2) (sq_nonneg _) (by positivity))
          (mul_le_mul (mul_le_mul_of_nonneg_left (hComm w (mem_graphWordsThrough.mp hw)) (by norm_num))
            hz (norm_nonneg _) (by positivity)))
      _ = _ := by simp [W, mul_add]

private theorem hasDerivAt_reflect_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {v : E} {s r : ℝ} (hf : HasDerivAt f v (s - r)) :
    HasDerivAt (fun z => f (s - z)) (-v) r := by
  simpa only [Function.comp_def, neg_one_smul] using
    hf.scomp r ((hasDerivAt_id r).const_sub s)

/-- The system (6.6), left traces: on the bounded trial window, reflection changes the sign of the
energy rate and preserves its absolute bound. In particular the energy can grow by at most a uniform
linear increment from the reversed initial trace. -/
theorem exists_finiteAcousticReversedTrialEnergy_slope
    (N₀ m : ℕ) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ J : ℝ) (Ω : ℝ × ℝ) {B : ℝ → C(X, FiniteAcousticBackground)}
    (hB : ContDiff ℝ ∞ B) (s c R T : ℝ)
    (hTame : FiniteAcousticSpatialTameAtMargin N₀ m mode hε α ℓ δ γ J Ω B (s - T) c)
    {K : Set FiniteAcousticPoint} (hK : IsCompact K)
    (hKU : K ⊆ finiteAcousticPointDomain mode ε α ℓ γ) :
    ∃ Cenergy : ℝ, ∀ N ≥ N₀, ∀ u : ℝ → Trial N, ∀ S ≤ T,
      (∀ r ∈ Icc 0 S,
        (∀ x, finiteAcousticTrialPoint N B (s - r, u r) x ∈ K) ∧
        (s - r, u r) ∈ finiteAcousticPositiveTube N mode hε α ℓ δ γ B ∧
        (∀ z : H, c * ‖z‖ ^ 2 ≤ inner ℝ z
          (finiteAcousticTrialMassOperator N mode hε α ℓ δ γ B (s - r, u r) z)) ∧
        shiftedProjectedWordNorm J m (u r) ≤ R ∧
        HasDerivAt u (-finiteAcousticNonlinearField N mode hε α ℓ δ γ J Ω B (s - r, u r)) r) →
      ∀ r ∈ Icc 0 S,
        |finiteAcousticTrialEnergy N m mode hε α ℓ δ γ J B (s - r, u r) -
          finiteAcousticTrialEnergy N m mode hε α ℓ δ γ J B (s, u 0)| ≤ Cenergy * r := by
  classical
  obtain ⟨C, hC, hmassDt⟩ := exists_bound_finiteAcousticTrialMass_total mode hε α ℓ δ γ hK hKU
  obtain ⟨M, _, L, G, _, _, hsp⟩ := hTame R T K hK hKU
  have hBc : Continuous (fun t => ‖deriv B t‖) := (hB.continuous_deriv (by simp)).norm
  obtain ⟨D₀, hD₀⟩ := (isCompact_Icc (a := s - T) (b := s)).bddAbove_image hBc.continuousOn
  let D₁ := C * max D₀ (M : ℝ)
  let Cenergy : ℝ := (graphWordsThrough Letter m).card * ((D₁ + 5 * L) * R ^ 2 + 2 * G * R)
  refine ⟨Cenergy, fun N hN u S hST hsol => ?_⟩
  let v (t : ℝ) := u (s - t)
  let E (r : ℝ) := finiteAcousticTrialEnergy N m mode hε α ℓ δ γ J B (s - r, u r)
  have hRate (r : ℝ) (hr : r ∈ Icc 0 S) : ∃ d, HasDerivAt E d r ∧ ‖d‖ ≤ Cenergy := by
    obtain ⟨hKr, hpos, hcoer, hword, hu⟩ := hsol r hr
    have hrr (x : ℝ) : s - (s - x) = x := by ring
    have hv : HasDerivAt v (finiteAcousticNonlinearField N mode hε α ℓ δ γ J Ω B
        (s - r, v (s - r))) (s - r) := by
      have hu' : HasDerivAt u (-finiteAcousticNonlinearField N mode hε α ℓ δ γ J Ω B
          (s - r, u r)) (s - (s - r)) := by rwa [hrr]
      simpa only [v, hrr, neg_neg] using hasDerivAt_reflect_time hu'
    have hs : s - r ∈ Icc (s - T) (s - T + T) :=
      ⟨sub_le_sub_left (hr.2.trans hST) s, by linarith [hr.1]⟩
    obtain ⟨hv₁, _, ⟨P', hP'⟩, hComm⟩ := hsp N hN (s - r, u r) hs hKr hpos hcoer hword
    have hk : ∀ x, finiteAcousticTrialPoint N B (s - r, v (s - r)) x ∈ K := by simpa [v, hrr] using hKr
    obtain ⟨A', hAd, hAb⟩ := hmassDt N hB hv hk
    have hBds : ‖deriv B (s - r)‖ ≤ D₀ := hD₀
      (mem_image_of_mem (fun t => ‖deriv B t‖) ⟨hs.1, sub_le_self _ hr.1⟩)
    have hAb' : ‖A'‖ ≤ D₁ := hAb.trans (mul_le_mul_of_nonneg_left
      (max_le_max hBds (by simpa [v, hrr] using hv₁)) hC)
    have heq := finiteAcousticNonlinearField_projected N mode hε α ℓ δ γ J Ω hpos
    simp only [v, hrr] at hv
    obtain ⟨d, hd, hbound⟩ := exists_hasDerivAt_finiteAcousticTrialEnergy_abs_le N m mode hε
      α ℓ δ γ J Ω (u := v) (t := s - r) (by simpa [v, hrr] using hv)
      (by simpa [v, hrr] using hpos.1) hAd hAb' (fun j => (hP' j).1)
      (by simpa [v, hrr] using hword) (fun j => by simpa [v, hrr] using (hP' j).2)
      (by simpa [v, hrr] using heq) (fun w hw => by simpa [v, hrr] using hComm w hw)
    exact ⟨-d, by simpa only [E, v, hrr] using hasDerivAt_reflect_time hd,
      by simpa only [norm_neg, Real.norm_eq_abs] using hbound⟩
  choose d hd hbound using hRate
  let d' (r : ℝ) := if hr : r ∈ Icc 0 S then d r hr else 0
  have hder (r : ℝ) (hr : r ∈ Icc 0 S) : HasDerivWithinAt E (d' r) (Icc 0 S) r := by
    simpa only [d', dite_eq_left hr] using (hd r hr).hasDerivWithinAt (s := Icc 0 S)
  have hle (r : ℝ) (hr : r ∈ Ico 0 S) : ‖d' r‖ ≤ Cenergy := by
    simpa only [d', dite_eq_left (Ico_subset_Icc_self hr)] using hbound r (Ico_subset_Icc_self hr)
  intro r hr
  simpa only [E, sub_zero, Real.norm_eq_abs] using
    norm_image_sub_le_of_norm_deriv_le_segment' hder hle r hr

private theorem shiftedCoefficientEntryL2_neg
    (A : C(X, Fin 6 → Fin 6 → ℝ)) (i j : Fin 6) :
    shiftedCoefficientEntryL2 (-A) i j = -shiftedCoefficientEntryL2 A i j := by
  unfold shiftedCoefficientEntryL2
  rw [← map_neg]
  congr 1

private theorem hasShiftedCoefficientDeriv_matrix_neg {J : ℝ} {i : Letter}
    {A B : C(X, Fin 6 → Fin 6 → ℝ)}
    (h : HasShiftedCoefficientDeriv J i (continuousMatrixMultiplier A) (continuousMatrixMultiplier B)) :
    HasShiftedCoefficientDeriv J i (continuousMatrixMultiplier (-A)) (continuousMatrixMultiplier (-B)) := by
  rw [← neg_one_smul ℝ A, ← neg_one_smul ℝ B, map_smul, map_smul]
  exact coefficientDeriv_smul h (-1)

/-- Reflection preserves the low supremum and high `L²` bounds on every
coefficient word. The flux and lower words acquire a minus sign at every
order, not a sign depending on the order of the word. -/
def FiniteAcousticTrialMatrixWords.reverse {J : ℝ} {m : ℕ} {L B : ℝ}
    {C : FiniteAcousticSectionCoefficients} (A : FiniteAcousticTrialMatrixWords J m L B C) :
    FiniteAcousticTrialMatrixWords J m L B (finiteAcousticReverseSections C) where
  mass := A.mass
  lower p := -A.lower p
  flux j p := -A.flux j p
  mass_nil := A.mass_nil
  lower_nil := congrArg Neg.neg A.lower_nil
  flux_nil j := congrArg Neg.neg (A.flux_nil j)
  deriv p hp i := by
    obtain ⟨hm, hl, hf⟩ := A.deriv p hp i
    exact ⟨hm, hasShiftedCoefficientDeriv_matrix_neg hl, fun j => hasShiftedCoefficientDeriv_matrix_neg (hf j)⟩
  low p hp := by simpa only [norm_neg] using A.low p hp
  l2 p hp i j := by simpa only [shiftedCoefficientEntryL2_neg, norm_neg] using A.l2 p hp i j

/-- The section coefficients for the continuous reflected equation,
substituted at the same state and at the original time `s - r`. -/
noncomputable def finiteAcousticReversedSectionCoefficients (mode : FiniteGraphNormalization)
    {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ s : ℝ) (B : ℝ → C(X, FiniteAcousticBackground))
    (r : ℝ) (g : C(X, Fin 6 → ℝ)) : FiniteAcousticSectionCoefficients :=
  finiteAcousticReverseSections
    (finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B (s - r)).prodMk g))

/-- Reflecting a continuous evolution gives the exact signed limiting equation,
including its one-sided time derivative at the two endpoints. -/
theorem FiniteAcousticLocalEvolution.reflect_equation
    {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0}
    {α ℓ δ γ J s T c : ℝ} {Ω : ℝ × ℝ} {k : ℕ}
    {B : ℝ → C(X, FiniteAcousticBackground)} {g : C(X, Fin 6 → ℝ)}
    {G : List Letter → ℝ → C(X, Fin 6 → ℝ)} {V : ℝ → C(X, Fin 6 → ℝ)}
    (he : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B (s - T) s c k g G V)
    {r : ℝ} (hr : r ∈ Icc 0 T) :
    HasDerivWithinAt (fun z => G [] (s - z)) (-V (s - r)) (Icc 0 T) r ∧
    ∀ x, (B (s - r) x, G [] (s - r) x) ∈ finiteAcousticPointDomain mode ε α ℓ γ ∧
      let C := finiteAcousticReversedSectionCoefficients mode hε α ℓ δ γ s B r (G [] (s - r))
      (∀ z : Fin 6 → ℝ, c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of (C.1 x) *ᵥ z)) ∧
      Matrix.of (C.1 x) *ᵥ (-V (s - r) x) +
        (∑ j, Matrix.of (C.2.1 j x) *ᵥ
          finiteAcousticClockDirections Ω (fun i => G [i] (s - r) x) j) =
        Matrix.of (C.2.2.1 x) *ᵥ G [] (s - r) x + C.2.2.2 x := by
  have hρ : MapsTo (fun z : ℝ => s - z) (Icc 0 T) (Icc (s - T) s) :=
    fun _ hz => ⟨sub_le_sub_left hz.2 s, sub_le_self s hz.1⟩
  obtain ⟨hder, hpt⟩ := he.2.2.2.2 (s - r) (hρ hr)
  refine ⟨?_, fun x => ?_⟩
  · simpa only [Function.comp_def, neg_one_smul] using
      hder.scomp r ((hasDerivAt_id r).const_sub s).hasDerivWithinAt hρ
  · obtain ⟨hD, hM, hEq⟩ := hpt x
    exact ⟨hD, hM, (finiteAcoustic_pointEquation_reverse_iff _ x _ _ _).mpr hEq⟩

/-- The reflected fixed-cutoff equation has the usual compact-containment
continuation criterion, on the reflected positive tube. -/
theorem exists_maximal_finiteAcousticReversedTrial (N : ℕ) (mode : FiniteGraphNormalization)
    {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ J s : ℝ) (Ω : ℝ × ℝ)
    {B : ℝ → C(X, FiniteAcousticBackground)} (hB : ContDiff ℝ ∞ B) {g : Trial N}
    (hg : (s, g) ∈ finiteAcousticPositiveTube N mode hε α ℓ δ γ B) :
    let U := (fun q : ℝ × Trial N => (s - q.1, q.2)) ⁻¹'
      finiteAcousticPositiveTube N mode hε α ℓ δ γ B
    let F := fun q : ℝ × Trial N => -finiteAcousticNonlinearField N mode hε α ℓ δ γ J Ω B
      (s - q.1, q.2)
    let Sol := fun (u : ℝ → Trial N) r => (r, u r) ∈ U ∧ HasDerivAt u (F (r, u r)) r
    ∃ u : ℝ → Trial N, u 0 = g ∧
      ((∀ r ∈ Ici 0, Sol u r) ∨ ∃ b > (0 : ℝ), (∀ r ∈ Ico 0 b, Sol u r) ∧
        (∀ d > b, ¬ ∃ v : ℝ → Trial N, v 0 = g ∧ ∀ r ∈ Icc 0 d, Sol v r) ∧
        ∀ K ⊆ U, IsCompact K → ∃ r ∈ Ico 0 b, (r, u r) ∉ K) := by
  intro U F Sol
  have hU : IsOpen U := (isOpen_finiteAcousticPositiveTube N mode hε α ℓ δ γ hB).preimage
    (contDiff_reflect_trialTime N s).continuous
  have hzero : (0, g) ∈ U := by
    change (s - 0, g) ∈ finiteAcousticPositiveTube N mode hε α ℓ δ γ B
    rwa [sub_zero]
  have hF (q : ℝ × Trial N) (hq : q ∈ U) : ContDiffAt ℝ 1 F q := by
    have h := contDiffAt_finiteAcousticNonlinearField N mode hε α ℓ δ γ J Ω hB
      (show (s - q.1, q.2) ∈ finiteAcousticPositiveTube N mode hε α ℓ δ γ B from hq)
    exact ((h.comp q (contDiff_reflect_trialTime N s).contDiffAt).neg).of_le (by simp)
  obtain ⟨u, hu, hall | ⟨b, hb, hloc, hmax⟩⟩ := exists_maximal_trial_field hU hF hzero
  · exact ⟨u, hu, Or.inl hall⟩
  · refine ⟨u, hu, Or.inr ⟨b, hb, hloc, hmax, fun K hKU hK => ?_⟩⟩
    by_contra! hcon
    obtain ⟨d, hd, v, heq, hv⟩ := exists_extend_trial_field_of_isCompact hU hK hKU hF
      hb hcon (fun r hr => (hloc r hr).2)
    exact hmax d hd ⟨v, (heq ⟨le_rfl, hb⟩).trans hu, hv⟩

private theorem exists_finiteAcousticTrialWindow_with_mass_margin
    (N₀ : ℕ) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ : ℝ)
    {B : ℝ → C(X, FiniteAcousticBackground)} (hB : Continuous B)
    {a c : ℝ} (hc : 0 < c) (g : H) {K₀ : Set FiniteAcousticPoint}
    (hK₀ : IsCompact K₀) (hK₀U : K₀ ⊆ finiteAcousticPointDomain mode ε α ℓ γ)
    (hinit : ∀ N ≥ N₀, ∀ x, finiteAcousticTrialPoint N B
      (a, (Trial N).orthogonalProjectionOnto g) x ∈ K₀)
    (hM₀ : ∀ p ∈ K₀, ∀ z : Fin 6 → ℝ, c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1 *ᵥ z)) :
    ∃ T > (0 : ℝ), ∃ η > (0 : ℝ), ∃ K : Set FiniteAcousticPoint,
      IsCompact K ∧ K ⊆ finiteAcousticPointDomain mode ε α ℓ γ ∧
      (∀ p ∈ K, ∀ z : Fin 6 → ℝ, (c / 2) * (∑ i, z i ^ 2) ≤
        z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1 *ᵥ z)) ∧
      ∀ N ≥ N₀, ∀ (m : ℕ) (J R : ℝ) (p : ℝ × Trial N),
        p ∈ finiteAcousticTrialWindow N m J a T R η ((Trial N).orthogonalProjectionOnto g) →
        ∀ x, finiteAcousticTrialPoint N B p x ∈ K := by
  obtain ⟨r, hr, hcompact, hsub, hmargin⟩ :=
    exists_finiteAcousticPointMass_margin mode hε α ℓ δ γ hK₀ hK₀U hc hM₀
  have hcv : ContinuousAt (fun t => ‖B t - B a‖) a := (hB.continuousAt.sub continuousAt_const).norm
  obtain ⟨s, hs, hsmall⟩ := eventually_nhds_iff_ball.mp
    (hcv.eventually_lt continuousAt_const (by simpa using hr))
  refine ⟨s / 2, half_pos hs, r, hr, cthickening r K₀, hcompact, hsub, hmargin, ?_⟩
  intro N hN m J R p hp x
  let u₀ := (Trial N).orthogonalProjectionOnto g
  let lift := shiftedAcousticTrialArrayLift N
  change p.1 ∈ Icc a (a + s / 2) ∧ _ ∧ ‖lift (p.2 - u₀)‖ ≤ r at hp
  have htime : p.1 ∈ ball a s := by
    rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hp.1.1)]
    linarith [hp.1.2]
  apply mem_cthickening_of_dist_le _ _ _ _ (hinit N hN x)
  rw [show p = (p.1, p.2) from rfl, finiteAcousticTrialPoint_apply,
    finiteAcousticTrialPoint_apply, Prod.dist_eq, max_le_iff, dist_eq_norm, dist_eq_norm]
  exact ⟨((B p.1 - B a).norm_coe_le_norm x).trans (hsmall p.1 htime).le,
    by
      rw [show lift p.2 x - lift u₀ x = lift (p.2 - u₀) x by rw [map_sub]; rfl]
      exact ((lift (p.2 - u₀)).norm_coe_le_norm x).trans hp.2.2⟩

/-- The system (6.6), left traces: the reflected Galerkin trajectories have a common lifespan and
the cutoff-independent state and velocity bounds. -/
theorem exists_uniform_finiteAcousticReversedTrials
    (N₀ m : ℕ) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ J : ℝ) (Ω : ℝ × ℝ) (s : ℝ) {B : ℝ → C(X, FiniteAcousticBackground)}
    (hB : ContDiff ℝ ∞ B) {c : ℝ} (hc : 0 < c)
    (hTame : ∀ a, FiniteAcousticSpatialTameAtMargin N₀ m mode hε α ℓ δ γ J Ω B a (c / 2))
    (g : H) (d : List Letter → H)
    (hd : ∀ w, w.length ≤ m → HasShiftedAcousticTangentialWord J w g (d w))
    {K₀ : Set FiniteAcousticPoint} (hK₀ : IsCompact K₀)
    (hK₀U : K₀ ⊆ finiteAcousticPointDomain mode ε α ℓ γ)
    (hinit : ∀ N ≥ N₀, ∀ x, finiteAcousticTrialPoint N B
      (s, (Trial N).orthogonalProjectionOnto g) x ∈ K₀)
    (hM₀ : ∀ p ∈ K₀, ∀ z : Fin 6 → ℝ, c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1 *ᵥ z)) :
    ∃ T > (0 : ℝ), ∃ R > (0 : ℝ), ∃ M V : ℝ≥0,
      ∃ K : Set FiniteAcousticPoint, IsCompact K ∧ K ⊆ finiteAcousticPointDomain mode ε α ℓ γ ∧
      (∀ p ∈ K, ∀ z : Fin 6 → ℝ, (c / 2) * (∑ i, z i ^ 2) ≤
        z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1 *ᵥ z)) ∧
      ∀ N ≥ N₀, ∃ u : ℝ → Trial N,
        u 0 = (Trial N).orthogonalProjectionOnto g ∧
        LipschitzOnWith M (fun r => shiftedAcousticTrialArrayLift N (u r)) (Icc 0 T) ∧
        ∀ r ∈ Icc 0 T,
          (∀ x, finiteAcousticTrialPoint N B (s - r, u r) x ∈ K) ∧
          (s - r, u r) ∈ finiteAcousticPositiveTube N mode hε α ℓ δ γ B ∧
          (∀ z : H, (c / 2) * ‖z‖ ^ 2 ≤ inner ℝ z
            (finiteAcousticTrialMassOperator N mode hε α ℓ δ γ B (s - r, u r) z)) ∧
          shiftedProjectedWordNorm J m (u r) ≤ R ∧
          HasDerivAt u (-finiteAcousticNonlinearField N mode hε α ℓ δ γ J Ω B (s - r, u r)) r ∧
          shiftedProjectedWordNorm J (m - 1)
            (finiteAcousticNonlinearField N mode hε α ℓ δ γ J Ω B (s - r, u r)) ≤ V := by
  let Br (r : ℝ) := B (s - r)
  have hBr : Continuous Br := hB.continuous.comp (continuous_const.sub continuous_id)
  have hinit' N (hN : N₀ ≤ N) (x : X) : finiteAcousticTrialPoint N Br
      (0, (Trial N).orthogonalProjectionOnto g) x ∈ K₀ := by
    simpa only [finiteAcousticTrialPoint_apply, Br, sub_zero] using hinit N hN x
  obtain ⟨T₀, hT₀, η, hη, K, hK, hKU, hMK, hTube⟩ :=
    exists_finiteAcousticTrialWindow_with_mass_margin N₀ mode hε α ℓ δ γ hBr hc
      g hK₀ hK₀U hinit' hM₀
  obtain ⟨A, hA, hmass⟩ := exists_norm_finiteAcousticTrialMass_le mode hε α ℓ δ γ hK₀ hK₀U
  let Q := ∑ w ∈ graphWordsThrough Letter m, ‖d w‖ ^ 2
  let E₀ := A * Q
  let c' := c / 2
  have hc' : 0 < c' := half_pos hc
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hE₀ : 0 ≤ E₀ := mul_nonneg hA hQ
  let R := Real.sqrt (E₀ / c') + Real.sqrt Q + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hsmall : E₀ < c' * R ^ 2 := by
    have h := (sq_lt_sq₀ (Real.sqrt_nonneg (E₀ / c')) hR.le).mpr
      (show Real.sqrt (E₀ / c') < R by dsimp [R]; linarith [Real.sqrt_nonneg Q])
    rw [Real.sq_sqrt (div_nonneg hE₀ hc'.le)] at h
    exact (div_lt_iff₀ hc').mp h |>.trans_eq (mul_comm _ _)
  have htrace (N : ℕ) (hN : N₀ ≤ N) :=
    finiteAcousticTrial_initial_energy_le N m mode hε α ℓ δ γ J B s g d hd hA
      (hmass N B _ (hinit N hN))
  obtain ⟨M, V, _, _, _, _, hsp⟩ := hTame (s - T₀) R T₀ K hK hKU
  obtain ⟨Cenergy, hslope⟩ := exists_finiteAcousticReversedTrialEnergy_slope
    N₀ m mode hε α ℓ δ γ J Ω hB s c' R T₀ (hTame (s - T₀)) hK hKU
  have hEcont : ContinuousAt (fun r : ℝ => E₀ + Cenergy * r) 0 := by fun_prop
  have hMcont : ContinuousAt (fun r : ℝ => (M : ℝ) * r) 0 := by fun_prop
  obtain ⟨ρ, hρ, hcap⟩ := eventually_nhds_iff_ball.mp
    ((hEcont.eventually_lt continuousAt_const (by simpa using hsmall)).and
      (hMcont.eventually_lt continuousAt_const (by simpa using hη)))
  let S := min T₀ (ρ / 2)
  have hS : 0 < S := lt_min hT₀ (half_pos hρ)
  have hST : S ≤ T₀ := min_le_left _ _
  have hcap' (r : ℝ) (hr : r ∈ Icc 0 S) : E₀ + Cenergy * r < c' * R ^ 2 ∧ (M : ℝ) * r < η :=
    hcap r (by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
      exact hr.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hρ)))
  refine ⟨S / 2, half_pos hS, R, hR, M, V, K, hK, hKU, hMK, fun N hN => ?_⟩
  let u₀ := (Trial N).orthogonalProjectionOnto g
  let U := (fun p : ℝ × Trial N => (s - p.1, p.2)) ⁻¹'
    finiteAcousticPositiveTube N mode hε α ℓ δ γ B
  let F (p : ℝ × Trial N) := finiteAcousticNonlinearField N mode hε α ℓ δ γ J Ω B (s - p.1, p.2)
  let lift := shiftedAcousticTrialArrayLift N
  let window := finiteAcousticTrialWindow N m J 0 T₀ R η u₀
  have hgeom (p : ℝ × Trial N) (hp : p ∈ window) :
      (∀ x, finiteAcousticTrialPoint N B (s - p.1, p.2) x ∈ K) ∧ p ∈ U ∧
        ∀ z : H, c' * ‖z‖ ^ 2 ≤ inner ℝ z
          (finiteAcousticTrialMassOperator N mode hε α ℓ δ γ B (s - p.1, p.2) z) := by
    rcases p with ⟨r, u⟩
    have hKp : ∀ x, finiteAcousticTrialPoint N B (s - r, u) x ∈ K := hTube N hN m J R (r, u) hp
    have hDom : (s - r, u) ∈ finiteAcousticTrialDomain N mode ε α ℓ γ B := fun x => hKU (hKp x)
    have hMass x := hMK _ (hKp x)
    exact ⟨hKp, mem_finiteAcousticPositiveTube_of_pointwise N mode hε α ℓ δ γ hDom hc' hMass,
      finiteAcousticTrialMass_coercive N mode hε α ℓ δ γ B hDom hMass⟩
  have hvel (p : ℝ × Trial N) (hp : p ∈ window) := by
    obtain ⟨hKp, hUp, hMp⟩ := hgeom p hp
    have ht : p.1 ∈ Icc 0 T₀ := by simpa only [zero_add] using hp.1
    exact hsp N hN (s - p.1, p.2) ⟨sub_le_sub_left ht.2 s, by linarith [ht.1]⟩
      hKp hUp hMp hp.2.1
  have hword₀ : shiftedProjectedWordNorm J m u₀ ≤ R := (htrace N hN).1.trans
    (by dsimp [R]; linarith [Real.sqrt_nonneg (E₀ / c')])
  have h₀ : (0, u₀) ∈ window := by
    exact ⟨⟨le_rfl, by simpa using hT₀.le⟩, hword₀, by simp [hη.le]⟩
  have hprefix (u : ℝ → Trial N) (hu₀ : u 0 = u₀) {b : ℝ} (hb : 0 < b) (hbS : b ≤ S)
      (hu : ∀ r ∈ Ico 0 b, HasDerivAt u (-F (r, u r)) r) :
      ∀ r ∈ Ico 0 b, (r, u r) ∈ window := by
    let f (r : ℝ) := shiftedProjectedWordNorm J m (u r)
    let q (r : ℝ) := ‖lift (u r - u₀)‖
    have hcu : ContinuousOn u (Ico 0 b) := HasDerivAt.continuousOn hu
    have hf : ContinuousOn f (Ico 0 b) :=
      (continuous_shiftedProjectedWordNorm N m J).comp_continuousOn hcu
    have hq : ContinuousOn q (Ico 0 b) := (lift.continuous.comp_continuousOn
      (hcu.sub continuousOn_const)).norm
    have hwindow (r : ℝ) (hr : r ∈ Ico 0 b) (h : f r ≤ R ∧ q r ≤ η) : (r, u r) ∈ window :=
      ⟨⟨hr.1, by simpa only [zero_add] using hr.2.le.trans (hbS.trans hST)⟩, h⟩
    refine fun r hr => hwindow r hr (prefix_constraints_of_strict hb hf hq
      (by simpa only [f, hu₀] using hword₀) (by simp [q, hu₀, hη.le]) ?_ r hr)
    intro x hx hpre
    have hsub : Icc 0 x ⊆ Ico 0 b := fun r hr => ⟨hr.1, hr.2.trans_lt hx.2⟩
    have hw r (hr : r ∈ Icc 0 x) := hwindow r (hsub hr) (hpre r hr)
    have hxS := hx.2.le.trans hbS
    have hE := hslope N hN u x (hxS.trans hST) (fun r hr =>
      ⟨(hgeom _ (hw r hr)).1, (hgeom _ (hw r hr)).2.1, (hgeom _ (hw r hr)).2.2,
        (hw r hr).2.1, hu r (hsub hr)⟩) x ⟨hx.1, le_rfl⟩
    have hco := mul_shiftedProjectedWordNorm_sq_le_energy N m mode hε α ℓ δ γ J B
      (s - x, u x) (hgeom _ (hw x ⟨hx.1, le_rfl⟩)).2.2
    have hE' : finiteAcousticTrialEnergy N m mode hε α ℓ δ γ J B (s - x, u x) ≤ E₀ + Cenergy * x := by
      rw [hu₀] at hE
      have hi := (htrace N hN).2
      have hh := (le_abs_self _).trans hE
      change finiteAcousticTrialEnergy N m mode hε α ℓ δ γ J B (s, u₀) ≤ E₀ at hi
      linarith
    have hd r (hr : r ∈ Icc 0 x) : HasDerivAt (fun z => lift (u z)) (lift (-F (r, u r))) r :=
      lift.hasFDerivAt.comp_hasDerivAt r (hu r (hsub hr))
    have hdisp := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun r hr => (hd r hr).hasDerivWithinAt)
      (fun r hr => by rw [map_neg, norm_neg]; exact (hvel _ (hw r (Ico_subset_Icc_self hr))).1)
      x ⟨hx.1, le_rfl⟩
    refine ⟨(sq_lt_sq₀ (Real.sqrt_nonneg _) hR.le).mp
      ((mul_lt_mul_iff_right₀ hc').mp (hco.trans_lt (hE'.trans_lt (hcap' x ⟨hx.1, hxS⟩).1))), ?_⟩
    rw [sub_zero] at hdisp
    simpa only [q, map_sub, ← hu₀] using hdisp.trans_lt (hcap' x ⟨hx.1, hxS⟩).2
  have hstart : (s, u₀) ∈ finiteAcousticPositiveTube N mode hε α ℓ δ γ B := by
    simpa only [U, mem_preimage, sub_zero] using (hgeom _ h₀).2.1
  obtain ⟨u, hu₀, hcases⟩ :=
    exists_maximal_finiteAcousticReversedTrial N mode hε α ℓ δ γ J s Ω hB hstart
  have hsol : ∀ r ∈ Icc 0 (S / 2), (r, u r) ∈ window ∧ HasDerivAt u (-F (r, u r)) r := by
    rcases hcases with hglob | ⟨b, hb, hloc, _, hescape⟩
    · intro r hr
      have hrS : r ∈ Ico 0 S := ⟨hr.1, hr.2.trans_lt (half_lt_self hS)⟩
      exact ⟨hprefix u hu₀ hS le_rfl (fun t ht => (hglob t ht.1).2) r hrS, (hglob r hr.1).2⟩
    · have hbS : S < b := by
        by_contra! hbad
        obtain ⟨r, hr, hnot⟩ := hescape window (fun p hp => (hgeom p hp).2.1)
          (isCompact_finiteAcousticTrialWindow N m J 0 T₀ R η u₀)
        exact hnot (hprefix u hu₀ hb hbad (fun t ht => (hloc t ht).2) r hr)
      intro r hr
      have hrS : r ∈ Ico 0 S := ⟨hr.1, hr.2.trans_lt (half_lt_self hS)⟩
      exact ⟨hprefix u hu₀ hS le_rfl (fun t ht => (hloc t ⟨ht.1, ht.2.trans hbS⟩).2) r hrS,
        (hloc r ⟨hr.1, hrS.2.trans hbS⟩).2⟩
  refine ⟨u, hu₀, (convex_Icc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun r hr => (lift.hasFDerivAt.comp_hasDerivAt r (hsol r hr).2).hasDerivWithinAt)
    (fun r hr => by
      change ‖lift (-F (r, u r))‖ ≤ M
      rw [map_neg, norm_neg]
      exact (hvel _ (hsol r hr).1).1), fun r hr => ?_⟩
  obtain ⟨hw, hd⟩ := hsol r hr
  obtain ⟨hKr, hUr, hMr⟩ := hgeom _ hw
  exact ⟨hKr, hUr, hMr, hw.2.1, hd, (hvel _ hw).2.1⟩

/-- The system (6.6), left traces: starting from an actual top-order trace, the reflected projected
equations have a common positive lifespan. The tame bounds and admissible range are constructed from
the background and the trace, not assumed for the reflected trajectories. -/
theorem exists_uniform_finiteAcousticReversedTrials_of_wordBound
    (m : ℕ) (hm : 10 ≤ m) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ : ℝ) {J : ℝ} (hJ : 4 ≤ J) (Ω : ℝ × ℝ) (s : ℝ)
    (B : ℝ → C(X, FiniteAcousticBackground))
    (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (x : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), x) = F (t, (θ, x)))
    (g : C(X, Fin 6 → ℝ)) {Q : ℝ}
    (hg : FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 g) Q)
    (hD : ∀ x, (B s x, g x) ∈ finiteAcousticPointDomain mode ε α ℓ γ)
    {c : ℝ} (hc : 0 < c)
    (hM : ∀ x (z : Fin 6 → ℝ), c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ (B s x, g x)).1 *ᵥ z)) :
    ∃ (N₀ : ℕ) (T : ℝ), 0 < T ∧ ∃ R > (0 : ℝ), ∃ M L : ℝ≥0,
      ∃ K : Set FiniteAcousticPoint, IsCompact K ∧ K ⊆ finiteAcousticPointDomain mode ε α ℓ γ ∧
      (∀ p ∈ K, ∀ z : Fin 6 → ℝ, (c / 4) * (∑ i, z i ^ 2) ≤
        z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1 *ᵥ z)) ∧
      ∀ N ≥ N₀, ∃ u : ℝ → Trial N,
        u 0 = (Trial N).orthogonalProjectionOnto (shiftedAcousticArrayToL2 g) ∧
        LipschitzOnWith M (fun r => shiftedAcousticTrialArrayLift N (u r)) (Icc 0 T) ∧
        (∀ w : List Letter, w.length ≤ m - 1 →
          LipschitzOnWith L (fun r => (graphTangentialWord (D N J) w (u r) : H)) (Icc 0 T)) ∧
        ∀ r ∈ Icc 0 T,
          let v := -finiteAcousticNonlinearField N mode hε α ℓ δ γ J Ω B (s - r, u r)
          (∀ x, finiteAcousticTrialPoint N B (s - r, u r) x ∈ K) ∧
          (s - r, u r) ∈ finiteAcousticPositiveTube N mode hε α ℓ δ γ B ∧
          (∀ z : H, (c / 4) * ‖z‖ ^ 2 ≤ inner ℝ z
            (finiteAcousticTrialMassOperator N mode hε α ℓ δ γ B (s - r, u r) z)) ∧
          shiftedProjectedWordNorm J m (u r) ≤ R ∧ HasDerivAt u v r ∧
          shiftedProjectedWordNorm J (m - 1) v ≤ L ∧
          FiniteAcousticProjectedEquation N J Ω
            (finiteAcousticReversedTrialCoefficients N mode hε α ℓ δ γ s B (r, u r)) (u r) v := by
  obtain ⟨d, hd, _⟩ := hg
  obtain ⟨hBt, hBc, hBd⟩ := finiteAcousticBackground_regular_of_ambient J B F hF hB
  let g₀ := shiftedAcousticArrayToL2 g
  have htrace := tendsto_shiftedAcousticArrayLift_trace (fun _ z => norm_shiftedAcousticTrialArrayLift_le hJ z)
    g d (fun w hw => hd w (hw.trans (by omega : 4 ≤ m)))
  obtain ⟨N₀, K₀, hK₀, hK₀U, hinit, hM₀⟩ :=
    exists_finiteAcousticInitialPointMargin_of_tendsto mode hε α ℓ δ γ B s g₀ g htrace hD hc hM
  have htame (a : ℝ) := finiteAcousticSpatialTame_of_continuous_background_words N₀ m hm mode hε α ℓ δ γ
    Ω hJ B a (half_pos (half_pos hc)) (fun w _ => hBc w) (fun t w j x _ => hBd t w j x 0)
  obtain ⟨T, hT, R, hR, M, L, K, hK, hKU, hMK, hsol⟩ :=
    exists_uniform_finiteAcousticReversedTrials N₀ m mode hε α ℓ δ γ J Ω s hBt
      (half_pos hc) htame g₀ d hd hK₀ hK₀U hinit hM₀
  refine ⟨N₀, T, hT, R, hR, M, L, K, hK, hKU,
    (by rw [show c / 4 = c / 2 / 2 by ring]; exact hMK), fun N hN => ?_⟩
  obtain ⟨u, hu₀, hLip, hu⟩ := hsol N hN
  let v (r : ℝ) := -finiteAcousticNonlinearField N mode hε α ℓ δ γ J Ω B (s - r, u r)
  have hneg (n : ℕ) (z : Trial N) : shiftedProjectedWordNorm J n (-z) = shiftedProjectedWordNorm J n z := by
    simp only [shiftedProjectedWordNorm, map_neg, norm_neg]
  have hvel r (hr : r ∈ Icc 0 T) : shiftedProjectedWordNorm J (m - 1) (v r) ≤ L := by
    simpa only [v, hneg] using (hu r hr).2.2.2.2.2
  refine ⟨u, hu₀, hLip, fun w hw => lipschitzOnWith_finiteAcousticTrial_words
    (fun r hr => (hu r hr).2.2.2.2.1) hvel w hw, fun r hr => ?_⟩
  obtain ⟨hKr, hpos, hmass, hword, hder, _⟩ := hu r hr
  refine ⟨hKr, hpos, by simpa only [show c / 2 / 2 = c / 4 by ring] using hmass,
    hword, hder, hvel r hr, ?_⟩
  let C := finiteAcousticReversedTrialCoefficients N mode hε α ℓ δ γ s B
  have he := finiteAcousticTrialField_projected N J Ω C (r, u r)
    (finiteAcousticPositiveTube_mass_unit N mode hε α ℓ δ γ hpos)
  change FiniteAcousticProjectedEquation N J Ω (C (r, u r)) (u r)
    (finiteAcousticTrialField N J Ω C (r, u r)) at he
  exact (finiteAcousticTrialField_reversed N J Ω
    (finiteAcousticTrialCoefficients N mode hε α ℓ δ γ B) s (r, u r)) ▸ he

private theorem uniformContinuous_finiteAcousticReverseSections :
    UniformContinuous finiteAcousticReverseSections :=
  uniformContinuous_fst.prodMk ((uniformContinuous_pi.mpr fun j =>
    ((uniformContinuous_pi.mp (uniformContinuous_fst.comp uniformContinuous_snd)) j).neg).prodMk
    ((uniformContinuous_fst.comp (uniformContinuous_snd.comp uniformContinuous_snd)).neg.prodMk
      (uniformContinuous_snd.comp (uniformContinuous_snd.comp uniformContinuous_snd)).neg))

/-- Strong state and flux limits of the actual reflected trials solve the
unprojected reflected equation. The convergence of the normal derivative
uses only coercivity of the unchanged mass and the signed projected equation. -/
theorem exists_finiteAcousticReversedNormal_of_limits
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ J : ℝ) (Ω : ℝ × ℝ) (s : ℝ) {B : ℝ → C(X, FiniteAcousticBackground)}
    (hB : ContDiff ℝ ∞ B) {T c : ℝ} (hT : 0 ≤ T) (hc : 0 < c)
    {degree : ℕ → ℕ} (hdeg : Tendsto degree atTop atTop)
    (u : (n : ℕ) → ℝ → Trial (degree n))
    (U : ℝ → H) (W : Fin 4 → ℝ → H) (G : ℝ → C(X, Fin 6 → ℝ))
    (hU : TendstoUniformlyOn (fun n r => (u n r : H)) U atTop (Icc 0 T))
    (hW : ∀ j, TendstoUniformlyOn (fun n r =>
      (finiteAcousticTrialFluxDeriv Ω (degree n) J j (u n r) : H)) (W j) atTop (Icc 0 T))
    (hG : TendstoUniformlyOn (fun n r => shiftedAcousticTrialArrayLift (degree n) (u n r))
      G atTop (Icc 0 T))
    {K : Set FiniteAcousticPoint} (hK : IsCompact K)
    (hKU : K ⊆ finiteAcousticPointDomain mode ε α ℓ γ)
    (hPoint : ∀ n r, r ∈ Icc 0 T → ∀ x, finiteAcousticTrialPoint (degree n) B (s - r, u n r) x ∈ K)
    (hM : ∀ n r, r ∈ Icc 0 T → ∀ z : H, c * ‖z‖ ^ 2 ≤ inner ℝ z
      (finiteAcousticTrialMassOperator (degree n) mode hε α ℓ δ γ B (s - r, u n r) z))
    (hsol : ∀ n r, r ∈ Icc 0 T → HasDerivAt (u n)
      (-finiteAcousticNonlinearField (degree n) mode hε α ℓ δ γ J Ω B (s - r, u n r)) r) :
    let C (r : ℝ) := finiteAcousticReversedSectionCoefficients mode hε α ℓ δ γ s B r (G r)
    ∃ V : ℝ → H, ContinuousOn V (Icc 0 T) ∧
      TendstoUniformlyOn (fun n r =>
        ((-finiteAcousticNonlinearField (degree n) mode hε α ℓ δ γ J Ω B (s - r, u n r) :
          Trial (degree n)) : H)) V atTop (Icc 0 T) ∧
      (∀ r ∈ Icc 0 T, HasDerivWithinAt U (V r) (Icc 0 T) r ∧
        FiniteAcousticSectionEvolution (C r) (U r) (V r) (fun j => W j r)) ∧
      ∀ p ∈ Icc 0 T, ∀ q ∈ Icc 0 T, U q = U p + ∫ x in p..q, V x := by
  intro C
  let Br (r : ℝ) := B (s - r)
  have hBr : ContDiff ℝ ∞ Br := hB.comp (contDiff_const.sub contDiff_id)
  let Cₙ (n : ℕ) (r : ℝ) := finiteAcousticReversedTrialCoefficients (degree n) mode hε α ℓ δ γ s B (r, u n r)
  let v (n : ℕ) (r : ℝ) := -finiteAcousticNonlinearField (degree n) mode hε α ℓ δ γ J Ω B (s - r, u n r)
  have hC : TendstoUniformlyOn Cₙ C atTop (Icc 0 T) := by
    have hP (n : ℕ) (r : ℝ) (hr : r ∈ Icc 0 T) (x : X) :
        finiteAcousticTrialPoint (degree n) Br (r, u n r) x ∈ K := hPoint n r hr x
    exact uniformContinuous_finiteAcousticReverseSections.comp_tendstoUniformlyOn
      (tendstoUniformlyOn_finiteAcousticTrialCoefficients mode hε α ℓ δ γ Br u G hG hK hKU hP).2
  have hDom n r (hr : r ∈ Icc 0 T) : (s - r, u n r) ∈
      finiteAcousticTrialDomain (degree n) mode ε α ℓ γ B := fun x => hKU (hPoint n r hr x)
  have hPos n r (hr : r ∈ Icc 0 T) : (s - r, u n r) ∈
      finiteAcousticPositiveTube (degree n) mode hε α ℓ δ γ B := ⟨hDom n r hr, c, hc, hM n r hr⟩
  have hpair n r (hr : r ∈ Icc 0 T) : ContinuousAt (fun t => (t, u n t)) r :=
    ((hasDerivAt_id r).prodMk (hsol n r hr)).continuousAt
  have hCc : ContinuousOn C (Icc 0 T) := by
    apply hC.continuousOn (Eventually.of_forall ?_).frequently
    intro n r hr
    exact ((contDiffAt_finiteAcousticReversedTrialCoefficients (degree n) mode hε α ℓ δ γ s hB
      (hDom n r hr)).continuousAt.comp (hpair n r hr)).continuousWithinAt
  have hvfield n r : finiteAcousticTrialField (degree n) J Ω
      (finiteAcousticReversedTrialCoefficients (degree n) mode hε α ℓ δ γ s B) (r, u n r) = v n r :=
    finiteAcousticTrialField_reversed (degree n) J Ω _ s _
  have hvc (n : ℕ) : ContinuousOn (v n) (Icc 0 T) := by
    intro r hr
    rw [show v n = (fun t => finiteAcousticTrialField (degree n) J Ω
      (finiteAcousticReversedTrialCoefficients (degree n) mode hε α ℓ δ γ s B) (t, u n t)) from
      (funext (hvfield n)).symm]
    exact ((contDiffAt_finiteAcousticTrialField (degree n) J Ω
      (contDiffAt_finiteAcousticReversedTrialCoefficients (degree n) mode hε α ℓ δ γ s hB
        (hDom n r hr))
      (finiteAcousticPositiveTube_mass_unit (degree n) mode hε α ℓ δ γ (hPos n r hr))).continuousAt.comp
      (hpair n r hr)).continuousWithinAt
  have heq (n : ℕ) (r : ℝ) (hr : r ∈ Icc 0 T) :
      FiniteAcousticProjectedEquation (degree n) J Ω (Cₙ n r) (u n r) (v n r) := by
    rw [← hvfield]
    exact finiteAcousticTrialField_projected (degree n) J Ω _ _
      (finiteAcousticPositiveTube_mass_unit (degree n) mode hε α ℓ δ γ (hPos n r hr))
  have hM' (r : ℝ) (hr : r ∈ Icc 0 T) (z : H) : c * ‖z‖ ^ 2 ≤
      inner ℝ z (finiteAcousticEvolutionMass (C r) z) := by
    have hcont : Continuous (fun A => inner ℝ z (finiteAcousticEvolutionMass A z)) :=
      continuous_const.inner ((continuousMatrixMultiplier (ν := outerTransverseMeasure)).continuous.comp
        continuous_fst |>.clm_apply continuous_const)
    exact ge_of_tendsto (hcont.continuousAt.tendsto.comp (hC.tendsto_at hr))
      (Eventually.of_forall fun n => hM n r hr z)
  exact exists_finiteAcousticEvolution_normal_of_projected hT hc Ω hdeg Cₙ C u v U W
    hCc hC hM hM' hvc hsol heq hU hW

/-- The system (6.6), left traces: the actual reversed Galerkin solutions converge along a
subsequence to a local continuous-section solution with the prescribed top-order trace. All
order-`m` words are strongly continuous at the reflected initial endpoint, by the reflected
energy-growth estimate. -/
theorem exists_finiteAcousticReversedLocal_of_wordBound
    (m : ℕ) (hm : 10 ≤ m) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ : ℝ) {J : ℝ} (hJ : 4 ≤ J) (Ω : ℝ × ℝ) (s : ℝ)
    (B : ℝ → C(X, FiniteAcousticBackground))
    (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (x : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), x) = F (t, (θ, x)))
    (g : C(X, Fin 6 → ℝ)) {Q : ℝ}
    (hg : FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 g) Q)
    (hD : ∀ x, (B s x, g x) ∈ finiteAcousticPointDomain mode ε α ℓ γ)
    {c : ℝ} (hc : 0 < c)
    (hM : ∀ x (z : Fin 6 → ℝ), c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ (B s x, g x)).1 *ᵥ z)) :
    ∃ T > (0 : ℝ), ∃ R > (0 : ℝ),
      ∃ (G : List Letter → ℝ → C(X, Fin 6 → ℝ)) (V : ℝ → C(X, Fin 6 → ℝ)),
        let I := Icc 0 T
        G [] 0 = g ∧ ContinuousOn V I ∧
        (∀ w, w.length ≤ m - 5 → ContinuousOn (G w) I) ∧
        (∀ r ∈ I, ∀ w : List Letter, w.length < m - 5 → ∀ (j : Letter) (p : ℝ),
          HasDerivAt (fun q => (G w r).comp (finiteAcousticTangentialFlow J j q))
            ((G (j :: w) r).comp (finiteAcousticTangentialFlow J j p)) p) ∧
        (∀ r ∈ I, FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 (G [] r)) R) ∧
        (∀ r ∈ I, HasDerivWithinAt (G []) (V r) I r ∧
          ∀ x, (B (s - r) x, G [] r x) ∈ finiteAcousticPointDomain mode ε α ℓ γ ∧
            let C := finiteAcousticReversedSectionCoefficients mode hε α ℓ δ γ s B r (G [] r)
            (∀ z : Fin 6 → ℝ, (c / 4) * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of (C.1 x) *ᵥ z)) ∧
            Matrix.of (C.1 x) *ᵥ V r x +
              (∑ j, Matrix.of (C.2.1 j x) *ᵥ finiteAcousticClockDirections Ω (fun i => G [i] r x) j) =
              Matrix.of (C.2.2.1 x) *ᵥ G [] r x + C.2.2.2 x) ∧
        ∃ y : ℝ → List Letter → H,
          (∀ r ∈ I, ∀ w, w.length ≤ m → HasShiftedAcousticTangentialWord J w
            (shiftedAcousticArrayToL2 (G [] r)) (y r w)) ∧
          ∀ w, w.length ≤ m → ContinuousWithinAt (fun r => y r w) I 0 := by
  classical
  obtain ⟨N₀, T, hT, R, hR, M, L, K, hK, hKU, hMK, hTrials⟩ :=
    exists_uniform_finiteAcousticReversedTrials_of_wordBound m hm mode hε α ℓ δ γ hJ Ω s
      B F hF hB g hg hD hc hM
  obtain ⟨hBt, hBc, hBd⟩ := finiteAcousticBackground_regular_of_ambient J B F hF hB
  let I := Icc (0 : ℝ) T
  have hzero : 0 ∈ I := ⟨le_rfl, hT.le⟩
  have hJ₀ : J ≠ 0 := by linarith
  let N (n : ℕ) := n + N₀
  have hN (n : ℕ) : N₀ ≤ N n := Nat.le_add_left _ _
  have hdeg : StrictMono N := fun _ _ h => Nat.add_lt_add_right h N₀
  choose u hu₀ hLip hWordLip hsol using fun n => hTrials (N n) (hN n)
  have hL (n : ℕ) : LipschitzOnWith L (fun r => (u n r : H)) I := by
    simpa only [graphTangentialWord, ContinuousLinearMap.id_apply] using hWordLip n [] (Nat.zero_le _)
  obtain ⟨φ, hφ, U, hU⟩ := exists_subseq_finiteAcoustic_section_limit hT.le (by omega : 1 ≤ m)
    hJ₀ hR.le u (fun n r hr => (hsol n r hr).2.2.2.1) hL
  let N' := N ∘ φ
  let u' (n : ℕ) : ℝ → Trial (N' n) := u (φ n)
  let v (n : ℕ) (r : ℝ) := -finiteAcousticNonlinearField (N' n) mode hε α ℓ δ γ J Ω B (s - r, u' n r)
  have hder n r (hr : r ∈ I) : HasDerivAt (u' n) (v n r) r := (hsol (φ n) r hr).2.2.2.2.1
  have hu'c n : ContinuousOn (u' n) I := HasDerivAt.continuousOn (hder n)
  have hword n r (hr : r ∈ I) : shiftedProjectedWordNorm J m (u' n r) ≤ R :=
    (hsol (φ n) r hr).2.2.2.1
  obtain ⟨Y, hY, _, _, hYW⟩ := exists_finiteAcoustic_strong_word_limits hJ₀ hR.le u' U hU hu'c hword
  have hG (w : List Letter) (hw : w.length ≤ m - 5) :=
    exists_uniform_finiteAcoustic_lifted_word_limit
      (C := 536 * √(4 * Real.pi * J ^ 2)) (k := 4) (by positivity)
      (fun _ x => norm_shiftedAcousticTrialArrayLift_le hJ x) u' hu'c Y hY w (by omega)
  choose G hG using hG
  let Z (w : List Letter) : ℝ → C(X, Fin 6 → ℝ) := if hw : w.length ≤ m - 5 then G w hw else 0
  have hZ (w : List Letter) (hw : w.length ≤ m - 5) : Z w = G w hw := dite_eq_left hw
  have hLift (w : List Letter) (hw : w.length ≤ m - 5) (r : ℝ) (hr : r ∈ I) :
      shiftedAcousticArrayToL2 (Z w r) = Y w r := by
    rw [hZ w hw]
    exact (hG w hw).2.2 r hr
  have hZ₀ (r : ℝ) (hr : r ∈ I) : shiftedAcousticArrayToL2 (Z [] r) = U r :=
    (hLift [] (Nat.zero_le _) r hr).trans (hYW [] (by simp; omega) r hr).symm
  have hG₀ : TendstoUniformlyOn (fun n r => shiftedAcousticTrialArrayLift (N' n) (u' n r))
      (Z []) atTop I := by
    rw [hZ [] (Nat.zero_le _)]
    simpa only [graphTangentialWord, ContinuousLinearMap.id_apply] using (hG [] (Nat.zero_le _)).1
  have hzeroU : U 0 = shiftedAcousticArrayToL2 g := by
    apply tendsto_nhds_unique (hU.tendsto_at hzero)
    refine ((tendsto_shiftedAcousticTrial_starProjection (shiftedAcousticArrayToL2 g)).comp
      (hdeg.comp hφ).tendsto_atTop).congr (fun n => ?_)
    rw [hu₀ (φ n), ← Submodule.starProjection_apply]
    rfl
  let W (j : Fin 4) (r : ℝ) := finiteAcousticClockDirections Ω (fun i : Letter => Y [i] r) j
  have hW₀ (i : Letter) : TendstoUniformlyOn
      (fun n r => (D (N' n) J i (u' n r) : H)) (Y [i]) atTop I := by
    simpa only [graphTangentialWord, ContinuousLinearMap.comp_id] using hY [i] (by simp; omega)
  have hW (j : Fin 4) : TendstoUniformlyOn
      (fun n r => (finiteAcousticTrialFluxDeriv Ω (N' n) J j (u' n r) : H)) (W j) atTop I := by
    simpa only [finiteAcousticTrialFluxDeriv_coe_apply, W] using
      tendstoUniformlyOn_finiteAcousticClockDirections hW₀ Ω j
  have hPoint n r (hr : r ∈ I) : ∀ x, finiteAcousticTrialPoint (N' n) B (s - r, u' n r) x ∈ K :=
    (hsol (φ n) r hr).1
  obtain ⟨V₀, _, hV₀, hEq, hIntegral⟩ := exists_finiteAcousticReversedNormal_of_limits
    mode hε α ℓ δ γ J Ω s hBt hT.le (half_pos (half_pos hc)) (hdeg.comp hφ).tendsto_atTop
    u' U W (Z []) hU hW hG₀ hK hKU hPoint
    (fun n r hr => by
      rw [show c / 2 / 2 = c / 4 by ring]
      exact (hsol (φ n) r hr).2.2.1) hder
  have hvc n : ContinuousOn (v n) I := by
    intro r hr
    have hTime : ContinuousAt (fun t => (s - t, u' n t)) r :=
      (continuous_const.sub continuous_id).continuousAt.prodMk (hder n r hr).continuousAt
    exact (((contDiffAt_finiteAcousticNonlinearField (N' n) mode hε α ℓ δ γ J Ω hBt
      (hsol (φ n) r hr).2.1).continuousAt.comp (f := fun t => (s - t, u' n t)) hTime).neg).continuousWithinAt
  have hv5 n r (hr : r ∈ I) : shiftedProjectedWordNorm J 5 (v n r) ≤ (L : ℝ) :=
    (shifted_projected_word_norm_mono J (by omega : 5 ≤ m - 1) _).trans (hsol (φ n) r hr).2.2.2.2.2.1
  obtain ⟨V, hVc, _, hVL⟩ := exists_finiteAcoustic_continuous_normal_limit hJ L.coe_nonneg v V₀ hV₀ hvc hv5
  have hZI (p : ℝ) (hp : p ∈ I) (q : ℝ) (hq : q ∈ I) : Z [] q = Z [] p + ∫ r in p..q, V r := by
    apply shiftedAcousticArrayToL2_injective
    rw [map_add, hZ₀ q hq, hZ₀ p hp]
    have hseg : uIcc p q ⊆ I := uIcc_subset_Icc hp hq
    rw [← shiftedAcousticArrayToL2.intervalIntegral_comp_comm ((hVc.mono hseg).intervalIntegrable)]
    exact (hIntegral p hp q hq).trans (congrArg (U p + ·)
      (intervalIntegral.integral_congr fun x hx => (hVL x (hseg hx)).symm))
  obtain ⟨hlim, htop, y, hy⟩ := exists_finiteAcoustic_limit_words u' (Z []) hG₀ hword
  have hZg : Z [] 0 = g := shiftedAcousticArrayToL2_injective ((hZ₀ 0 hzero).trans hzeroU)
  let Br (r : ℝ) := B (s - r)
  have hPoint' := (tendstoUniformlyOn_finiteAcousticTrialCoefficients mode hε α ℓ δ γ Br u' (Z [])
    hG₀ hK hKU hPoint).1
  have hZc : ∀ q, q.length ≤ m - 5 → ContinuousOn (Z q) I := by
    intro q hq
    rw [hZ q hq]
    exact (hG q hq).2.1
  refine ⟨T, hT, R, hR, Z, V, hZg, hVc, hZc, ?_, htop, ?_, y, hy, ?_⟩
  · intro r hr w hw j p
    have hw' : (j :: w).length ≤ m - 5 := hw
    obtain ⟨y, hy, hj⟩ := hYW (j :: w) (by omega) r hr
    rw [hy.unique (hYW w (by omega) r hr), ← hLift w hw.le r hr, ← hLift (j :: w) hw' r hr] at hj
    exact hj.hasDerivAt_continuous_flow p
  · intro r hr
    let d₁ (j : Fin 4) := finiteAcousticClockDirections Ω (fun i : Letter => Z [i] r) j
    have hdEval (x : X) (j : Fin 4) : d₁ j x =
        finiteAcousticClockDirections Ω (fun i => Z [i] r x) j :=
      map_finiteAcousticClockDirections (ContinuousMap.evalCLM ℝ x).toLinearMap Ω _ j
    have hflux : (fun j => shiftedAcousticArrayToL2 (d₁ j)) = fun j => W j r := by
      funext j
      calc
        shiftedAcousticArrayToL2 (d₁ j) =
            finiteAcousticClockDirections Ω (fun i => shiftedAcousticArrayToL2 (Z [i] r)) j :=
          map_finiteAcousticClockDirections shiftedAcousticArrayToL2.toLinearMap Ω _ j
        _ = W j r := by
          unfold W
          rw [show (fun i : Letter => shiftedAcousticArrayToL2 (Z [i] r)) =
            fun i => Y [i] r from funext (fun i => hLift _ (by simp; omega) r hr)]
    have he : FiniteAcousticSectionEvolution
        (finiteAcousticReversedSectionCoefficients mode hε α ℓ δ γ s B r (Z [] r))
        (shiftedAcousticArrayToL2 (Z [] r)) (shiftedAcousticArrayToL2 (V r))
        (fun j => shiftedAcousticArrayToL2 (d₁ j)) := by
      rw [hZ₀ r hr, hVL r hr, hflux]
      exact (hEq r hr).2
    refine ⟨hasDerivWithinAt_of_shifted_normal_integral hVc hZI hr,
      fun x => ⟨hKU (hPoint' r hr x), ?_, ?_⟩⟩
    · have hDom (x : X) : ((Br r).prodMk (Z [] r)) x ∈ finiteAcousticPointDomain mode ε α ℓ γ :=
        hKU (hPoint' r hr x)
      intro z
      have hmEq := congrArg Prod.fst (finiteAcousticSectionCoefficientsOfPoint_apply
        mode hε α ℓ δ γ ((Br r).prodMk (Z [] r)) hDom x)
      change c / 4 * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of
        ((finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((Br r).prodMk (Z [] r))).1 x) *ᵥ z)
      change (finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((Br r).prodMk (Z [] r))).1 x =
        (finiteAcousticPointCoefficients mode ε α ℓ δ γ ((Br r).prodMk (Z [] r) x)).1 at hmEq
      rw [hmEq]
      exact hMK _ (hPoint' r hr x) z
    · simpa only [hdEval] using finiteAcousticSectionEvolution_pointwise _ _ _ _ he x
  · let Mass (r : ℝ) := continuousMatrixMultiplier (ν := outerTransverseMeasure)
        (finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((Br r).prodMk (Z [] r))).1
    let E (r : ℝ) := ∑ w ∈ graphWordsThrough Letter m, inner ℝ (y r w) (Mass r (y r w))
    have hBr : Continuous Br := hBt.continuous.comp (continuous_const.sub continuous_id)
    obtain ⟨hMc, hMs, hMp⟩ := continuousOn_finiteAcoustic_mass mode hε α ℓ δ γ Br (Z [])
      hBr.continuousOn (hZc [] (Nat.zero_le _)) (fun r hr x => hKU (hPoint' r hr x))
      (fun r hr x => hMK _ (hPoint' r hr x))
    have hc' : 0 < c / 4 := by positivity
    have hTame := finiteAcousticSpatialTame_of_continuous_background_words N₀ m hm mode hε α ℓ δ γ
      Ω hJ B (s - T) hc' (fun w _ => hBc w) (fun t w j x _ => hBd t w j x 0)
    obtain ⟨Ce, hslope⟩ := exists_finiteAcousticReversedTrialEnergy_slope N₀ m mode hε α ℓ δ γ
      J Ω hBt s (c / 4) R T hTame hK hKU
    have hy₀ : ∀ w, w.length ≤ m → HasShiftedAcousticTangentialWord J w
        (shiftedAcousticArrayToL2 g) (y 0 w) := fun w hw => hZg ▸ hy 0 hzero w hw
    have hInitial : Tendsto (fun n => finiteAcousticTrialEnergy (N' n) m mode hε α ℓ δ γ
        J Br (0, u' n 0)) atTop (𝓝 (E 0)) := by
      simpa only [E, Mass, hZg] using tendsto_finiteAcoustic_initial_trial_energy mode hε α ℓ δ γ
        Br u' (Z []) hG₀ hK hKU hPoint hMK hzero (hdeg.comp hφ).tendsto_atTop J m g hZg
        (fun n => hu₀ (φ n)) (y 0) hy₀
    have hgrowth (r : ℝ) (hr : r ∈ I) : E r ≤ E 0 + Ce * (r - 0) := by
      rw [sub_zero]
      refine finiteAcoustic_trial_energy_limit_le mode hε α ℓ δ γ Br u' (Z []) hG₀ hK hKU
        hPoint hMK hr hc' J m (fun n => hword n r hr) (hlim r hr)
        (hInitial.add tendsto_const_nhds) (fun n => ?_) (y r) (hy r hr)
      have hrate := hslope (N' n) (hN (φ n)) (u' n) T le_rfl
        (fun t ht => ⟨hPoint n t ht, (hsol (φ n) t ht).2.1, (hsol (φ n) t ht).2.2.1,
          hword n t ht, hder n t ht⟩) r hr
      have hinitEq : finiteAcousticTrialEnergy (N' n) m mode hε α ℓ δ γ J Br (0, u' n 0) =
          finiteAcousticTrialEnergy (N' n) m mode hε α ℓ δ γ J B (s, u' n 0) := by
        change finiteAcousticTrialEnergy (N' n) m mode hε α ℓ δ γ J B (s - 0, u' n 0) = _
        rw [sub_zero]
      rw [hinitEq]
      exact sub_le_iff_le_add.mp ((le_abs_self _).trans hrate) |>.trans_eq (add_comm _ _)
    exact continuousWithinAt_finiteAcoustic_word_of_energy_growth hzero
      ((shiftedAcousticArrayToL2.continuous.comp_continuousOn (hZc [] (Nat.zero_le _))) 0 hzero)
      hy htop (hMc 0 hzero) (hMs 0 hzero) (hMp 0 hzero) hc' hgrowth

/-- Right continuity at the reflected trace is left continuity in physical time. -/
theorem ContinuousWithinAt.finiteAcoustic_unreflect_trace {s T : ℝ} {Z : Type*}
    [TopologicalSpace Z] {y : ℝ → Z} (hy : ContinuousWithinAt y (Icc 0 T) 0) :
    ContinuousWithinAt (fun t => y (s - t)) (Icc (s - T) s) s := by
  have hρ : MapsTo (fun t : ℝ => s - t) (Icc (s - T) s) (Icc 0 T) := by
    intro t ht
    exact ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
  have hy' : ContinuousWithinAt y (Icc 0 T) (s - s) := by simpa only [sub_self] using hy
  exact hy'.comp (continuous_const.sub continuous_id).continuousWithinAt hρ

end NLW
