module

public import NLW.Acoustic.FiniteNonlinearLocalSolution
import NLW.Acoustic.FiniteTrialNormalVelocity
import all NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.ShiftedTorusContinuation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Order.MonotoneConvergence

/-! # Top-order section control for nonlinear acoustic restarts -/

public section

namespace NLW

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff InnerProductSpace Matrix NNReal Topology

local notation "X" => OuterTorus × UnitSphere
local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Trial" => shiftedAcousticTrial
local notation "D" => shiftedAcousticTrialTangentialDeriv
local notation "W" => graphTangentialWord
local notation "P" => fun N => Submodule.starProjection (Trial N)

/-- The full section L² norm of the actual ordered words through order
`m` has the indicated bound. -/
@[expose] def FiniteAcousticWordBound (J : ℝ) (m : ℕ) (x : H) (R : ℝ) : Prop :=
  ∃ d : List Letter → H,
    (∀ w, w.length ≤ m → HasShiftedAcousticTangentialWord J w x (d w)) ∧
    √(∑ w ∈ graphWordsThrough Letter m, ‖d w‖ ^ 2) ≤ R

/-- The bounded operation of first projecting and then taking a word at
the fixed degree. -/
noncomputable def finiteAcousticProjectedWord (J : ℝ) (w : List Letter) (N : ℕ) : H →L[ℝ] H :=
  (Trial N).subtypeL.comp ((W (D N J) w).comp (Trial N).orthogonalProjectionOnto)

private theorem finiteAcousticProjectedWord_commute {N M : ℕ} (hNM : N ≤ M)
    (J : ℝ) (w : List Letter) (x : H) :
    P N (finiteAcousticProjectedWord J w M x) = finiteAcousticProjectedWord J w N x := by
  let z := (Trial M).orthogonalProjectionOnto x
  have hz := hasShiftedAcousticTangentialWord_trial M J w z
  have he := graphTangentialWord_shiftedAcoustic_initialTrace N hz
  have hp : (Trial N).orthogonalProjectionOnto (z : H) = (Trial N).orthogonalProjectionOnto x :=
    Submodule.orthogonalProjectionOnto_starProjection_of_le (monotone_shiftedAcousticTrial hNM) x
  rw [hp] at he
  exact he.symm

private theorem exists_tendsto_of_compatible_projections (z : ℕ → H) {R : ℝ}
    (hcompat : ∀ n k : ℕ, n ≤ k → P n (z k) = z n) (hR : ∀ n, ‖z n‖ ≤ R) :
    ∃ y : H, Tendsto z atTop (𝓝 y) := by
  let a (n : ℕ) := ‖z n‖ ^ 2
  have hpy (n k : ℕ) (hnk : n ≤ k) : ‖z k - z n‖ ^ 2 = a k - a n := by
    have hp := (Trial n).norm_sq_eq_add_norm_sq_starProjection (z k)
    rw [Submodule.starProjection_orthogonal_val, hcompat n k hnk] at hp
    dsimp [a]
    linarith
  have hmono : Monotone a := fun n k hnk =>
    sub_nonneg.mp ((hpy n k hnk) ▸ sq_nonneg ‖z k - z n‖)
  have hbdd : BddAbove (range a) := ⟨R ^ 2, by
    rintro _ ⟨n, rfl⟩
    exact pow_le_pow_left₀ (norm_nonneg _) (hR n) _⟩
  have ha := tendsto_atTop_ciSup hmono hbdd
  have hCauchy : CauchySeq z := by
    apply Metric.cauchySeq_iff.mpr
    intro e he
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ha (e ^ 2 / 2) (by positivity))
    refine ⟨N, fun n hn k hk => ?_⟩
    have hdist : dist (a k) (a n) < e ^ 2 := by
      refine (dist_triangle _ (⨆ n, a n) _).trans_lt ?_
      have h₁ := hN k hk
      have h₂ := hN n hn
      rw [dist_comm] at h₂
      linarith
    have hb (n k : ℕ) (hnk : n ≤ k) (hh : dist (a k) (a n) < e ^ 2) :
        dist (z n) (z k) < e := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hmono hnk))] at hh
      rw [dist_comm, dist_eq_norm]
      have hs := hpy n k hnk
      exact (sq_lt_sq₀ (norm_nonneg _) he.le).mp (hs.trans_lt hh)
    rcases le_total n k with h | h
    · exact hb n k h hdist
    · rw [dist_comm]
      exact hb k n h (by rwa [dist_comm])
  exact cauchySeq_tendsto_of_complete hCauchy

/-- Uniform bounds for the projected words characterize the full section
word bound, including its top order. -/
theorem finiteAcousticWordBound_iff_projected (J : ℝ) (m : ℕ) (x : H) (R : ℝ) :
    FiniteAcousticWordBound J m x R ↔
      ∀ N, shiftedProjectedWordNorm J m ((Trial N).orthogonalProjectionOnto x) ≤ R := by
  constructor
  · rintro ⟨d, hd, hR⟩ N
    apply le_trans _ hR
    unfold shiftedProjectedWordNorm
    apply Real.sqrt_le_sqrt
    refine Finset.sum_le_sum fun w hw => ?_
    have h := graphTangentialWord_shiftedAcoustic_initialTrace N (hd w (mem_graphWordsThrough.mp hw))
    rw [← Submodule.norm_coe, h]
    exact pow_le_pow_left₀ (norm_nonneg _) ((Trial N).norm_starProjection_apply_le _) _
  · intro hR
    have hy (w : List Letter) (hw : w.length ≤ m) :
        ∃ y : H, Tendsto (fun N => finiteAcousticProjectedWord J w N x) atTop (𝓝 y) :=
      exists_tendsto_of_compatible_projections _ (fun _ _ h => finiteAcousticProjectedWord_commute h J w x)
        (fun N => (norm_shifted_projected_word_le_word_norm hw _).trans (hR N))
    choose d hd using hy
    let y (w : List Letter) : H := if hw : w.length ≤ m then d w hw else 0
    have hy' (w : List Letter) (hw : w.length ≤ m) :
        Tendsto (fun N => finiteAcousticProjectedWord J w N x) atTop (𝓝 (y w)) := by
      rw [show y w = d w hw from dite_eq_left hw]
      exact hd w hw
    refine ⟨y, fun w hw => ?_, ?_⟩
    · induction w with
      | nil =>
        apply tendsto_nhds_unique (tendsto_shiftedAcousticTrial_starProjection x)
        simpa only [finiteAcousticProjectedWord, graphTangentialWord, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply, Submodule.starProjection_apply, Submodule.subtypeL_apply] using hy' [] hw
      | cons i w ih =>
        have hw' : w.length ≤ m := by simp only [List.length_cons] at hw; omega
        refine ⟨y w, ih hw', hasShiftedAcousticTangentialDeriv_of_trial_pairing ?_⟩
        apply inner_shifted_tangential_limit_eq_neg (hy' w hw') (hy' (i :: w) hw)
        intro N
        exact hasShiftedAcousticTangentialDeriv_trial N J i
          (W (D N J) w ((Trial N).orthogonalProjectionOnto x))
    · have hlim : Tendsto (fun N => ∑ w ∈ graphWordsThrough Letter m,
          ‖finiteAcousticProjectedWord J w N x‖ ^ 2)
          atTop (𝓝 (∑ w ∈ graphWordsThrough Letter m, ‖y w‖ ^ 2)) :=
        tendsto_finsetSum _ (fun w hw => ((hy' w (mem_graphWordsThrough.mp hw)).norm).pow 2)
      exact le_of_tendsto (Real.continuous_sqrt.continuousAt.tendsto.comp hlim)
        (Eventually.of_forall hR)

/-- The top word bound is lower semicontinuous under strong section L²
convergence. No convergence of the highest words is required. -/
theorem finiteAcousticWordBound_of_tendsto {ι : Type*} {l : Filter ι} [NeBot l]
    {J R : ℝ} {m : ℕ} {x : H} {u : ι → H}
    (hu : Tendsto u l (𝓝 x)) (hR : ∀ᶠ n in l, FiniteAcousticWordBound J m (u n) R) :
    FiniteAcousticWordBound J m x R := by
  rw [finiteAcousticWordBound_iff_projected]
  intro N
  have hlim (w : List Letter) : Tendsto
      (fun n => ‖finiteAcousticProjectedWord J w N (u n)‖ ^ 2) l
      (𝓝 (‖finiteAcousticProjectedWord J w N x‖ ^ 2)) :=
    (((finiteAcousticProjectedWord J w N).continuous.tendsto x).comp hu).norm.pow 2
  have hsum := tendsto_finsetSum (graphWordsThrough Letter m) (fun w _ => hlim w)
  exact le_of_tendsto (Real.continuous_sqrt.continuousAt.tendsto.comp hsum)
    (hR.mono fun n hn => (finiteAcousticWordBound_iff_projected J m (u n) R).mp hn N)

/-- A uniform Galerkin word bound passes to the actual limit at each time,
including the top words and both ends of the time interval. -/
theorem finiteAcousticWordBound_of_uniform_trial_limit {a b J R : ℝ} {m : ℕ} {degree : ℕ → ℕ}
    (u : (n : ℕ) → ℝ → Trial (degree n)) (U : ℝ → H)
    (hU : TendstoUniformlyOn (fun n t => (u n t : H)) U atTop (Icc a b))
    (hR : ∀ n t, t ∈ Icc a b → shiftedProjectedWordNorm J m (u n t) ≤ R) :
    ∀ t ∈ Icc a b, FiniteAcousticWordBound J m (U t) R := by
  intro t ht
  apply finiteAcousticWordBound_of_tendsto (hU.tendsto_at ht)
  refine Eventually.of_forall fun n => ⟨fun w => (W (D (degree n) J) w (u n t) : H), ?_, ?_⟩
  · intro w _
    exact hasShiftedAcousticTangentialWord_trial (degree n) J w (u n t)
  · exact hR n t ht

/-- A continuous section trace at a finite endpoint inherits the full
word bound from the approaching trajectory. -/
theorem finiteAcousticWordBound_at_endpoint {b J R : ℝ} {m : ℕ}
    (U : ℝ → C(X, Fin 6 → ℝ)) (g : C(X, Fin 6 → ℝ))
    (hu : Tendsto U (𝓝[<] b) (𝓝 g))
    (hR : ∀ᶠ t in 𝓝[<] b, FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 (U t)) R) :
    FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 g) R :=
  finiteAcousticWordBound_of_tendsto ((shiftedAcousticArrayToL2.continuous.tendsto g).comp hu) hR

/-- Positive trial trajectories with uniform bounds yield a local evolution
that retains the full Sobolev bound of the approximations. -/
theorem exists_finiteAcousticLocalEvolution_with_subsequence
    (m : ℕ) (hm : 10 ≤ m) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ : ℝ) {J : ℝ} (Ω : ℝ × ℝ) (hJ : 4 ≤ J) {B : ℝ → C(X, FiniteAcousticBackground)}
    (hBt : ContDiff ℝ ∞ B) {a S c R : ℝ} (hS : 0 < S) (hc : 0 < c) (hR : 0 ≤ R)
    {degree : ℕ → ℕ} (hdeg : StrictMono degree) (g : C(X, Fin 6 → ℝ))
    (u : (n : ℕ) → ℝ → Trial (degree n))
    (hu₀ : ∀ n, u n a = (Trial (degree n)).orthogonalProjectionOnto (shiftedAcousticArrayToL2 g))
    {L M : ℝ≥0}
    (hL : ∀ n, LipschitzOnWith L (fun t => (u n t : H)) (Icc a (a + S)))
    (hLiftLip : ∀ n, LipschitzOnWith M (fun t => shiftedAcousticTrialArrayLift (degree n) (u n t)) (Icc a (a + S)))
    (hu : ∀ n t, t ∈ Icc a (a + S) → shiftedProjectedWordNorm J m (u n t) ≤ R)
    (hsol : ∀ n t, t ∈ Icc a (a + S) → HasDerivAt (u n)
      (finiteAcousticNonlinearField (degree n) mode hε α ℓ δ γ J Ω B (t, u n t)) t)
    (hvel : ∀ n t, t ∈ Icc a (a + S) → shiftedProjectedWordNorm J (m - 1)
      (finiteAcousticNonlinearField (degree n) mode hε α ℓ δ γ J Ω B (t, u n t)) ≤ L)
    {K : Set FiniteAcousticPoint} (hK : IsCompact K)
    (hKU : K ⊆ finiteAcousticPointDomain mode ε α ℓ γ)
    (hPoint : ∀ n t, t ∈ Icc a (a + S) → ∀ x, finiteAcousticTrialPoint (degree n) B (t, u n t) x ∈ K)
    (hMass : ∀ p ∈ K, ∀ z : Fin 6 → ℝ, c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1 *ᵥ z)) :
    ∃ (G : List Letter → ℝ → C(X, Fin 6 → ℝ)) (V : ℝ → C(X, Fin 6 → ℝ)),
      FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a (a + S) c (m - 5) g G V ∧
      LipschitzOnWith M (G []) (Icc a (a + S)) ∧
      (∃ φ : ℕ → ℕ, StrictMono φ ∧
        TendstoUniformlyOn (fun n t => shiftedAcousticTrialArrayLift (degree (φ n)) (u (φ n) t))
          (G []) atTop (Icc a (a + S))) ∧
      ∀ t ∈ Icc a (a + S), FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 (G [] t)) R := by
  classical
  let g₀ := shiftedAcousticArrayToL2 g
  let I := Icc a (a + S)
  have hab : a ≤ a + S := le_add_of_nonneg_right hS.le
  have ha : a ∈ I := ⟨le_rfl, hab⟩
  obtain ⟨φ, hφ, U, hU⟩ := exists_subseq_finiteAcoustic_section_limit hab (by omega : 1 ≤ m)
    (show J ≠ 0 by linarith) hR u hu hL
  let N' := degree ∘ φ
  let u' (n : ℕ) : ℝ → shiftedAcousticTrial (N' n) := u (φ n)
  let v (n : ℕ) (t : ℝ) :=
    finiteAcousticNonlinearField (N' n) mode hε α ℓ δ γ J Ω B (t, u' n t)
  have hsol' (n : ℕ) (t : ℝ) (ht : t ∈ I) : HasDerivAt (u' n) (v n t) t :=
    hsol (φ n) t ht
  have hUc (n : ℕ) : ContinuousOn (u' n) I := HasDerivAt.continuousOn (hsol' n)
  obtain ⟨Y, hY, _, _, hYW⟩ := exists_finiteAcoustic_strong_word_limits
    (show J ≠ 0 by linarith) hR u' U hU hUc (fun n => hu (φ n))
  have hG (w : List Letter) (hw : w.length ≤ m - 5) :=
    exists_uniform_finiteAcoustic_lifted_word_limit
      (C := 536 * √(4 * Real.pi * J ^ 2)) (k := 4) (by positivity)
      (fun _ x => norm_shiftedAcousticTrialArrayLift_le hJ x) u' hUc Y hY w (by omega)
  choose G hG using hG
  let Z (w : List Letter) : ℝ → C(X, Fin 6 → ℝ) :=
    if hw : w.length ≤ m - 5 then G w hw else 0
  have hZ (w : List Letter) (hw : w.length ≤ m - 5) : Z w = G w hw := dite_eq_left hw
  have hLift (w : List Letter) (hw : w.length ≤ m - 5) (t : ℝ) (ht : t ∈ I) :
      shiftedAcousticArrayToL2 (Z w t) = Y w t := by
    rw [hZ w hw]
    exact (hG w hw).2.2 t ht
  have hZ₀ (t : ℝ) (ht : t ∈ I) : shiftedAcousticArrayToL2 (Z [] t) = U t :=
    (hLift [] (Nat.zero_le _) t ht).trans (hYW [] (by simp; omega) t ht).symm
  have hG₀ : TendstoUniformlyOn (fun n t => shiftedAcousticTrialArrayLift (N' n) (u' n t))
      (Z []) atTop I := by
    rw [hZ [] (Nat.zero_le _)]
    simpa only [graphTangentialWord, ContinuousLinearMap.id_apply] using (hG [] (Nat.zero_le _)).1
  let w (i : Letter) : List Letter := [i]
  have hw (j : Letter) : (w j).length ≤ m - 5 := by dsimp [w]; omega
  let fluxLimit (j : Fin 4) (t : ℝ) := finiteAcousticClockDirections Ω (fun i => Y (w i) t) j
  have hW₀ (i : Letter) : TendstoUniformlyOn
      (fun n t => (shiftedAcousticTrialTangentialDeriv (N' n) J i (u' n t) : H))
      (Y (w i)) atTop I := by
    simpa only [w, graphTangentialWord, ContinuousLinearMap.comp_id] using
      hY (w i) (by dsimp [w]; omega)
  have hW (j : Fin 4) : TendstoUniformlyOn
      (fun n t => (finiteAcousticTrialFluxDeriv Ω (N' n) J j (u' n t) : H)) (fluxLimit j) atTop I := by
    simpa only [finiteAcousticTrialFluxDeriv_coe_apply, fluxLimit] using
      tendstoUniformlyOn_finiteAcousticClockDirections hW₀ Ω j
  obtain ⟨hU₀, _, V, _, hV, hE, hIntegral⟩ :=
    exists_finiteAcousticNonlinearEvolution_of_compactness mode hε α ℓ δ γ J Ω hBt hab
      hc (hdeg.comp hφ).tendsto_atTop u' g₀ (fun n => hu₀ (φ n)) hsol'
      U fluxLimit (Z []) hU hW hG₀ hK hKU (fun n => hPoint (φ n)) hMass
  have hVc (n : ℕ) : ContinuousOn (v n) I := by
    intro t ht
    have hDom : (t, u' n t) ∈ finiteAcousticTrialDomain (N' n) mode ε α ℓ γ B :=
      fun x => hKU (hPoint (φ n) t ht x)
    have htube := mem_finiteAcousticPositiveTube_of_pointwise (N' n) mode hε α ℓ δ γ hDom hc
      (fun x => hMass _ (hPoint (φ n) t ht x))
    have hf := (contDiffAt_finiteAcousticNonlinearField (N' n) mode hε α ℓ δ γ J Ω hBt
      htube).continuousAt
    have hpair : ContinuousAt (fun r => (r, u' n r)) t :=
      (HasDerivAt.prodMk (hasDerivAt_id t) (hsol' n t ht)).continuousAt
    exact (hf.comp (f := fun r => (r, u' n r)) hpair).continuousWithinAt
  have hv5 (n : ℕ) (t : ℝ) (ht : t ∈ I) : shiftedProjectedWordNorm J 5 (v n t) ≤ (L : ℝ) :=
    (shifted_projected_word_norm_mono J (by omega : 5 ≤ m - 1) _).trans
      (hvel (φ n) t ht)
  obtain ⟨V', hV'c, _, hV'L⟩ :=
    exists_finiteAcoustic_continuous_normal_limit hJ L.coe_nonneg v V hV hVc hv5
  have hPoint' := (tendstoUniformlyOn_finiteAcousticTrialCoefficients mode hε α ℓ δ γ B u' (Z [])
    hG₀ hK hKU (fun n => hPoint (φ n))).1
  have hZI (s : ℝ) (hs : s ∈ I) (t : ℝ) (ht : t ∈ I) :
      Z [] t = Z [] s + ∫ r in s..t, V' r := by
    apply shiftedAcousticArrayToL2_injective
    rw [map_add, hZ₀ t ht, hZ₀ s hs]
    have hseg : uIcc s t ⊆ I := uIcc_subset_Icc hs ht
    rw [← shiftedAcousticArrayToL2.intervalIntegral_comp_comm ((hV'c.mono hseg).intervalIntegrable)]
    exact (hIntegral s hs t ht).trans (congrArg (U s + ·)
      (intervalIntegral.integral_congr fun x hx => (hV'L x (hseg hx)).symm))
  have htop := finiteAcousticWordBound_of_uniform_trial_limit u' U hU (fun n => hu (φ n))
  have hLip : LipschitzOnWith M (Z []) I := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    exact le_of_tendsto ((hG₀.tendsto_at hs).dist (hG₀.tendsto_at ht))
      (Eventually.of_forall fun n => (hLiftLip (φ n)).dist_le_mul s hs t ht)
  refine ⟨Z, V', ⟨shiftedAcousticArrayToL2_injective ((hZ₀ a ha).trans hU₀),
    hV'c, fun q hq => by rw [hZ q hq]; exact (hG q hq).2.1, ?_, ?_⟩, hLip, ⟨φ, hφ, hG₀⟩, ?_⟩
  · intro t ht q hq j s
    have hq' : (j :: q).length ≤ m - 5 := hq
    obtain ⟨y, hy, hj⟩ := hYW (j :: q) (by omega) t ht
    rw [hy.unique (hYW q (by omega) t ht), ← hLift q hq.le t ht, ← hLift (j :: q) hq' t ht] at hj
    exact hj.hasDerivAt_continuous_flow s
  · intro t ht
    have hDom (x : X) : (B t x, Z [] t x) ∈ finiteAcousticPointDomain mode ε α ℓ γ :=
      hKU (hPoint' t ht x)
    let d₁ (j : Fin 4) := finiteAcousticClockDirections Ω (fun i => Z (w i) t) j
    have hdEval (x : X) (j : Fin 4) : d₁ j x =
        finiteAcousticClockDirections Ω (fun i => Z [i] t x) j :=
      map_finiteAcousticClockDirections (ContinuousMap.evalCLM ℝ x).toLinearMap Ω _ j
    have hflux : (fun j => shiftedAcousticArrayToL2 (d₁ j)) = fun j => fluxLimit j t := by
      funext j
      calc
        shiftedAcousticArrayToL2 (d₁ j) =
            finiteAcousticClockDirections Ω (fun i => shiftedAcousticArrayToL2 (Z (w i) t)) j :=
          map_finiteAcousticClockDirections shiftedAcousticArrayToL2.toLinearMap Ω _ j
        _ = fluxLimit j t := by
          unfold fluxLimit
          rw [show (fun i => shiftedAcousticArrayToL2 (Z (w i) t)) =
            fun i => Y (w i) t from funext (fun i => hLift _ (hw i) t ht)]
    have he : FiniteAcousticSectionEvolution
        (finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B t).prodMk (Z [] t)))
        (shiftedAcousticArrayToL2 (Z [] t)) (shiftedAcousticArrayToL2 (V' t))
        (fun j => shiftedAcousticArrayToL2 (d₁ j)) := by
      rw [hZ₀ t ht, hV'L t ht, hflux]
      exact (hE t ht).2
    refine ⟨hasDerivWithinAt_of_shifted_normal_integral hV'c hZI ht, fun x => ⟨hDom x, ?_, ?_⟩⟩
    swap
    · simpa only [hdEval] using finiteAcousticSectionEvolution_pointwise _ _ _ _ he x
    intro z
    have hMassEq : (finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ
        ((B t).prodMk (Z [] t))).1 x =
        (finiteAcousticPointCoefficients mode ε α ℓ δ γ (B t x, Z [] t x)).1 :=
      congrArg Prod.fst (finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ
        ((B t).prodMk (Z [] t)) hDom x)
    rw [hMassEq]
    exact hMass _ (hPoint' t ht x) z

  · intro t ht
    rw [hZ₀ t ht]
    exact htop t ht

theorem exists_finiteAcousticLocalEvolution_of_uniform_trials
    (m : ℕ) (hm : 10 ≤ m) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ : ℝ) {J : ℝ} (Ω : ℝ × ℝ) (hJ : 4 ≤ J) {B : ℝ → C(X, FiniteAcousticBackground)}
    (hBt : ContDiff ℝ ∞ B) {a S c R : ℝ} (hS : 0 < S) (hc : 0 < c) (hR : 0 ≤ R)
    {degree : ℕ → ℕ} (hdeg : StrictMono degree) (g : C(X, Fin 6 → ℝ))
    (u : (n : ℕ) → ℝ → Trial (degree n))
    (hu₀ : ∀ n, u n a = (Trial (degree n)).orthogonalProjectionOnto (shiftedAcousticArrayToL2 g))
    {L M : ℝ≥0}
    (hL : ∀ n, LipschitzOnWith L (fun t => (u n t : H)) (Icc a (a + S)))
    (hLiftLip : ∀ n, LipschitzOnWith M (fun t => shiftedAcousticTrialArrayLift (degree n) (u n t)) (Icc a (a + S)))
    (hu : ∀ n t, t ∈ Icc a (a + S) → shiftedProjectedWordNorm J m (u n t) ≤ R)
    (hsol : ∀ n t, t ∈ Icc a (a + S) → HasDerivAt (u n)
      (finiteAcousticNonlinearField (degree n) mode hε α ℓ δ γ J Ω B (t, u n t)) t)
    (hvel : ∀ n t, t ∈ Icc a (a + S) → shiftedProjectedWordNorm J (m - 1)
      (finiteAcousticNonlinearField (degree n) mode hε α ℓ δ γ J Ω B (t, u n t)) ≤ L)
    {K : Set FiniteAcousticPoint} (hK : IsCompact K)
    (hKU : K ⊆ finiteAcousticPointDomain mode ε α ℓ γ)
    (hPoint : ∀ n t, t ∈ Icc a (a + S) → ∀ x, finiteAcousticTrialPoint (degree n) B (t, u n t) x ∈ K)
    (hMass : ∀ p ∈ K, ∀ z : Fin 6 → ℝ, c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1 *ᵥ z)) :
    ∃ (G : List Letter → ℝ → C(X, Fin 6 → ℝ)) (V : ℝ → C(X, Fin 6 → ℝ)),
      FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a (a + S) c (m - 5) g G V ∧
      LipschitzOnWith M (G []) (Icc a (a + S)) ∧
      ∀ t ∈ Icc a (a + S), FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 (G [] t)) R := by
  obtain ⟨G, V, hE, hLip, _, hWord⟩ :=
    exists_finiteAcousticLocalEvolution_with_subsequence m hm mode hε α ℓ δ γ Ω hJ
      hBt hS hc hR hdeg g u hu₀ hL hLiftLip hu hsol hvel hK hKU hPoint hMass
  exact ⟨G, V, hE, hLip, hWord⟩

/-- Finite-order local restart at the original Sobolev order. The new
evolution has a single bound for all its strong words through order `m`. -/
theorem exists_finiteAcousticNonlinearLocalRestart_topOrder
    (m : ℕ) (hm : 10 ≤ m) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ : ℝ) {J : ℝ} (Ω : ℝ × ℝ) (hJ : 4 ≤ J) (B : ℝ → C(X, FiniteAcousticBackground))
    (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = F (t, (θ, y)))
    (a : ℝ) (g : C(X, Fin 6 → ℝ)) {Q : ℝ}
    (hg : FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 g) Q)
    (hD : ∀ x, (B a x, g x) ∈ finiteAcousticPointDomain mode ε α ℓ γ)
    {c : ℝ} (hc : 0 < c)
    (hM : ∀ x (z : Fin 6 → ℝ), c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ (B a x, g x)).1 *ᵥ z)) :
    ∃ T > (0 : ℝ), ∃ R > (0 : ℝ),
      ∃ (G : List Letter → ℝ → C(X, Fin 6 → ℝ)) (V : ℝ → C(X, Fin 6 → ℝ)) (M : ℝ≥0),
        FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a (a + T) (c / 4) (m - 5) g G V ∧
        LipschitzOnWith M (G []) (Icc a (a + T)) ∧
        ∀ t ∈ Icc a (a + T), FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 (G [] t)) R := by
  classical
  obtain ⟨d, hd, _⟩ := hg
  obtain ⟨hBt, hBc, hBd⟩ := finiteAcousticBackground_regular_of_ambient J B F hF hB
  let g₀ := shiftedAcousticArrayToL2 g
  have htrace := tendsto_shiftedAcousticArrayLift_trace (fun _ z => norm_shiftedAcousticTrialArrayLift_le hJ z)
    g d (fun w hw => hd w (hw.trans (by omega : 4 ≤ m)))
  obtain ⟨N₀, K₀, hK₀, hK₀U, hinit, hM₀⟩ :=
    exists_finiteAcousticInitialPointMargin_of_tendsto mode hε α ℓ δ γ B a g₀ g htrace hD hc hM
  have htame := finiteAcousticSpatialTame_of_continuous_background_words N₀ m hm mode hε α ℓ δ γ
    Ω hJ B a (half_pos (half_pos hc)) (fun w _ => hBc w) (fun t w j x _ => hBd t w j x 0)
  obtain ⟨T, hT, R, hR, _, _, M, L, hu⟩ :=
    exists_uniform_finiteAcousticNonlinear_of_tame_bounds N₀ m mode hε α ℓ δ γ J Ω hBt
      (half_pos hc) g₀ d hd hK₀ hK₀U hinit hM₀ htame
  let N (n : ℕ) := n + N₀
  have hN (n : ℕ) : N₀ ≤ N n := Nat.le_add_left _ _
  have hdeg : StrictMono N := fun _ _ h => Nat.add_lt_add_right h N₀
  choose u hu₀ huLip huWord hsol using fun n => hu (N n) (hN n)
  obtain ⟨S, hS, hST, K, hK, hKU, hPoint, hMass⟩ :=
    exists_finiteAcousticNonlinear_common_point_range mode hε α ℓ δ γ hBt.continuous hT
      (half_pos hc) u huLip hK₀ hK₀U (fun n x => by rw [hu₀ n]; exact hinit _ (hN n) x) hM₀
  let I := Icc a (a + S)
  have hI : I ⊆ Icc a (a + T) := fun _ ht => ⟨ht.1, ht.2.trans (add_le_add_right hST a)⟩
  have hL (n : ℕ) : LipschitzOnWith L (fun t => (u n t : H)) I := by
    simpa only [graphTangentialWord, ContinuousLinearMap.id_apply] using
      (huWord n [] (Nat.zero_le (m - 1))).mono hI
  have hc' : 0 < c / 4 := by positivity
  rw [show c / 2 / 2 = c / 4 by ring] at hMass
  obtain ⟨G, V, he, hLip, htop⟩ := exists_finiteAcousticLocalEvolution_of_uniform_trials m hm mode hε α ℓ δ γ Ω hJ
    hBt hS hc' hR.le hdeg g u hu₀ hL (fun n => (huLip n).mono hI)
    (fun n t ht => (hsol n t (hI ht)).2.2.2.1.le)
    (fun n t ht => (hsol n t (hI ht)).2.1) (fun n t ht => (hsol n t (hI ht)).2.2.2.2.2)
    hK hKU hPoint hMass
  exact ⟨S, hS, R, hR, G, V, M, he, hLip, htop⟩

/-- A trajectory with a uniform section Lipschitz bound and uniformly
bounded top words on a compact positive range has a same-order restart at
the finite endpoint. Its endpoint trace is obtained by completion. -/
theorem exists_finiteAcousticNonlinearEndpointRestart_topOrder
    (m : ℕ) (hm : 10 ≤ m) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ : ℝ) {J : ℝ} (Ω : ℝ × ℝ) (hJ : 4 ≤ J) (B : ℝ → C(X, FiniteAcousticBackground))
    (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = F (t, (θ, y)))
    {a b c R : ℝ} (hab : a < b) (hc : 0 < c)
    (U : ℝ → C(X, Fin 6 → ℝ)) {L : ℝ≥0} (hL : LipschitzOnWith L U (Ico a b))
    (hR : ∀ t ∈ Ico a b, FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 (U t)) R)
    {K : Set FiniteAcousticPoint} (hK : IsCompact K)
    (hKU : K ⊆ finiteAcousticPointDomain mode ε α ℓ γ)
    (hPoint : ∀ t ∈ Ico a b, ∀ x : X, (B t x, U t x) ∈ K)
    (hMass : ∀ p ∈ K, ∀ z : Fin 6 → ℝ, c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1 *ᵥ z)) :
    ∃ g : C(X, Fin 6 → ℝ), Tendsto U (𝓝[<] b) (𝓝 g) ∧
      FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 g) R ∧
      ∃ T > (0 : ℝ), ∃ R' > (0 : ℝ),
        ∃ (G : List Letter → ℝ → C(X, Fin 6 → ℝ)) (V : ℝ → C(X, Fin 6 → ℝ)) (M : ℝ≥0),
          FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B b (b + T) (c / 4) (m - 5) g G V ∧
          LipschitzOnWith M (G []) (Icc b (b + T)) ∧
          ∀ t ∈ Icc b (b + T), FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 (G [] t)) R' := by
  have := right_nhdsWithin_Ico_neBot hab
  have hcauchy : Cauchy (𝓝[Ico a b] b) :=
    cauchy_nhds.mono nhdsWithin_le_nhds
  have hC := hcauchy.map_of_le hL.uniformContinuousOn inf_le_right
  obtain ⟨g, hg⟩ : ∃ g : C(X, Fin 6 → ℝ), Tendsto U (𝓝[Ico a b] b) (𝓝 g) :=
    CompleteSpace.complete hC
  have hEq := nhdsWithin_Ico_eq_nhdsLT hab
  have hg' : Tendsto U (𝓝[<] b) (𝓝 g) := hEq ▸ hg
  have hmem : ∀ᶠ t in 𝓝[<] b, t ∈ Ico a b := hEq ▸ self_mem_nhdsWithin
  have htop := finiteAcousticWordBound_at_endpoint U g hg' (hmem.mono hR)
  have hBt := (finiteAcousticBackground_regular_of_ambient J B F hF hB).1
  have hk (x : X) : (B b x, g x) ∈ K := by
    let E₁ : C(X, FiniteAcousticBackground) →L[ℝ] FiniteAcousticBackground := ContinuousMap.evalCLM ℝ x
    let E₂ : C(X, Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) := ContinuousMap.evalCLM ℝ x
    have hl : Tendsto (fun t => B t x) (𝓝[<] b) (𝓝 (B b x)) :=
      (E₁.continuous.tendsto (B b)).comp (hBt.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    have hr := (E₂.continuous.tendsto g).comp hg'
    exact hK.isClosed.mem_of_tendsto (hl.prodMk_nhds hr) (hmem.mono fun t ht => hPoint t ht x)
  exact ⟨g, hg', htop, exists_finiteAcousticNonlinearLocalRestart_topOrder m hm mode hε α ℓ δ γ Ω hJ B F hF hB
    b g htop (fun x => hKU (hk x)) hc (fun x => hMass _ (hk x))⟩

end NLW
