module

public import NLW.Acoustic.FinitePhysicalTameSlope
import all NLW.Acoustic.FinitePhysicalTameSlope
public import NLW.Acoustic.FinitePhysicalTwoSidedWords
import all NLW.Acoustic.FiniteNonlinearTopOrder
import all NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.ShiftedTorusContinuation
import Mathlib.Analysis.ODE.Gronwall

/-! # Restart and Gronwall for the finite physical word energy

The comparison is local in the Galerkin approximation, but global in the
actual evolution. Restart near each trace, discard the finitely many
cutoffs outside the compact mass neighborhood or the lower word budget,
and use uniqueness on the overlap. Continuity at the endpoints is
one-sided, not a consequence of the interior two-sided continuity alone.

The tame estimate needs `12 ≤ m`, which implies the horizon and restart
threshold `10 ≤ m`. The separate cap argument in `FinitePhysicalCapCoercivity`
uses supremum words through `n` with `1 ≤ n` and `n + 9 ≤ m`; its numerical
requirements and the tame threshold can coexist (`max 12 (n + 9) ≤ m`).
But the cap's supremum bootstrap is not the `L²` bound through `m - 1`
used here: setting `n = m - 1` does not satisfy its embedding requirement.
A full word bound from an independent order-`m - 1` cap estimate would be
of the right order for this continuation criterion. -/

public section

namespace NLW

open Filter Metric Set
open scoped BigOperators ContDiff InnerProductSpace Matrix NNReal Topology

local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Trial" => shiftedAcousticTrial

/-- A local exponential comparison gives an upper right Dini bound: every
strict upper bound on `C * f s` eventually bounds the right difference quotient. -/
theorem eventually_slope_lt_of_local_growth {f : ℝ → ℝ} {s d C r : ℝ}
    (hd : s < d) (h : ∀ t ∈ Icc s d, f t ≤ f s * Real.exp (C * (t - s)))
    (hr : C * f s < r) : ∀ᶠ t in 𝓝[>] s, slope f s t < r := by
  let g (t : ℝ) := f s * Real.exp (C * (t - s))
  have hgs : g s = f s := by simp [g]
  have hg : HasDerivAt g (C * f s) s := by
    simpa [g, mul_comm] using ((((hasDerivAt_id s).sub_const s).const_mul C).exp.const_mul (f s))
  have hslope : Tendsto (slope g s) (𝓝[>] s) (𝓝 (C * f s)) :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp hg).2
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd),
    hslope (Iio_mem_nhds hr)] with t ht htd hlt
  have ht' : s < t := ht
  have htd' : t < d := htd
  apply lt_of_le_of_lt _ hlt
  rw [slope_def_module, slope_def_module, hgs, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right (h t ⟨ht'.le, htd'.le⟩) _)
    (inv_nonneg.mpr (sub_nonneg.mpr ht'.le))

/-- Lemma B.4(ii), continuation of the solution: local exponential comparisons patch on a closed
slab without any lower bound on the lengths of the local steps. -/
theorem le_mul_exp_sub_of_local_growth {f : ℝ → ℝ} {a b C : ℝ}
    (hf : ContinuousOn f (Icc a b))
    (h : ∀ s ∈ Ico a b, ∃ d > s, ∀ t ∈ Icc s d,
      f t ≤ f s * Real.exp (C * (t - s))) :
    ∀ t ∈ Icc a b, f t ≤ f a * Real.exp (C * (t - a)) := by
  simp only [← gronwallBound_ε0]
  apply le_gronwallBound_of_liminf_deriv_right_le (f' := fun s => C * f s) hf _ le_rfl
    (fun _ _ => (add_zero _).ge)
  intro s hs r hr
  obtain ⟨d, hd, hg⟩ := h s hs
  apply (eventually_slope_lt_of_local_growth hd hg hr).frequently.mono
  intro t ht
  simpa only [slope_def_module, smul_eq_mul] using ht

private theorem exists_finiteAcoustic_restart_trials
    (m : ℕ) (hm : 10 ≤ m) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ : ℝ) {J : ℝ} (Ω : ℝ × ℝ) (hJ : 4 ≤ J)
    (B : ℝ → C(X, FiniteAcousticBackground))
    (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (z : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), z) = F (t, (θ, z)))
    (a : ℝ) (g : C(X, Vec)) {Q : ℝ}
    (hg : FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 g) Q)
    (hD : ∀ x, (B a x, g x) ∈ finiteAcousticPointDomain mode ε α ℓ γ)
    {c : ℝ} (hc : 0 < c)
    (hM : ∀ x (z : Vec), c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ
      (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ (B a x, g x)).1 *ᵥ z)) :
    ∃ T > (0 : ℝ), ∃ R ≥ (0 : ℝ), ∃ degree : ℕ → ℕ, Tendsto degree atTop atTop ∧
      ∃ (u : (n : ℕ) → ℝ → Trial (degree n))
        (G : List Letter → ℝ → C(X, Vec)) (V : ℝ → C(X, Vec)),
        FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a (a + T) (c / 4) (m - 5) g G V ∧
        TendstoUniformlyOn (fun n t => shiftedAcousticTrialArrayLift (degree n) (u n t))
          (G []) atTop (Icc a (a + T)) ∧
        (∀ n, u n a = (Trial (degree n)).orthogonalProjectionOnto (shiftedAcousticArrayToL2 g)) ∧
        ∀ n t, t ∈ Icc a (a + T) →
          shiftedProjectedWordNorm J m (u n t) ≤ R ∧
          (t, u n t) ∈ finiteAcousticPositiveTube (degree n) mode hε α ℓ δ γ B ∧
          HasDerivAt (u n) (finiteAcousticNonlinearField (degree n) mode hε α ℓ δ γ J Ω B (t, u n t)) t := by
  obtain ⟨d, hd, _⟩ := hg
  obtain ⟨hBt, hBc, hBd⟩ := finiteAcousticBackground_regular_of_ambient J B F hF hB
  let g₀ := shiftedAcousticArrayToL2 g
  have htrace := tendsto_shiftedAcousticArrayLift_trace (fun _ z => norm_shiftedAcousticTrialArrayLift_le hJ z)
    g d (fun w hw => hd w (hw.trans (by omega : 4 ≤ m)))
  obtain ⟨N₀, K₀, hK₀, hK₀U, hinit, hM₀⟩ :=
    exists_finiteAcousticInitialPointMargin_of_tendsto mode hε α ℓ δ γ B a g₀ g htrace hD hc hM
  have htame := finiteAcousticSpatialTame_of_continuous_background_words N₀ m hm mode hε α ℓ δ γ
    Ω hJ B a (half_pos (half_pos hc)) (fun w _ => hBc w) (fun t w j x _ => hBd t w j x 0)
  obtain ⟨T, hT, R, hR, _, _, _, L, hu⟩ :=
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
  have hword n t (ht : t ∈ I) := (hsol n t (hI ht)).2.2.2.1.le
  have hderiv n t (ht : t ∈ I) := (hsol n t (hI ht)).2.1
  obtain ⟨G, V, he, _, ⟨φ, hφ, hφG⟩, _⟩ :=
    exists_finiteAcousticLocalEvolution_with_subsequence m hm mode hε α ℓ δ γ Ω hJ
      hBt hS hc' hR.le hdeg g u hu₀ hL (fun n => (huLip n).mono hI)
      hword hderiv (fun n t ht => (hsol n t (hI ht)).2.2.2.2.2) hK hKU hPoint hMass
  exact ⟨S, hS, R, hR.le, N ∘ φ, hdeg.tendsto_atTop.comp hφ.tendsto_atTop,
    fun n => u (φ n), G, V, he, hφG, fun n => hu₀ (φ n), fun n t ht =>
      ⟨hword (φ n) t ht, (hsol (φ n) t (hI ht)).1, hderiv (φ n) t ht⟩⟩

private theorem eventually_finiteAcoustic_trial_controls
    {s d J L R ρ : ℝ} {m : ℕ} {degree : ℕ → ℕ}
    (hJ : J ≠ 0) (hm : 1 ≤ m) (hL : 0 ≤ L) (hR : 0 ≤ R) (hρ : 0 < ρ)
    (B : ℝ → C(X, FiniteAcousticBackground)) (G : ℝ → C(X, Vec))
    {K : Set FiniteAcousticPoint} (hp : ∀ t ∈ Icc s d, ∀ x, (B t x, G t x) ∈ K)
    (u : (n : ℕ) → ℝ → Trial (degree n))
    (hunif : TendstoUniformlyOn (fun n t => shiftedAcousticTrialArrayLift (degree n) (u n t))
      G atTop (Icc s d))
    (huc : ∀ n, ContinuousOn (u n) (Icc s d))
    (hu : ∀ n t, t ∈ Icc s d → shiftedProjectedWordNorm J m (u n t) ≤ R)
    (hlo : ∀ t ∈ Icc s d, FiniteAcousticWordBound J (m - 1) (shiftedAcousticArrayToL2 (G t)) L) :
    ∀ᶠ n in atTop,
      (∀ t ∈ Icc s d, shiftedProjectedWordNorm J (m - 1) (u n t) ≤ L + 1) ∧
      ∀ t ∈ Icc s d, ∀ x, finiteAcousticTrialPoint (degree n) B (t, u n t) x ∈ cthickening ρ K := by
  have hunif₂ : TendstoUniformlyOn (fun n t => (u n t : H))
      (fun t => shiftedAcousticArrayToL2 (G t)) atTop (Icc s d) := by
    simpa only [Function.comp_def, shiftedAcousticArrayToL2_trial] using
      shiftedAcousticArrayToL2.uniformContinuous.comp_tendstoUniformlyOn hunif
  have hlow := eventually_shiftedProjectedWordNorm_le_of_limit (k := m - 1) (m := m)
    hJ hR hL zero_lt_one (by omega) u _ hunif₂ huc hu hlo
  filter_upwards [hlow, Metric.tendstoUniformlyOn_iff.mp hunif ρ hρ] with n hn hnear
  refine ⟨hn, fun t ht x => ?_⟩
  apply mem_cthickening_of_dist_le _ (B t x, G t x) _ _ (hp t ht x)
  have hx : dist (G t x) (shiftedAcousticTrialArrayLift (degree n) (u n t) x) ≤
      dist (G t) (shiftedAcousticTrialArrayLift (degree n) (u n t)) :=
    ContinuousMap.dist_apply_le_dist x
  change dist (B t x, shiftedAcousticTrialArrayLift (degree n) (u n t) x) (B t x, G t x) ≤ ρ
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm]
  exact hx.trans (hnear t ht).le

private theorem finiteAcoustic_growth_of_trial_slopes
    (m : ℕ) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ J : ℝ) (B : ℝ → C(X, FiniteAcousticBackground))
    {s d c R C : ℝ} (hc : 0 < c) {degree : ℕ → ℕ} (hdeg : Tendsto degree atTop atTop)
    (v : (n : ℕ) → ℝ → Trial (degree n)) (G : ℝ → C(X, Vec))
    (hvG : TendstoUniformlyOn (fun n t => shiftedAcousticTrialArrayLift (degree n) (v n t))
      G atTop (Icc s d))
    {K : Set FiniteAcousticPoint} (hK : IsCompact K)
    (hKU : K ⊆ finiteAcousticPointDomain mode ε α ℓ γ)
    (hvP : ∀ n t, t ∈ Icc s d → ∀ x, finiteAcousticTrialPoint (degree n) B (t, v n t) x ∈ K)
    (hM : ∀ p ∈ K, ∀ z : Vec, c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1 *ᵥ z))
    (hvW : ∀ n t, t ∈ Icc s d → shiftedProjectedWordNorm J m (v n t) ≤ R)
    (hv₀ : ∀ n, v n s = (Trial (degree n)).orthogonalProjectionOnto (shiftedAcousticArrayToL2 (G s)))
    (y : ℝ → List Letter → H)
    (hy : ∀ t ∈ Icc s d, ∀ w, w.length ≤ m →
      HasShiftedAcousticTangentialWord J w (shiftedAcousticArrayToL2 (G t)) (y t w))
    (hder : let e (n : ℕ) (t : ℝ) := finiteAcousticTrialEnergy (degree n) m mode hε α ℓ δ γ J B (t, v n t)
      ∀ n r, r ∈ Icc s d → ∃ q, HasDerivAt (e n) q r ∧ q ≤ C * (1 + e n r)) :
    let E (t : ℝ) := finiteAcousticTopEnergy mode hε α ℓ δ γ ((B t).prodMk (G t)) m (y t)
    ∀ t ∈ Icc s d, 1 + E t ≤ (1 + E s) * Real.exp (C * (t - s)) := by
  intro E t ht
  let e (n : ℕ) (t : ℝ) := finiteAcousticTrialEnergy (degree n) m mode hε α ℓ δ γ J B (t, v n t)
  have hsI : s ∈ Icc s d := ⟨le_rfl, ht.1.trans ht.2⟩
  have he₀ : Tendsto (fun n => e n s) atTop (𝓝 (E s)) :=
    tendsto_finiteAcoustic_initial_trial_energy mode hε α ℓ δ γ B v G hvG hK hKU hvP hM
      hsI hdeg J m (G s) rfl hv₀ (y s) (hy s hsI)
  have heg (n : ℕ) : 1 + e n t ≤ (1 + e n s) * Real.exp (C * (t - s)) :=
    one_add_energy_le_exp (E := e n) (C := C) ht.1 fun r hrs =>
      hder n r ⟨hrs.1, hrs.2.trans ht.2⟩
  have hl : Tendsto (fun n => (1 + e n s) * Real.exp (C * (t - s)) - 1) atTop
      (𝓝 ((1 + E s) * Real.exp (C * (t - s)) - 1)) :=
    ((tendsto_const_nhds.add he₀).mul tendsto_const_nhds).sub tendsto_const_nhds
  have hu₂ := (exists_finiteAcoustic_limit_words v G hvG hvW).1 t ht
  have hh : E t ≤ (1 + E s) * Real.exp (C * (t - s)) - 1 :=
    finiteAcoustic_trial_energy_limit_le mode hε α ℓ δ γ B v G hvG hK hKU hvP hM
      ht hc J m (fun n => hvW n t ht) hu₂ hl (fun n => by
        change e n t ≤ _
        linarith only [heg n]) (y t) (hy t ht)
  linarith only [hh]

private theorem exists_finiteAcoustic_controlled_restart
    (m : ℕ) (hm : 10 ≤ m) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ : ℝ) {J : ℝ} (Ω : ℝ × ℝ) (hJ : 4 ≤ J)
    (B : ℝ → C(X, FiniteAcousticBackground))
    (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (z : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), z) = F (t, (θ, z)))
    {a b s c L Q ρ : ℝ} (hc : 0 < c) (hL : 0 ≤ L) (hρ : 0 < ρ)
    {g : C(X, Vec)} {G : List Letter → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}
    (he : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b (c / 4) (m - 5) g G V)
    {K : Set FiniteAcousticPoint} (hKU : K ⊆ finiteAcousticPointDomain mode ε α ℓ γ)
    (hMass : ∀ p ∈ K, ∀ z : Vec, c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1 *ᵥ z))
    (hp : ∀ t ∈ Icc a b, ∀ x, (B t x, G [] t x) ∈ K)
    (hlo : ∀ t ∈ Icc a b, FiniteAcousticWordBound J (m - 1) (shiftedAcousticArrayToL2 (G [] t)) L)
    (hs : s ∈ Ico a b) (htop : FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 (G [] s)) Q) :
    ∃ d ∈ Ioc s b, ∃ R : ℝ, ∃ degree : ℕ → ℕ, Tendsto degree atTop atTop ∧
      ∃ u : (n : ℕ) → ℝ → Trial (degree n),
        TendstoUniformlyOn (fun n t => shiftedAcousticTrialArrayLift (degree n) (u n t))
          (G []) atTop (Icc s d) ∧
        (∀ n, u n s = (Trial (degree n)).orthogonalProjectionOnto (shiftedAcousticArrayToL2 (G [] s))) ∧
        ∀ n t, t ∈ Icc s d →
          (∀ x, finiteAcousticTrialPoint (degree n) B (t, u n t) x ∈ cthickening ρ K) ∧
          shiftedProjectedWordNorm J (m - 1) (u n t) ≤ L + 1 ∧
          shiftedProjectedWordNorm J m (u n t) ≤ R ∧
          (t, u n t) ∈ finiteAcousticPositiveTube (degree n) mode hε α ℓ δ γ B ∧
          HasDerivAt (u n) (finiteAcousticNonlinearField (degree n) mode hε α ℓ δ γ J Ω B (t, u n t)) t := by
  have hc4 : 0 < c / 4 := by positivity
  have hs' : s ∈ Icc a b := ⟨hs.1, hs.2.le⟩
  obtain ⟨T, hT, R, hR, deg, hdeg, u, Gr, Vr, hr, huG, hu₀, hu⟩ :=
    exists_finiteAcoustic_restart_trials m hm mode hε α ℓ δ γ Ω hJ B F hF hB
      s (G [] s) htop (fun x => hKU (hp s hs' x)) hc (fun x => hMass _ (hp s hs' x))
  let d := min b (s + T)
  let I := Icc s d
  have hd : s < d := lt_min hs.2 (lt_add_of_pos_right _ hT)
  have hsub : I ⊆ Icc a b := fun _ ht => ⟨hs.1.trans ht.1, ht.2.trans (min_le_left _ _)⟩
  have hsub' : I ⊆ Icc s (s + T) := fun _ ht => ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
  have hagree : EqOn (G []) (Gr []) I :=
    (FiniteAcousticLocalEvolution.agree_initial mode hε α ℓ δ γ J Ω hd hc4
      (by omega : 1 ≤ m - 5) F hF hB (he.rebase hs.1 hs.2.le le_rfl) hr).1 [] (Nat.zero_le _)
  have hunif : TendstoUniformlyOn (fun n t => shiftedAcousticTrialArrayLift (deg n) (u n t))
      (G []) atTop I := (huG.mono hsub').congr_right hagree.symm
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_finiteAcoustic_trial_controls
    (s := s) (d := d) (m := m) (degree := deg) (K := K)
    (ne_of_gt ((by norm_num : (0 : ℝ) < 4).trans_le hJ)) (show 1 ≤ m by omega) hL hR hρ B (G [])
    (fun t ht => hp t (hsub ht)) u hunif
    (fun n t ht => ((hu n t (hsub' ht)).2.2.continuousAt).continuousWithinAt)
    (fun n t ht => (hu n t (hsub' ht)).1) (fun t ht => hlo t (hsub ht)))
  have hshift := tendsto_add_atTop_nat N
  let degree' : ℕ → ℕ := fun n => deg (n + N)
  let u' (n : ℕ) : ℝ → Trial (degree' n) := u (n + N)
  have hdeg' : Tendsto degree' atTop atTop := hdeg.comp hshift
  have hcomp := hunif.seq_tendstoUniformlyOn (fun n => n + N) hshift
  have hunif' : TendstoUniformlyOn (fun n t => shiftedAcousticTrialArrayLift (degree' n) (u' n t))
      (G []) atTop I := hcomp
  have hu₀' (n : ℕ) : u' n s = (Trial (degree' n)).orthogonalProjectionOnto
      (shiftedAcousticArrayToL2 (G [] s)) := hu₀ (n + N)
  have hdb : d ≤ b := min_le_left _ _
  refine ⟨d, ⟨hd, hdb⟩, R, degree', hdeg', u', hunif', hu₀', ?_⟩
  intro n t ht
  obtain ⟨hl, hp'⟩ := hN (n + N) (Nat.le_add_left _ _)
  exact ⟨hp' t ht, hl t ht, hu (n + N) t (hsub' ht)⟩

/-- Lemma B.4(ii), continuation of the solution: the tame trial rate bounds the actual energy, by
restarting only on short overlaps. The rate is chosen for the whole background slab before the
evolution or its top word bound is given. -/
theorem exists_finiteAcousticTopEnergy_tame_growth
    (m : ℕ) (hm : 12 ≤ m) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ : ℝ) {J : ℝ} (Ω : ℝ × ℝ) (hJ : 4 ≤ J)
    (B : ℝ → C(X, FiniteAcousticBackground))
    (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (z : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), z) = F (t, (θ, z)))
    (a D : ℝ) {c L : ℝ} (hc : 0 < c) (hL : 0 ≤ L)
    {K : Set FiniteAcousticPoint} (hK : IsCompact K)
    (hKU : K ⊆ finiteAcousticPointDomain mode ε α ℓ γ)
    (hMass : ∀ p ∈ K, ∀ z : Vec, c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1 *ᵥ z)) :
    ∃ C ≥ (0 : ℝ), ∀ {b : ℝ}, a < b → b ≤ D →
      ∀ {g : C(X, Vec)} {G : List Letter → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)},
      FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b (c / 4) (m - 5) g G V →
      (∀ t ∈ Icc a b, ∀ x, (B t x, G [] t x) ∈ K) →
      (∀ t ∈ Icc a b, FiniteAcousticWordBound J (m - 1) (shiftedAcousticArrayToL2 (G [] t)) L) →
      ∀ y : ℝ → List Letter → H,
        (∀ t ∈ Icc a b, ∀ w, w.length ≤ m →
          HasShiftedAcousticTangentialWord J w (shiftedAcousticArrayToL2 (G [] t)) (y t w)) →
        ∀ t ∈ Icc a b,
          1 + finiteAcousticTopEnergy mode hε α ℓ δ γ ((B t).prodMk (G [] t)) m (y t) ≤
            (1 + finiteAcousticTopEnergy mode hε α ℓ δ γ ((B a).prodMk g) m (y a)) *
              Real.exp (C * (t - a)) := by
  obtain ⟨hBt, hBg, hBd⟩ := finiteAcousticBackground_regular_of_ambient J B F hF hB
  obtain ⟨ρ, hρ, hK', hKU', hM'⟩ := exists_finiteAcousticPointMass_margin mode hε α ℓ δ γ hK hKU hc hMass
  have hc2 : 0 < c / 2 := half_pos hc
  have hc4 : 0 < c / 4 := by positivity
  have hL' : 0 ≤ L + 1 := by positivity
  obtain ⟨C, hC, hrate⟩ := exists_hasDerivAt_finiteAcousticTrialEnergy_tame_le 0 m hm mode hε α ℓ δ γ
    Ω hJ hBt a (D - a) hc2 hL' hK' hKU' (fun w _ => hBg w) (fun t w j x _ => hBd t w j x 0)
  refine ⟨C, hC, ?_⟩
  intro b hab hbD g G V he hp hlo y hy
  have hm' : 10 ≤ m := by omega
  have htop (t : ℝ) (ht : t ∈ Icc a b) :
      FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 (G [] t))
        (√(∑ w ∈ graphWordsThrough Letter m, ‖y t w‖ ^ 2)) := ⟨y t, hy t ht, le_rfl⟩
  have hyc (w : List Letter) (hw : w.length ≤ m) : ContinuousOn (fun t => y t w) (Icc a b) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | ha
    · exact he.continuousWithinAt_right_words hJ F hF hB hm' hc4 ⟨le_rfl, hab⟩ (htop _ hs) hy w hw
    rcases eq_or_lt_of_le hs.2 with rfl | hb
    · exact he.continuousWithinAt_left_words hJ F hF hB hm' hc4 ⟨hab, le_rfl⟩ (htop _ hs) hy w hw
    exact (he.continuousAt_words hJ F hF hB hm' hc4 ⟨ha, hb⟩ (htop _ hs) hy w hw).continuousWithinAt
  let E (t : ℝ) := finiteAcousticTopEnergy mode hε α ℓ δ γ ((B t).prodMk (G [] t)) m (y t)
  have hMc := (continuousOn_finiteAcoustic_mass mode hε α ℓ δ γ B (G [])
    hBt.continuous.continuousOn (he.2.2.1 [] (Nat.zero_le _))
    (fun t ht x => hKU (hp t ht x)) (fun t ht x z => hMass _ (hp t ht x) z)).1
  have hEc : ContinuousOn E (Icc a b) := by
    unfold E finiteAcousticTopEnergy
    apply continuousOn_finsetSum
    intro w hw
    have h := hyc w (mem_graphWordsThrough.mp hw)
    exact h.inner (hMc.clm_apply h)
  rw [← he.1]
  change ∀ t ∈ Icc a b, (1 + E t) ≤ (1 + E a) * Real.exp (C * (t - a))
  apply le_mul_exp_sub_of_local_growth (continuousOn_const.add hEc)
  intro s hs
  obtain ⟨d, hd, R, deg, hdeg, v, hvG, hv₀, hv⟩ :=
    exists_finiteAcoustic_controlled_restart m hm' mode hε α ℓ δ γ Ω hJ B F hF hB
      hc hL hρ he hKU hMass hp hlo hs (htop s ⟨hs.1, hs.2.le⟩)
  have hsub : Icc s d ⊆ Icc a b := fun _ ht => ⟨hs.1.trans ht.1, ht.2.trans hd.2⟩
  have hvP n t (ht : t ∈ Icc s d) := (hv n t ht).1
  refine ⟨d, hd.1, finiteAcoustic_growth_of_trial_slopes m mode hε α ℓ δ γ J B hc2
    hdeg v (G []) hvG hK' hKU' hvP hM' (fun n t ht => (hv n t ht).2.2.1) hv₀ y
    (fun t ht => hy t (hsub ht)) ?_⟩
  dsimp only
  intro n r hri
  have hra := hsub hri
  have hrD : r ∈ Icc a (a + (D - a)) := ⟨hra.1, by linarith [hra.2, hbD]⟩
  obtain ⟨hpr, hlow, _, htube, hder⟩ := hv n r hri
  have hvM (z : H) : c / 2 * ‖z‖ ^ 2 ≤
      inner ℝ z (finiteAcousticTrialMassOperator (deg n) mode hε α ℓ δ γ B (r, v n r) z) :=
    finiteAcousticTrialMass_coercive (deg n) mode hε α ℓ δ γ B
      (fun x => hKU' (hpr x)) (fun x z => hM' _ (hpr x) z) z
  exact hrate (deg n) (Nat.zero_le _) (v n) r hrD hpr htube hvM hlow hder

/-- Lemma B.4(ii), continuation of the solution to a prescribed horizon. To apply the horizon
theorem it suffices to control the compact range and the `L²` word norm through `m - 1` of each
competing local evolution. The order-`m` bound in the test class can be arbitrary; no Galerkin
family on that class's full interval is needed. -/
theorem exists_finiteAcousticNonlinearEvolution_of_lowerWordBound
    (m : ℕ) (hm : 12 ≤ m) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ : ℝ) {J : ℝ} (Ω : ℝ × ℝ) (hJ : 4 ≤ J)
    (B : ℝ → C(X, FiniteAcousticBackground))
    (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (z : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), z) = F (t, (θ, z)))
    {a D : ℝ} (haD : a < D) (g : C(X, Vec)) {Q : ℝ}
    (hg : FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 g) Q)
    {c L : ℝ} (hc : 0 < c) (hL : 0 ≤ L)
    {K : Set FiniteAcousticPoint} (hK : IsCompact K)
    (hKU : K ⊆ finiteAcousticPointDomain mode ε α ℓ γ)
    (hInitial : ∀ x, (B a x, g x) ∈ K)
    (hMass : ∀ p ∈ K, ∀ z : Vec, c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1 *ᵥ z))
    (hControls : ∀ b : ℝ, a < b → b ≤ D →
      ∀ (G : List Letter → ℝ → C(X, Vec)) (V : ℝ → C(X, Vec)),
      FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b (c / 4) (m - 5) g G V →
      (∃ S : ℝ, ∀ t ∈ Icc a b, FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 (G [] t)) S) →
      ∀ t ∈ Icc a b, (∀ x, (B t x, G [] t x) ∈ K) ∧
        FiniteAcousticWordBound J (m - 1) (shiftedAcousticArrayToL2 (G [] t)) L) :
    ∃ R : ℝ, ∃ (G : List Letter → ℝ → C(X, Vec)) (V : ℝ → C(X, Vec)),
      FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a D c (m - 5) g G V ∧
      ∀ t ∈ Icc a D, FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 (G [] t)) R ∧
        ∀ x, (B t x, G [] t x) ∈ K := by
  classical
  obtain ⟨C, hC, hrate⟩ := exists_finiteAcousticTopEnergy_tame_growth m hm mode hε α ℓ δ γ Ω
    hJ B F hF hB a D hc hL hK hKU hMass
  have hg' := hg
  obtain ⟨d₀, hd₀, _⟩ := hg'
  let E₀ := finiteAcousticTopEnergy mode hε α ℓ δ γ ((B a).prodMk g) m d₀
  let E := max 0 (1 + E₀) * Real.exp (C * (D - a))
  let R := √(E / (c / 4))
  refine ⟨R, exists_finiteAcousticNonlinearEvolution_of_apriori m (by omega) mode hε α ℓ δ γ Ω hJ
    B F hF hB a g hg hc haD R hK hKU hInitial hMass ?_⟩
  intro b hab hbD G V he hS
  have hctl := hControls b hab hbD G V he hS
  obtain ⟨S, hwords⟩ := hS
  let y (t : ℝ) : List Letter → H := if ht : t ∈ Icc a b then (hwords t ht).choose else 0
  have hy (t : ℝ) (ht : t ∈ Icc a b) (w : List Letter) (hw : w.length ≤ m) :
      HasShiftedAcousticTangentialWord J w (shiftedAcousticArrayToL2 (G [] t)) (y t w) := by
    rw [show y t = (hwords t ht).choose from dite_eq_left ht]
    exact (hwords t ht).choose_spec.1 w hw
  have hEa : finiteAcousticTopEnergy mode hε α ℓ δ γ ((B a).prodMk g) m (y a) = E₀ := by
    unfold E₀ finiteAcousticTopEnergy
    apply Finset.sum_congr rfl
    intro w hw
    have hw' := mem_graphWordsThrough.mp hw
    have hh := hy a ⟨le_rfl, hab.le⟩ w hw'
    rw [he.1] at hh
    rw [hh.unique (hd₀ w hw')]
  intro t ht
  have hE := hrate hab hbD he (fun r hr => (hctl r hr).1) (fun r hr => (hctl r hr).2) y hy t ht
  rw [hEa] at hE
  have htD := sub_le_sub_right (ht.2.trans hbD) a
  have hUpper := mul_le_mul (le_max_right 0 (1 + E₀))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htD hC)) (Real.exp_nonneg _) (le_max_left _ _)
  refine ⟨he.finiteAcousticWordBound_of_topEnergy_le (by positivity) ht (hy t ht) ?_, (hctl t ht).1⟩
  exact (le_add_of_nonneg_left zero_le_one).trans (hE.trans hUpper)

end NLW
