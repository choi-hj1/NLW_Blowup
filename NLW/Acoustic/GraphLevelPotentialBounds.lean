module

public import NLW.Acoustic.GraphJoinMetricData
public import NLW.Scalar.LevelMidpointKernel
public import Mathlib.Analysis.Fourier.FourierTransform

import NLW.Scalar.BackwardCoefficientMoment
import NLW.Scalar.JoinCycleData
import Mathlib.Tactic.Ring

/-! # Coefficients for graph frequency levels

The rapid oscillator is spatially constant. Only the multiplication remainder
has a Fourier density on the common compact coefficient extension.
-/

public section

noncomputable section

namespace NLW

open Filter MeasureTheory Metric Set FourierTransform
open scoped ContDiff FourierTransform Topology

local notation "ST" => ℝ × Space
local notation "Λ" => japaneseBracket

/-- Any complex-linear spatial cutoff commutes with the exact oscillator
multiplication on a fixed time slice. -/
theorem graph_trial_oscillator_commutes {X Y : Type*} [AddCommMonoid X] [Module ℂ X]
    [AddCommMonoid Y] [Module ℂ Y] (Q : X →ₗ[ℂ] Y)
    (p : ℕ) (H P : ℝ → ℝ) (a : ℝ) (u : X) :
    Q ((((p : ℝ) * P a ^ (p - 1) / H a ^ 2 : ℝ) : ℂ) • u) =
      (((p : ℝ) * P a ^ (p - 1) / H a ^ 2 : ℝ) : ℂ) • Q u :=
  map_smul Q _ u

/-- The properly supported midpoint cutoffs, including the identity at
level zero, commute pointwise with the rapid oscillator. -/
theorem levelMidpointCutoffs_oscillator_commutes (r : ℝ) (H P : ℝ → ℝ)
    (g : Fin 3 → Fin 3 → ST → ℝ) (lo hi : ℕ → ℝ) (p : ℕ) (w : ST → ℝ)
    (i : ℕ) (z : ST) :
    levelMidpointCutoffs r H g lo hi
      (fun q ↦ graphTrialOscillatorPotential p H P q * w q) i z =
      graphTrialOscillatorPotential p H P z * levelMidpointCutoffs r H g lo hi w i z := by
  obtain ⟨a, x⟩ := z
  cases i with
  | zero => rfl
  | succ i =>
    simp only [levelMidpointCutoffs, levelMidpointHighCutoff, physicalLevelKernelTest,
      graphTrialOscillatorPotential]
    rw [show (fun y ↦ levelMidpointLowKernel r H g (lo i) (hi i) ((a, x), y) *
        ((p : ℝ) * P a ^ (p - 1) / H a ^ 2 * w (a, y))) =
      (fun y ↦ ((p : ℝ) * P a ^ (p - 1) / H a ^ 2) *
        (levelMidpointLowKernel r H g (lo i) (hi i) ((a, x), y) * w (a, y))) from
        funext fun y ↦ mul_left_comm _ _ _, integral_const_mul, mul_sub]

/-- Integration by parts gives pointwise shift decay and all absolute
weighted moments for a spatially compact real coefficient. The moment
estimate uses two additional spatial derivatives in dimension three. -/
theorem GraphAdjointGlobalJets.exists_fourier_shift_bounds
    {s₀ : ℝ} {H : ℝ → ℝ} {W : ST → ℝ} {K : Set Space}
    (hW : GraphAdjointGlobalJets s₀ (fun s ↦ H s ^ (-(1 / 2) : ℝ)) ⊤ W)
    (hK : IsCompact K) (hKo : ∀ s x, x ∉ K → W (s, x) = 0)
    (hH : ∀ s > s₀, H s ∈ Ioc (0 : ℝ) 1) :
    let v : ℝ → Space → ℂ := fun s ↦ 𝓕 (fun x : Space ↦ (W (s, x) : ℂ))
    ∃ A C : ℕ → ℝ, (∀ n, 0 ≤ A n) ∧ (∀ n, 0 ≤ C n) ∧
      ∀ s > s₀, ∀ n : ℕ,
        (∀ q, ‖v s q‖ ≤ A n * H s ^ (-(n : ℝ) / 2) * Λ q ^ (-(n : ℤ))) ∧
        Integrable (fun q ↦ Λ q ^ n * ‖v s q‖) ∧
        (∫ q, Λ q ^ n * ‖v s q‖) ≤ C n * H s ^ (-(((n + 2 : ℕ) : ℝ) / 2)) := by
  intro v
  let U := fun s x ↦ (W (s, x) : ℂ)
  have hU (s : ℝ) (hs : s ∈ Ioi s₀) : ContDiff ℝ ∞ (U s) :=
    Complex.ofRealCLM.contDiff.comp (hW.smooth s hs)
  have hout (s : ℝ) (_ : s ∈ Ioi s₀) (x : Space) (hx : x ∉ K) : U s x = 0 := by
    simp only [U, hKo s x hx, Complex.ofReal_zero]
  obtain ⟨J, hJ, hj⟩ := hW.bounds
  have hjet (s : ℝ) (hs : s ∈ Ioi s₀) (n : ℕ) (x : Space) :
      ‖iteratedFDeriv ℝ n (U s) x‖ ≤ J n * H s ^ (-(n : ℝ) / 2) := by
    change ‖iteratedFDeriv ℝ n (fun y ↦ (W (s, y) : ℂ)) x‖ ≤ _
    rw [norm_iteratedFDeriv_complex_ofReal (hW.smooth s hs) (by simp)]
    have hb := hj n le_top s hs x
    change _ ≤ J n * (H s ^ (-(1 / 2) : ℝ)) ^ n at hb
    rw [← Real.rpow_mul_natCast (hH s hs).1.le,
      show -(1 / 2 : ℝ) * (n : ℝ) = -(n : ℝ) / 2 by ring] at hb
    exact hb
  obtain ⟨A, hA, hAb⟩ :=
    exists_joinCycleDensity_decay hK 0 hU (b := 0) hout hH hJ (by simpa only [neg_div] using hjet)
  let D (n : ℕ) := fourierL1Constant * (2 ^ (n + 2) * (1 + 3 ^ (n + 2))) *
    Real.sqrt (volume.real K)
  have hD (n : ℕ) : 0 ≤ D n := by
    dsimp only [D]
    have := fourierL1Constant_nonneg
    positivity
  let B (n : ℕ) := max (J 0) (J (n + 2))
  have hB (n : ℕ) : 0 ≤ B n := (hJ 0).trans (le_max_left _ _)
  refine ⟨A, fun n ↦ D n * B n, hA, fun n ↦ mul_nonneg (hD n) (hB n), ?_⟩
  intro s hs n
  refine ⟨fun q ↦ ?_, ?_⟩
  · simpa only [joinCycleDensity, pow_zero, one_smul, Pi.zero_apply, sub_zero,
      neg_div] using hAb n s hs q
  · let R := H s ^ (-(((n + 2 : ℕ) : ℝ) / 2))
    have hR : 1 ≤ R := by
      rw [← Real.rpow_zero (H s)]
      exact Real.rpow_le_rpow_of_exponent_ge (hH s hs).1 (hH s hs).2 (neg_nonpos.mpr (by positivity))
    have hsupp : tsupport (U s) ⊆ K := closure_minimal
      (fun {x} hx ↦ Classical.byContradiction fun hc ↦ hx (hout s hs x hc)) hK.isClosed
    have h₀ (x : Space) : ‖U s x‖ ≤ B n * R := by
      have hb := hjet s hs 0 x
      simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, neg_zero, zero_div,
        Real.rpow_zero, mul_one] at hb
      exact hb.trans ((le_max_left _ _).trans (le_mul_of_one_le_right (hB n) hR))
    have hN (x : Space) : ‖iteratedFDeriv ℝ (n + 2) (U s) x‖ ≤ B n * R := by
      rw [show R = H s ^ (-(((n + 2 : ℕ) : ℝ) / 2)) from rfl, ← neg_div]
      exact (hjet s hs (n + 2) x).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (hH s hs).1.le _))
    obtain ⟨hi, hb⟩ := integrable_japaneseBracket_pow_norm_fourier_of_tsupport_subset
      n (hU s hs) hK hsupp (mul_nonneg (hB n) (zero_le_one.trans hR)) h₀ hN
    refine ⟨hi, hb.trans_eq ?_⟩
    change D n * (B n * R) = (D n * B n) * R
    exact (mul_assoc (D n) (B n) R).symm

/-- A uniform reserve of spatial derivatives yields uniform low Fourier
moments on the entire tail. The moment of order `n` uses orders zero and
`n + 2` of the coefficient. -/
theorem GraphAdjointGlobalJets.exists_uniform_fourier_shift_moments
    {s₀ : ℝ} {N : WithTop ℕ} {W : ST → ℝ} {K : Set Space}
    (hW : GraphAdjointGlobalJets s₀ (fun _ ↦ 1) N W)
    (hK : IsCompact K) (hKo : ∀ s x, x ∉ K → W (s, x) = 0) :
    let v : ℝ → Space → ℂ := fun s ↦ 𝓕 (fun x : Space ↦ (W (s, x) : ℂ))
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧ ∀ n : ℕ, ((n + 2 : ℕ) : WithTop ℕ) ≤ N →
      ∀ s > s₀, Integrable (fun q ↦ Λ q ^ n * ‖v s q‖) ∧
        (∫ q, Λ q ^ n * ‖v s q‖) ≤ C n := by
  intro v
  obtain ⟨J, hJ, hj⟩ := hW.bounds
  let D (n : ℕ) := fourierL1Constant * (2 ^ (n + 2) * (1 + 3 ^ (n + 2))) *
    Real.sqrt (volume.real K)
  let B (n : ℕ) := max (J 0) (J (n + 2))
  have hB (n : ℕ) : 0 ≤ B n := (hJ 0).trans (le_max_left _ _)
  have hD (n : ℕ) : 0 ≤ D n := by
    dsimp only [D]
    have := fourierL1Constant_nonneg
    positivity
  refine ⟨fun n ↦ D n * B n, fun n ↦ mul_nonneg (hD n) (hB n), ?_⟩
  intro n hn s hs
  let f : Space → ℂ := fun x ↦ (W (s, x) : ℂ)
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp (hW.smooth s hs)
  have hsupport : tsupport f ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra h
    exact hx (by simp only [f, hKo s x h, Complex.ofReal_zero])
  refine integrable_japaneseBracket_pow_norm_fourier_of_tsupport_subset
    n hf hK hsupport (hB n) (fun x ↦ ?_) (fun x ↦ ?_)
  · have hzero : (↑(0 : ℕ) : WithTop ℕ) ≤ N :=
      (WithTop.coe_le_coe.mpr (Nat.zero_le (n + 2))).trans hn
    have hb := hj 0 hzero s hs x
    simp only [norm_iteratedFDeriv_zero, one_pow, mul_one] at hb
    exact (Complex.norm_real _).le.trans (hb.trans (le_max_left _ _))
  · change ‖iteratedFDeriv ℝ (n + 2) (fun y ↦ (W (s, y) : ℂ)) x‖ ≤ _
    rw [norm_iteratedFDeriv_complex_ofReal (hW.smooth s hs) (by simp)]
    have hb := hj (n + 2) hn s hs x
    simp only [one_pow, mul_one] at hb
    exact hb.trans (le_max_right _ _)

/-- An inverse-scale-separated shift gains any specified power, at the
cost of increasing the order of the full moment used in the estimate. -/
theorem graph_level_fourier_tail_le {v : Space → ℂ} {H c : ℝ} (hH : 0 < H) (hc : 0 < c)
    {k l : ℕ}
    (hk : Integrable (fun q ↦ Λ q ^ k * ‖v q‖))
    (hkl : Integrable (fun q ↦ Λ q ^ (k + l) * ‖v q‖)) :
    (∫ q in {q : Space | c / H ≤ ‖q‖}, Λ q ^ k * ‖v q‖) ≤
      (H / c) ^ l * ∫ q, Λ q ^ (k + l) * ‖v q‖ := by
  let A := {q : Space | c / H ≤ ‖q‖}
  have hA : MeasurableSet A := measurableSet_le measurable_const continuous_norm.measurable
  have hB : 0 ≤ H / c := div_nonneg hH.le hc.le
  calc
    _ ≤ ∫ q in A, (H / c) ^ l * (Λ q ^ (k + l) * ‖v q‖) := by
      apply setIntegral_mono_on hk.integrableOn (hkl.const_mul _).integrableOn hA
      intro q hq
      have hq' : c / H ≤ Λ q := (show c / H ≤ ‖q‖ from hq).trans (norm_le_japaneseBracket q)
      have hone : 1 ≤ H / c * Λ q := by
        have hb := mul_le_mul_of_nonneg_left hq' hB
        rwa [show H / c * (c / H) = 1 by field_simp] at hb
      calc
        _ ≤ (Λ q ^ k * ‖v q‖) * (H / c * Λ q) ^ l :=
          le_mul_of_one_le_right
            (mul_nonneg (pow_nonneg (japaneseBracket_pos q).le _) (norm_nonneg _))
            (one_le_pow₀ hone)
        _ = _ := by rw [mul_pow, pow_add]; ring
    _ ≤ ∫ q, (H / c) ^ l * (Λ q ^ (k + l) * ‖v q‖) :=
      setIntegral_le_integral (hkl.const_mul _) (ae_of_all _ fun q ↦
        mul_nonneg (pow_nonneg hB _) (mul_nonneg (pow_nonneg (japaneseBracket_pos q).le _)
          (norm_nonneg _)))
    _ = _ := integral_const_mul _ _

/-- With the scaled coefficient moments, the band of shifts beyond `c/H`
has any prescribed decay power. The chosen moment order is independent of
the activation time. -/
theorem graph_level_fourier_tail_le_power {v : Space → ℂ} {H c C : ℝ}
    (hH : 0 < H) (hc : 0 < c) (k m : ℕ)
    (hk : Integrable (fun q ↦ Λ q ^ k * ‖v q‖))
    (hhigh : Integrable (fun q ↦ Λ q ^ (k + (2 * m + k + 2)) * ‖v q‖))
    (hb : (∫ q, Λ q ^ (k + (2 * m + k + 2)) * ‖v q‖) ≤
      C * H ^ (-(((k + (2 * m + k + 2) + 2 : ℕ) : ℝ) / 2))) :
    (∫ q in {q : Space | c / H ≤ ‖q‖}, Λ q ^ k * ‖v q‖) ≤
      (C / c ^ (2 * m + k + 2)) * H ^ m := by
  let l := 2 * m + k + 2
  have hp : (H / c) ^ l ≥ 0 := pow_nonneg (div_nonneg hH.le hc.le) _
  calc
    _ ≤ (H / c) ^ l * ∫ q, Λ q ^ (k + l) * ‖v q‖ :=
      graph_level_fourier_tail_le hH hc hk hhigh
    _ ≤ (H / c) ^ l * (C * H ^ (-(((k + l + 2 : ℕ) : ℝ) / 2))) :=
      mul_le_mul_of_nonneg_left hb hp
    _ = _ := by
      rw [div_pow, div_mul_eq_mul_div, mul_left_comm,
        ← Real.rpow_natCast, ← Real.rpow_add hH,
        show (l : ℝ) + -(((k + l + 2 : ℕ) : ℝ) / 2) = (m : ℝ) by
          dsimp only [l]
          push_cast
          ring,
        Real.rpow_natCast]
      ring

/-- On the inner ball, the extended multiplication term has the exact
unextended oscillator and the geometric and profile-error remainder. -/
theorem graph_global_potential_split {s₀ η r R : ℝ} (hη : 0 < η)
    (hr : 0 < r) (hrR : r < R) (p : ℕ) (ψ V : ST → ℝ) (H P : ℝ → ℝ)
    {z : ST} (hz : z ∈ Ioi (s₀ + 2 * η) ×ˢ ball (0 : Space) r) :
    (p : ℝ) * P z.1 ^ (p - 1) / H z.1 ^ 2 +
      graphGlobalPotential s₀ η hr hrR p ψ V H P z =
      (p : ℝ) * P z.1 ^ (p - 1) / H z.1 ^ 2 +
      (graphWaveJetZero ψ (graphTrialFullWeight ψ) z /
        graphCorrectionDenominator ψ (graphTrialFullWeight ψ) z -
        graphTrialTransport ψ (graphTrialTransport ψ (fun _ ↦ 1)) z +
        (p : ℝ) * (((V z - P z.1) / H z.1 ^ 2) *
          ∑ j ∈ Finset.range (p - 1), V z ^ j * P z.1 ^ (p - 1 - 1 - j))) := by
  rw [(graph_global_coefficients_eqOn_inner hη hr hrR p ψ V H P).2.2 hz,
    graph_trial_potential_eq]

/-- Every positive time jet of a coefficient with a fixed spatial exterior
constant vanishes outside the same closed set. -/
theorem graphAdjointTimeJet_eq_zero_off_of_eq_const {K : Set Space}
    (hK : IsClosed K) {f : ST → ℝ} {c : ℝ}
    (hf : ∀ s x, x ∉ K → f (s, x) = c) (m : ℕ) {z : ST} (hz : z.2 ∉ K) :
    graphAdjointTimeJet (m + 1) f z = 0 := by
  induction m generalizing z with
  | zero =>
    have he : f =ᶠ[𝓝 z] fun _ ↦ c :=
      mem_of_superset ((hK.isOpen_compl.preimage continuous_snd).mem_nhds hz)
        (fun q hq ↦ hf q.1 q.2 hq)
    change fderiv ℝ f z (spacetimeBasisDirection 0) = 0
    rw [he.fderiv_eq, fderiv_const_apply]
    rfl
  | succ m ih =>
    have he : graphAdjointTimeJet (m + 1) f =ᶠ[𝓝 z] fun _ ↦ 0 :=
      mem_of_superset ((hK.isOpen_compl.preimage continuous_snd).mem_nhds hz)
        (fun _ hq ↦ ih hq)
    change fderiv ℝ (graphAdjointTimeJet (m + 1) f) z (spacetimeBasisDirection 0) = 0
    rw [he.fderiv_eq, fderiv_const_apply]
    rfl

private theorem level_fixed_jets_of_joint {t₀ R : ℝ} {ρ : ℝ → ℝ}
    {k : ℕ} {f : ST → ℝ} (hf : ContDiff ℝ ∞ f)
    (hb : ∀ j : ℕ, ∀ m ≤ k, ∃ B ≥ (0 : ℝ), ∀ a > t₀, ∀ x : Space,
      ‖iteratedFDeriv ℝ (j + m) f (a, x)‖ ≤ B * ρ a ^ j) :
    GraphFixedJets t₀ R ρ ⊤ k f := by
  induction k generalizing f with
  | zero =>
    have hbase (j : ℕ) := hb j 0 le_rfl
    choose B hB hbound using hbase
    let L := ContinuousLinearMap.inr ℝ ℝ Space
    refine ⟨hf.contDiffOn, GraphSpatialJets.of_contDiffOn hf.contDiffOn
      ⟨fun n ↦ ‖L‖ ^ n * B n, fun n ↦ mul_nonneg (pow_nonneg (norm_nonneg _) _) (hB n), ?_⟩⟩
    intro n _ a ha x _
    let F : ST → ℝ := fun q ↦ f ((a, 0) + q)
    have he : (fun x : Space ↦ f (a, x)) = F ∘ L := by
      funext x
      simp [F, L]
    have hF : ContDiff ℝ ∞ F := hf.comp (contDiff_const.add contDiff_id)
    rw [he, L.iteratedFDeriv_comp_right hF x (by simp : (n : ℕ∞ω) ≤ ∞)]
    have hn := (iteratedFDeriv ℝ n F (L x)).norm_compContinuousLinearMap_le (fun _ ↦ L)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hn
    have hslice : ‖iteratedFDeriv ℝ n F (L x)‖ ≤ B n * ρ a ^ n := by
      change ‖iteratedFDeriv ℝ n (fun q : ST ↦ f ((a, 0) + q)) (L x)‖ ≤ _
      rw [iteratedFDeriv_comp_add_left]
      simpa [L] using hbound n a ha x
    exact hn.trans ((mul_le_mul_of_nonneg_right hslice (pow_nonneg (norm_nonneg _) _)).trans_eq
      (by ring))
  | succ k ih =>
    refine ⟨ih hf (fun j m hm ↦ hb j m (hm.trans (Nat.le_succ k))), fun i ↦ ?_⟩
    let e := spacetimeBasisDirection i
    have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (m := ∞) (by simp)
    apply ih (hd.clm_apply contDiff_const)
    intro j m hm
    obtain ⟨B, hB, h⟩ := hb j (m + 1) (Nat.succ_le_succ hm)
    refine ⟨‖e‖ * B, mul_nonneg (norm_nonneg _) hB, fun a ha x ↦ ?_⟩
    change ‖iteratedFDeriv ℝ (j + m) (fun q ↦ fderiv ℝ f q e) (a, x)‖ ≤ _
    refine (norm_iteratedFDeriv_clm_apply_const hd.contDiffAt (by simp)).trans ?_
    rw [norm_iteratedFDeriv_fderiv, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h a ha x) (norm_nonneg _)

namespace RegularGraphTrial

variable {h δ t₀ : ℝ}

local notation "H" => sourceScheduleScale h δ
local notation "ρ" => (fun s ↦ H s ^ (-(1 / 2) : ℝ))
local notation "P₀[" graph "]" => (fun s ↦ (@RegularGraphTrial.P h δ t₀ graph) (1 / (δ * H s)))
local notation "err[" graph "]" => (fun z : ST ↦ (RegularGraphTrial.V graph z - P₀[graph] (Prod.fst z)) / H (Prod.fst z) ^ 2)
local notation "rpos[" graph "]" => (zero_lt_one.trans (RegularGraphTrial.one_lt_joinCoefficientRadius graph))
local notation "rlt[" graph "]" => (RegularGraphTrial.joinCoefficientRadius_lt graph)

/-- The actual graph remainder has fixed compact support, uniform low spatial
jets, and the full derivative cost. Its weighted shift constants are chosen
on the coefficient tail and work for every later activation. -/
theorem exists_joinGeometry_level_potential_bounds
    (graph : RegularGraphTrial h δ t₀) (p : ℕ) {η : ℝ} (hη : 0 < η)
    (hh : 0 < h) (hδ : 0 < δ) (hH : ∀ s > t₀, H s ≤ 1)
    (hP : ContDiff ℝ ∞ graph.P)
    (hψ₀ : GraphFixedJets t₀ graph.r (fun _ ↦ 1) 100 3 graph.ψ)
    (hψ : GraphFixedJets t₀ graph.r ρ ⊤ 3 graph.ψ)
    (hV₀ : GraphSpatialJets t₀ graph.r (fun _ ↦ 1) 100 graph.V)
    (he₀ : GraphSpatialJets t₀ graph.r (fun _ ↦ 1) 100 err[graph])
    (hV : GraphSpatialJets t₀ graph.r ρ ⊤ graph.V)
    (he : GraphSpatialJets t₀ graph.r ρ ⊤ err[graph]) :
    let K := tsupport (graphSourceCutoff rpos[graph] rlt[graph])
    let W := graphGlobalPotential t₀ η rpos[graph] rlt[graph] p graph.ψ graph.V H P₀[graph]
    let V₀ := fun s ↦ (p : ℝ) * P₀[graph] s ^ (p - 1)
    let v : ℝ → Space → ℂ := fun s ↦ 𝓕 (fun x : Space ↦ (W (s, x) : ℂ))
    ContDiff ℝ ∞ W ∧ ContDiff ℝ ∞ (fun s ↦ V₀ s / H s ^ 2) ∧
    (∀ s x, x ∉ K → W (s, x) = 0) ∧
    GraphAdjointGlobalJets (t₀ + 2 * η) (fun _ ↦ 1) 100 W ∧
    GraphAdjointGlobalJets (t₀ + 2 * η) ρ ⊤ W ∧
    (∃ C₀ : ℕ → ℝ, (∀ n, 0 ≤ C₀ n) ∧ ∀ n ≤ 98, ∀ s > t₀ + 2 * η,
      Integrable (fun q ↦ Λ q ^ n * ‖v s q‖) ∧
      (∫ q, Λ q ^ n * ‖v s q‖) ≤ C₀ n) ∧
    ∃ (D : ℝ) (A C : ℕ → ℝ), 0 ≤ D ∧ (∀ n, 0 ≤ A n) ∧ (∀ n, 0 ≤ C n) ∧
      ∀ a₀ ≥ t₀ + 2 * η, ∀ s > a₀, ‖V₀ s‖ ≤ D ∧
        ∀ n : ℕ,
          (∀ q, ‖v s q‖ ≤ A n * H s ^ (-(n : ℝ) / 2) * Λ q ^ (-(n : ℤ))) ∧
          Integrable (fun q ↦ Λ q ^ n * ‖v s q‖) ∧
          (∫ q, Λ q ^ n * ‖v s q‖) ≤ C n * H s ^ (-(((n + 2 : ℕ) : ℝ) / 2)) := by
  intro K W V₀ v
  have hpos (s : ℝ) : 0 < H s := mul_pos hh (Real.exp_pos _)
  have hscale (s : ℝ) (hs : s > t₀) : H s ∈ Ioc (0 : ℝ) 1 := ⟨hpos s, hH s hs⟩
  have hlate : t₀ < t₀ + 2 * η := lt_add_of_pos_right _ (mul_pos (by norm_num) hη)
  have hHs : ContDiff ℝ ∞ H := by
    change ContDiff ℝ ∞ (fun s : ℝ ↦ h * Real.exp (-δ * s))
    fun_prop
  have hPs : ContDiff ℝ ∞ P₀[graph] :=
    hP.comp (contDiff_const.div (contDiff_const.mul hHs)
      (fun s ↦ (mul_pos hδ (hpos s)).ne'))
  obtain ⟨M, hM⟩ :=
    (graph.periodic.isBounded_of_continuous graph.period_pos.ne' hP.continuous).exists_norm_le
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM _ (mem_range_self 0))
  have hPb (s : ℝ) : ‖P₀[graph] s‖ ≤ M := hM _ (mem_range_self _)
  have hVb (s : ℝ) : ‖V₀ s‖ ≤ (p : ℝ) * M ^ (p - 1) := by
    dsimp only [V₀]
    rw [norm_mul, norm_pow, Real.norm_of_nonneg (Nat.cast_nonneg p)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hPb s) _) (Nat.cast_nonneg p)
  have hw (z : ST) (hz : z ∈ Ioi t₀ ×ˢ ball (0 : Space) graph.r) :=
    (graph.slope_bounds z hz).1
  have hd (z : ST) (hz : z ∈ Ioi t₀ ×ˢ ball (0 : Space) graph.r) :=
    sq_le_physicalGraphRadicand_of_timelike_gap graph.gap_pos.le (graph.spacelike_gap z hz)
  have hgap := pow_pos graph.gap_pos 2
  obtain ⟨hj₀, hj, _⟩ :=
    graph_adjoint_extended_potential_bounds rpos[graph] rlt[graph] p hscale hψ₀ hψ
      graph.min_slope_pos hgap hw hd hM₀
      (fun s _ ↦ by simpa only [Real.norm_eq_abs] using hPb s) hV₀ he₀ hV he
  have hj₀' : GraphAdjointGlobalJets (t₀ + 2 * η) (fun _ ↦ 1) 100 W :=
    hj₀.time_extend (m := 0) hη
  have hj' : GraphAdjointGlobalJets (t₀ + 2 * η) ρ ⊤ W := hj.time_extend (m := 0) hη
  have hWs : ContDiff ℝ ∞ W :=
    contDiff_graph_global_potential hη rpos[graph] rlt[graph] p graph.phase_smooth
      graph.trial_smooth hHs.contDiffOn hPs.contDiffOn (fun s _ ↦ (hpos s).ne')
      (fun z hz ↦ graph.min_slope_pos.trans_le (hw z hz)) (fun z hz ↦ hgap.trans_le (hd z hz))
  have hrapid : ContDiff ℝ ∞ (fun s ↦ V₀ s / H s ^ 2) :=
    (contDiff_const.mul (hPs.pow _)).div (hHs.pow 2) (fun s ↦ pow_ne_zero _ (hpos s).ne')
  have hKo (s : ℝ) (x : Space) (hx : x ∉ K) : W (s, x) = 0 :=
    (graph_global_coefficients_eq_exterior (t₀ := t₀) (η := η) rpos[graph] rlt[graph]
      p graph.ψ graph.V H P₀[graph] (z := (s, x)) hx).2.2
  have hK : IsCompact K := (graph_source_cutoff_spec rpos[graph] rlt[graph]).2.1
  obtain ⟨A, C, hA, hC, hFourier⟩ :=
    hj'.exists_fourier_shift_bounds hK hKo (fun s hs ↦ hscale s (hlate.trans hs))
  obtain ⟨C₀, hC₀, hlow⟩ := hj₀'.exists_uniform_fourier_shift_moments hK hKo
  refine ⟨hWs, hrapid, hKo, hj₀', hj', ⟨C₀, hC₀, ?_⟩, (p : ℝ) * M ^ (p - 1), A, C,
    mul_nonneg (Nat.cast_nonneg p) (pow_nonneg hM₀ _), hA, hC,
    fun a₀ ha₀ s hs ↦ ⟨hVb s, hFourier s (ha₀.trans_lt hs)⟩⟩
  intro n hn s hs
  exact hlow n (WithTop.coe_le_coe.mpr (show n + 2 ≤ 100 by omega)) s hs

section SmoothedGraph

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureTheory.MeasureSpace G] [BorelSpace G]
  [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure G)]

/-- The smoothed trial supplies the level coefficients on one fixed spatial
extension. Drift and metric retain three time jets, and the remainder's
shift and metric constants are valid before any level activation is chosen. -/
theorem exists_joinGeometry_level_coefficient_bounds
    (graph : RegularGraphTrial h δ t₀) (p : ℕ) {η : ℝ} (hη : 0 < η)
    (hh : 0 < h) (hδ : 0 < δ) (hH : ∀ s > t₀, H s ≤ 1)
    (hP : ContDiff ℝ ∞ graph.P)
    (rate : E) (L : E × ST →L[ℝ] G) {base : G → ℝ} {corr : ℕ → G → ℝ}
    (hphase : graph.ψ = fun q : ST ↦ graphTrialIndependentSmoothedGraph L base corr
      ((q.1 • rate, acousticScale h δ q.1), q))
    (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199), ContDiff ℝ (103 : ℕ) (trialGraphCoefficient base corr i))
    (hbd : ∀ i ∈ insert 0 (Finset.Icc 2 199), ∀ l ≤ 103, ∃ C : ℝ, ∀ y,
      ‖iteratedFDeriv ℝ l (trialGraphCoefficient base corr i) y‖ ≤ C)
    (hV₀ : GraphSpatialJets t₀ graph.r (fun _ ↦ 1) 100 graph.V)
    (he₀ : GraphSpatialJets t₀ graph.r (fun _ ↦ 1) 100 err[graph])
    (hV : GraphSpatialJets t₀ graph.r ρ ⊤ graph.V)
    (he : GraphSpatialJets t₀ graph.r ρ ⊤ err[graph]) :
    let B := graphGlobalDrift t₀ η rpos[graph] rlt[graph] graph.ψ
    let d := graphGlobalMatrix t₀ η rpos[graph] rlt[graph] graph.ψ
    let K := tsupport (graphSourceCutoff rpos[graph] rlt[graph])
    let d₀ : Fin 3 → Fin 3 → ℝ := fun i j ↦ if i = j then 1 else 0
    let W := graphGlobalPotential t₀ η rpos[graph] rlt[graph] p graph.ψ graph.V H P₀[graph]
    let V₀ := fun s ↦ (p : ℝ) * P₀[graph] s ^ (p - 1)
    let v : ℝ → Space → ℂ := fun s ↦ 𝓕 (fun x : Space ↦ (W (s, x) : ℂ))
    IsCompact K ∧ ContDiff ℝ ∞ B ∧ (∀ i j, ContDiff ℝ ∞ (d i j)) ∧
    ContDiff ℝ ∞ W ∧ ContDiff ℝ ∞ (fun s ↦ V₀ s / H s ^ 2) ∧
    (∀ s x, x ∉ K → B (s, x) = 0 ∧ (∀ i j, d i j (s, x) = d₀ i j) ∧ W (s, x) = 0) ∧
    (∀ s x i j, d i j (s, x) = d j i (s, x)) ∧
    (∀ m ≤ 3, ∀ i, GraphAdjointGlobalJets (t₀ + 2 * η) (fun _ ↦ 1) 99
      (graphAdjointTimeJet m (fun q ↦ B q i))) ∧
    (∀ m ≤ 3, ∀ i j, GraphAdjointGlobalJets (t₀ + 2 * η) (fun _ ↦ 1) 99
      (graphAdjointTimeJet m (d i j))) ∧
    (∀ m ≤ 3, ∀ i, GraphAdjointGlobalJets (t₀ + 2 * η) ρ ⊤
      (graphAdjointTimeJet m (fun q ↦ B q i))) ∧
    (∀ m ≤ 3, ∀ i j, GraphAdjointGlobalJets (t₀ + 2 * η) ρ ⊤
      (graphAdjointTimeJet m (d i j))) ∧
    GraphAdjointGlobalJets (t₀ + 2 * η) (fun _ ↦ 1) 100 W ∧
    GraphAdjointGlobalJets (t₀ + 2 * η) ρ ⊤ W ∧
    (∃ C₀ : ℕ → ℝ, (∀ n, 0 ≤ C₀ n) ∧ ∀ n ≤ 98, ∀ s > t₀ + 2 * η,
      Integrable (fun q ↦ Λ q ^ n * ‖v s q‖) ∧
      (∫ q, Λ q ^ n * ‖v s q‖) ≤ C₀ n) ∧
    ∃ (M ell D : ℝ) (A C : ℕ → ℝ), 0 ≤ M ∧ 0 < ell ∧ 0 ≤ D ∧
      (∀ n, 0 ≤ A n) ∧ (∀ n, 0 ≤ C n) ∧
      ∀ a₀ ≥ t₀ + 2 * η,
      (∀ i, JoinCoefficientJetBounds K (Ioi a₀) H 2 (fun s x ↦ B (s, x) i) 0) ∧
      (∀ i, JoinCoefficientJetBounds K (Ioi a₀) H 1
        (fun s x ↦ (fderiv ℝ B (s, x) (1, 0)) i) 0) ∧
      (∀ i j, JoinCoefficientJetBounds K (Ioi a₀) H 1
        (fun s x ↦ d i j (s, x)) (fun _ ↦ d₀ i j)) ∧
      (∀ s > a₀, ∀ i j n, n ≤ 2 → ∀ x,
        ‖iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ (d i j) (s, y) (1, 0)) x‖ ≤ M) ∧
      (∀ s > a₀, ∀ x (z : Fin 3 → ℝ),
        ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j, d i j (s, x) * (z i * z j)) ∧
      ∀ s > a₀, ‖V₀ s‖ ≤ D ∧ ∀ n : ℕ,
        (∀ q, ‖v s q‖ ≤ A n * H s ^ (-(n : ℝ) / 2) * Λ q ^ (-(n : ℤ))) ∧
        Integrable (fun q ↦ Λ q ^ n * ‖v s q‖) ∧
        (∫ q, Λ q ^ n * ‖v s q‖) ≤ C n * H s ^ (-(((n + 2 : ℕ) : ℝ) / 2)) := by
  intro B d K d₀ W V₀ v
  obtain ⟨hB, hd, hsym, _, _, hK, hBo, hdo, M, ell, _, _, hM, hell, _, _, hmetric⟩ :=
    graph.exists_joinGeometry_metric_data hη hh hH rate L hphase hf hbd
  obtain ⟨_, ⟨hψ₀, _, _⟩, hψ, _, _⟩ :=
    graph_trial_evaluated_graph_jets (R := graph.r) rate hh hH L hf hbd
  have hψ₄ := graph_trial_evaluated_narrow_fixed_jets (R := graph.r) rate hh hH L hf hbd
  obtain ⟨hsmooth, hgrowth⟩ := graph_trial_evaluated_joint_bounds rate hh hH L 4
    (fun i hi ↦ (hf i hi).of_le (by decide)) (fun i hi l hl ↦ hbd i hi l (hl.trans (by decide)))
  rw [← hphase] at hψ₀ hψ hψ₄ hsmooth hgrowth
  simp only [neg_div] at hψ hgrowth
  have hρ (s : ℝ) (hs : s > t₀) : 1 ≤ ρ s := by
    rw [← Real.rpow_zero (H s)]
    exact Real.rpow_le_rpow_of_exponent_ge (mul_pos hh (Real.exp_pos _)) (hH s hs) (by norm_num)
  have hψ₄full : GraphFixedJets t₀ graph.r ρ ⊤ 4 graph.ψ := by
    apply level_fixed_jets_of_joint hsmooth
    intro j m hm
    obtain ⟨D, hD, hb⟩ := hgrowth (j + m)
    exact ⟨D, hD, fun s hs x ↦ (hb s hs x).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hρ s hs) (by omega)) hD)⟩
  have hw (z : ST) (hz : z ∈ Ioi t₀ ×ˢ ball (0 : Space) graph.r) :=
    (graph.slope_bounds z hz).1
  have hrad (z : ST) (hz : z ∈ Ioi t₀ ×ˢ ball (0 : Space) graph.r) :=
    sq_le_physicalGraphRadicand_of_timelike_gap graph.gap_pos.le (graph.spacelike_gap z hz)
  have hlow (m : ℕ) (hm : m ≤ 3) :=
    graph_global_metric_jets hη rpos[graph] rlt[graph] (fun _ _ ↦ le_rfl) (by decide)
      hψ₄ graph.min_slope_pos (pow_pos graph.gap_pos 2) hw hrad hm
  have hfull (m : ℕ) (hm : m ≤ 3) :=
    graph_global_metric_jets hη rpos[graph] rlt[graph] hρ le_top hψ₄full
      graph.min_slope_pos (pow_pos graph.gap_pos 2) hw hrad hm
  obtain ⟨hW, hrapid, hWo, hW₀, hWfull, hv₀, D, A, C, hD, hA, hC, hv⟩ :=
    graph.exists_joinGeometry_level_potential_bounds p hη hh hδ hH hP hψ₀ hψ hV₀ he₀ hV he
  refine ⟨hK, hB, hd, hW, hrapid, fun s x hx ↦ ⟨hBo s x hx, fun i j ↦ hdo i j s x hx,
    hWo s x hx⟩, hsym, fun m hm ↦ (hlow m hm).1, fun m hm ↦ (hlow m hm).2,
    fun m hm ↦ (hfull m hm).1, fun m hm ↦ (hfull m hm).2, hW₀, hWfull, hv₀,
    M, ell, D, A, C, hM, hell, hD, hA, hC, ?_⟩
  intro a₀ ha₀
  obtain ⟨hβ, hβt, hg, _, _, _, _, hgt, hEll, _, _⟩ := hmetric ha₀
  refine ⟨hβ, hβt, hg, ?_, hEll, hv a₀ ha₀⟩
  intro s hs i j n hn x
  simpa only [deriv_const, sub_zero] using hgt s hs i j n hn x

end SmoothedGraph

end RegularGraphTrial

end NLW
