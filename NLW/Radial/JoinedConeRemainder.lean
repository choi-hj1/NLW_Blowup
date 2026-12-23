module

public import NLW.Radial.JoinedWavePremise
public import NLW.Angular.WaveSeparatedCones
public import NLW.Radial.JoinedIntegratedWave

import all NLW.Radial.JoinedWaveTransfer
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # The separated-cone budget for the joined incident waves

The leading cone cost is independent of the slow jet constants. The slow
amplitudes include the radial square from the reciprocal expansion.
-/

public section

open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace NNReal SchwartzMap Topology

namespace NLW

local notation "Harm" => {l : ℤ // l ≠ 0}
local notation "ω[" l "]" => (1 + |(l : ℝ)|)
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²

/-- The direction-independent multiplier constant from (5.6). -/
noncomputable def joinedConePrincipalConstant : ℝ := 5 * (573440 * (512 * Real.exp 1))

theorem joinedConePrincipalConstant_nonneg : 0 ≤ joinedConePrincipalConstant := by
  unfold joinedConePrincipalConstant
  positivity

private theorem iteratedFDerivWithin_eq_of_joinedCone_mem_nhds
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E} {s : Set E}
    (hs : s ∈ 𝓝 x) (n : ℕ) :
    iteratedFDerivWithin ℝ n f s x = iteratedFDeriv ℝ n f x := by
  simpa only [univ_inter, iteratedFDerivWithin_univ] using
    (iteratedFDerivWithin_inter (𝕜 := ℝ) (s := (univ : Set E)) (f := f) (n := n) hs)

private theorem norm_iteratedFDeriv_mul_uniform {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : E → ℂ} {x : E} {A B : ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (n : ℕ)
    (hA : 0 ≤ A)
    (hfj : ∀ j ≤ n, ‖iteratedFDeriv ℝ j f x‖ ≤ A)
    (hgj : ∀ j ≤ n, ‖iteratedFDeriv ℝ j g x‖ ≤ B) :
    ‖iteratedFDeriv ℝ n (fun y => f y * g y) x‖ ≤ (2 : ℝ) ^ n * (A * B) := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn (m := (n : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨t, ht, hgt⟩ := hg.contDiffOn (m := (n : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp (inter_mem hs ht)
  have hnb := ho.mem_nhds hx
  have h := norm_iteratedFDerivWithin_mul_le (hfs.mono (hU.trans inter_subset_left))
    (hgt.mono (hU.trans inter_subset_right)) ho.uniqueDiffOn hx (n := n) le_rfl
  simp_rw [iteratedFDerivWithin_eq_of_joinedCone_mem_nhds hnb] at h
  refine h.trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (A * B) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hfj j (Finset.mem_range_succ_iff.mp hj))
          (hgj _ (Nat.sub_le _ _)) (norm_nonneg _) hA) (Nat.cast_nonneg _)
    _ = _ := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]

private theorem norm_joinedCone_linear_jet_le (P : ProfilePoint →L[ℝ] ℂ)
    (j : ℕ) (z : ProfilePoint) : ‖iteratedFDeriv ℝ (j+1) P z‖ ≤ ‖P‖ := by
  cases j with
  | zero => rw [norm_iteratedFDeriv_one, P.fderiv]
  | succ j =>
    rw [← norm_iteratedFDeriv_fderiv,
      show fderiv ℝ (P : ProfilePoint → ℂ) = fun _ => P from funext fun _ => P.fderiv,
      iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
    exact norm_nonneg _

private theorem exists_joinedCone_weighted_jets {N : ℕ} {Λ : ℝ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) (m k : ℕ) :
    ∃ δ > (0 : ℝ), ∀ lam : ℝ × ℝ → ℝ, ContDiff ℝ ∞ lam → HasCompactSupport lam →
      (∀ y, lam y ∈ Icc (0 : ℝ) 1) → ∀ i : AngularIndex N, ∃ B ≥ (0 : ℝ),
      ∀ (l : ℤ) (z : ProfilePoint), 1 - δ < z.1 →
        let f := fun w : ProfilePoint => (w.1 : ℂ)^2 *
          joinedActualWaveIncidentHarmonic N Λ lam i l w
        ContDiffAt ℝ ∞ f z ∧ ∀ n ≤ m, ‖iteratedFDeriv ℝ n f z‖ ≤ B / ω[l] ^ k := by
  obtain ⟨δ, hδ, hjets⟩ := exists_joinedActualWave_incident_harmonic_jets hN hΛ
  refine ⟨δ, hδ, fun lam hlam hcomp hrange i => ?_⟩
  obtain ⟨hf, hjet⟩ := hjets lam hlam hcomp hrange i
  choose C hC using fun j => hjet j k 2 0
  let B := ∑ j ∈ Finset.range (m + 1), max 0 (C j)
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => le_max_left _ _
  let P : ProfilePoint →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
  let D := max 1 ‖P‖
  have hD : 0 ≤ D := zero_le_one.trans (le_max_left _ _)
  refine ⟨(2 : ℝ)^m * ((2 : ℝ)^m * D^2 * B), by positivity, ?_⟩
  intro l z hz f
  have hnb : profileDomain (1 - δ) ∈ 𝓝 z :=
    mem_of_superset ((isOpen_lt continuous_const continuous_fst).mem_nhds hz)
      (fun w hw => ⟨le_of_lt hw, mem_univ w.2⟩)
  have hz' := mem_of_mem_nhds hnb
  have hf' := (hf l).contDiffAt hnb
  let w := ω[l] ^ k
  let t := 1 + |z.1|
  have hw : 0 < w := by dsimp only [w]; positivity
  have ht : 0 < t := by dsimp only [t]; positivity
  have hP (j : ℕ) : ‖iteratedFDeriv ℝ j P z‖ ≤ D * t := by
    cases j with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      change ‖(z.1 : ℂ)‖ ≤ D * t
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (le_add_of_nonneg_left zero_le_one).trans
        (le_mul_of_one_le_left ht.le (le_max_left _ _))
    | succ j =>
      exact (norm_joinedCone_linear_jet_le P j z).trans
        ((le_max_right _ _).trans (le_mul_of_one_le_right hD (le_add_of_nonneg_right (abs_nonneg _))))
  have hg (j : ℕ) (hj : j ≤ m) :
      ‖iteratedFDeriv ℝ j (joinedActualWaveIncidentHarmonic N Λ lam i l) z‖ ≤ B / (w * t^2) := by
    have hb : C j ≤ B := (le_max_right _ _).trans (Finset.single_le_sum
      (fun b _ => le_max_left 0 (C b)) (Finset.mem_range_succ_iff.mpr hj))
    rw [le_div_iff₀ (mul_pos hw (pow_pos ht _)), mul_comm,
      ← iteratedFDerivWithin_eq_of_joinedCone_mem_nhds hnb]
    simpa only [profileSlowWeight, pow_zero, mul_one, w, t] using (hC j z hz' l).trans hb
  have he : f = fun z => P z * P z * joinedActualWaveIncidentHarmonic N Λ lam i l z :=
    funext fun z => by change (z.1 : ℂ)^2 * _ = (z.1 : ℂ) * (z.1 : ℂ) * _; rw [pow_two]
  rw [he]
  refine ⟨(P.contDiff.contDiffAt.mul P.contDiff.contDiffAt).mul hf', fun n hn => ?_⟩
  have hp (j : ℕ) (hj : j ≤ n) :
      ‖iteratedFDeriv ℝ j (fun z => P z * P z) z‖ ≤ (2 : ℝ)^m * (D * t * (D * t)) :=
    (norm_iteratedFDeriv_mul_uniform P.contDiff.contDiffAt P.contDiff.contDiffAt j
      (mul_nonneg hD ht.le) (fun a _ => hP a) (fun a _ => hP a)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hj.trans hn)) (by positivity))
  change ‖iteratedFDeriv ℝ n (fun z => P z * P z * _) z‖ ≤ _
  calc
    _ ≤ (2 : ℝ)^n * (((2 : ℝ)^m * (D * t * (D * t))) * (B / (w * t^2))) :=
      norm_iteratedFDeriv_mul_uniform (P.contDiff.contDiffAt.mul P.contDiff.contDiffAt) hf' n
        (by positivity) hp (fun j hj => hg j (hj.trans hn))
    _ ≤ (2 : ℝ)^m * (((2 : ℝ)^m * (D * t * (D * t))) * (B / (w * t^2))) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (by positivity)
    _ = _ := by change _ = _ / w; field_simp

private theorem norm_joinedCone_affine_jet_le {f : ProfilePoint → ℂ}
    (L : Space →ᴬ[ℝ] ProfilePoint) (x : Space) (hf : ContDiffAt ℝ ∞ f (L x)) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ n f (L x)‖ * ‖L.contLinear‖ ^ n := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn (m := (n : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp hs
  have hpre : IsOpen (L ⁻¹' U) := L.continuous.isOpen_preimage _ ho
  have hmem : x ∈ L ⁻¹' U := hx
  have h := ((hfs.mono hU).ftaylorSeriesWithin ho.uniqueDiffOn).comp_continuousAffineMap L
  have he := h.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := n) le_rfl hpre.uniqueDiffOn hmem
  rw [iteratedFDerivWithin_eq_of_joinedCone_mem_nhds (hpre.mem_nhds hmem)] at he
  rw [← he]
  change ‖(iteratedFDerivWithin ℝ n f U (L x)).compContinuousLinearMap (fun _ => L.contLinear)‖ ≤ _
  rw [iteratedFDerivWithin_eq_of_joinedCone_mem_nhds (ho.mem_nhds hx)]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    ContinuousMultilinearMap.norm_compContinuousLinearMap_le (iteratedFDeriv ℝ n f (L x))
      (fun _ => L.contLinear)

/-- The actual amplitude of (5.5) on a chart, before spatial modulation. -/
noncomputable def joinedConeAmplitude (N : ℕ) (Λ : ℝ) (lam : ℝ × ℝ → ℝ)
    (L : Space →ᴬ[ℝ] ProfilePoint) (χ : Space → ℝ) (θ : OuterTorus)
    (i : AngularIndex N) (l : Harm) (y : Space) : ℂ :=
  ballTimeCharacter (l.1 • angularLabel N i) θ * ((χ y : ℂ) * (((L y).1 : ℂ)^2 *
    joinedActualWaveIncidentHarmonic N Λ lam i l.1 (L y)))

private theorem norm_joinedCone_character (m : ℤ × ℤ) (θ : OuterTorus) :
    ‖ballTimeCharacter m θ‖ = 1 := by
  rw [ballTimeCharacter_apply, norm_mul]
  simp [AddCircle.fourier_apply]

/-- Section 5.1, (5.6): the amplitude with the radial square and phase character has the required
global jets and the actual `C/N` principal bound. The support condition puts the taper strictly
inside the incident slab. -/
theorem exists_joinedConeAmplitude_jets {N : ℕ} {Λ : ℝ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) (m k : ℕ) :
    ∃ δ > (0 : ℝ), ∀ lam : ℝ × ℝ → ℝ, ContDiff ℝ ∞ lam → HasCompactSupport lam →
      (∀ y, lam y ∈ Icc (0 : ℝ) 1) → ∃ B : AngularIndex N → ℝ, (∀ i, 0 ≤ B i) ∧
      ∀ (L : Space →ᴬ[ℝ] ProfilePoint) (χ : Space → ℝ) (θ : OuterTorus)
        (_hχ : ContDiff ℝ ∞ χ) (_hc : HasCompactSupport χ) (_hχb : ∀ y, |χ y| ≤ 1)
        (_hs : ∀ y ∈ tsupport χ, 1 - δ < (L y).1) {η A : ℝ},
        0 ≤ η → ‖L.contLinear‖ ≤ η → 0 ≤ A →
        (∀ n ≤ m, ∀ y, ‖iteratedFDeriv ℝ n (fun y => (χ y : ℂ)) y‖ ≤ A * η ^ n) →
        let a := joinedConeAmplitude N Λ lam L χ θ
        (∀ i l, ContDiff ℝ ∞ (a i l)) ∧ (∀ i l, HasCompactSupport (a i l)) ∧
        (∀ i l n, n ≤ m → ∀ y, ‖iteratedFDeriv ℝ n (a i l) y‖ ≤ (B i * A) * η ^ n / ω[l.1] ^ k) ∧
        ∀ i y, ‖∑' l : Harm, (waveShiftRadialFactor l.1 (angularRadial N Λ i) * a i l y) *
          l2ModulationPhase (waveShiftFrequency l.1 (angularRadial N Λ i)
            (angularWaveVector N Λ i).1 (angularWaveVector N Λ i).2) y‖ ≤
          joinedConePrincipalConstant / N := by
  obtain ⟨d₁, hd₁, hj⟩ := exists_joinedCone_weighted_jets hN hΛ m k
  obtain ⟨d₂, hd₂, hp⟩ := exists_norm_joinedActualWave_chartPrincipal_le hN hΛ
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, fun lam hlam hc hr => ?_⟩
  choose B hB h using hj lam hlam hc hr
  refine ⟨fun i => (2 : ℝ)^m * B i, fun i => mul_nonneg (by positivity) (hB i), ?_⟩
  intro L χ θ hχ hχc hχb hs η A hη hL hA hχj a
  let g := fun y => (χ y : ℂ)
  let f := fun i (l : Harm) (z : ProfilePoint) => (z.1 : ℂ)^2 *
    joinedActualWaveIncidentHarmonic N Λ lam i l.1 z
  have hg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp hχ
  have hs₀ (i : AngularIndex N) (l : Harm) : tsupport (a i l) ⊆ tsupport χ := by
    refine tsupport_mul_subset_right.trans (tsupport_mul_subset_left.trans ?_)
    exact closure_mono (fun y hy hzero => hy (by simp [hzero]))
  have hzero (i : AngularIndex N) (l : Harm) {y : Space} (hy : y ∉ tsupport χ) :
      a i l =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun hh => hy (hs₀ i l hh))
  have hf (i : AngularIndex N) (l : Harm) {y : Space} (hy : y ∈ tsupport χ) :=
    h i l.1 (L y) ((sub_le_sub_left (min_le_left d₁ d₂) 1).trans_lt (hs y hy))
  have hl : ContDiff ℝ ∞ L := by
    rw [L.decomp]
    exact L.contLinear.contDiff.add contDiff_const
  refine ⟨fun i l => contDiff_iff_contDiffAt.mpr (fun y => ?_),
    fun i l => hχc.of_isClosed_subset (isClosed_tsupport _) (hs₀ i l), ?_, ?_⟩
  · by_cases hy : y ∈ tsupport χ
    · exact contDiffAt_const.mul (hg.contDiffAt.mul ((hf i l hy).1.comp y hl.contDiffAt))
    · exact contDiffAt_const.congr_of_eventuallyEq (hzero i l hy)
  · intro i l n hn y
    have hweight : 0 < ω[l.1] ^ k := by positivity
    by_cases hy : y ∈ tsupport χ
    · have hj' (j : ℕ) (hj : j ≤ n) : ‖iteratedFDeriv ℝ j (f i l ∘ L) y‖ ≤
          (B i / ω[l.1] ^ k) * η ^ j :=
        (norm_joinedCone_affine_jet_le L y (hf i l hy).1 j).trans
          (mul_le_mul ((hf i l hy).2 j (hj.trans hn))
            (pow_le_pow_left₀ (norm_nonneg _) hL _) (by positivity) (div_nonneg (hB i) hweight.le))
      -- Use Leibniz with the scale factor on each summand, including the zeroth jet.
      have hprod : ‖iteratedFDeriv ℝ n (fun y => g y * (f i l ∘ L) y) y‖ ≤
          (2 : ℝ)^n * (A * (B i / ω[l.1]^k) * η^n) := by
        obtain ⟨s, hsn, hfs⟩ := ((hf i l hy).1.comp y hl.contDiffAt).contDiffOn
          (m := (n : ℕ∞ω)) (by simp) (by simp)
        obtain ⟨U, hU, ho, hyU⟩ := mem_nhds_iff.mp hsn
        have hmul := norm_iteratedFDerivWithin_mul_le ((hg.of_le (show (n : ℕ∞ω) ≤ ∞ by simp)).contDiffOn) (hfs.mono hU)
          ho.uniqueDiffOn hyU (n := n) le_rfl
        simp_rw [iteratedFDerivWithin_eq_of_joinedCone_mem_nhds (ho.mem_nhds hyU)] at hmul
        refine hmul.trans ?_
        calc
          _ ≤ ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * (A * (B i / ω[l.1]^k) * η^n) := by
            apply Finset.sum_le_sum
            intro j hj
            have hjn := Finset.mem_range_succ_iff.mp hj
            rw [mul_assoc]
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
            exact (mul_le_mul (hχj j (hjn.trans hn) y) (hj' _ (Nat.sub_le _ _))
              (norm_nonneg _) (mul_nonneg hA (pow_nonneg hη _))).trans_eq (by
                rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hjn])
          _ = _ := by
            rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      change ‖iteratedFDeriv ℝ n (fun x => ballTimeCharacter (l.1 • angularLabel N i) θ •
        (fun y => g y * (f i l ∘ L) y) x) y‖ ≤ _
      have hsmooth : ContDiffAt ℝ (n : ℕ∞ω) (fun y => g y * (f i l ∘ L) y) y :=
        (hg.contDiffAt.mul ((hf i l hy).1.comp y hl.contDiffAt)).of_le (by simp)
      rw [iteratedFDeriv_const_smul_apply' hsmooth, norm_smul, norm_joinedCone_character, one_mul]
      exact hprod.trans ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn)
        (mul_nonneg (mul_nonneg hA (div_nonneg (hB i) hweight.le)) (pow_nonneg hη n))).trans_eq
        (by dsimp only; ring))
    · rw [(hzero i l hy).iteratedFDeriv (𝕜 := ℝ) n |>.eq_of_nhds]
      have hz : ‖iteratedFDeriv ℝ n (0 : Space → ℂ) y‖ = 0 := by
        cases n with
        | zero => rw [norm_iteratedFDeriv_zero]; exact norm_zero
        | succ n => rw [show (0 : Space → ℂ) = (fun _ => 0) from rfl,
            iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
      rw [hz]
      exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hB i)) hA)
        (pow_nonneg hη n)) hweight.le
  · intro i y
    by_cases hy : y ∈ tsupport χ
    · have hb := hp lam hlam hr i (L y)
        ((sub_le_sub_left (min_le_right d₁ d₂) 1).trans (hs y hy).le) (χ y) (hχb y) θ y
      refine (le_of_eq ?_).trans hb
      apply congrArg norm
      apply congrArg tsum
      funext l
      dsimp only [a, joinedConeAmplitude]
      push_cast
      ring
    · have hz : ∀ l, a i l y = 0 := fun l => (hzero i l hy).eq_of_nhds
      simp only [hz, mul_zero, zero_mul, tsum_zero, norm_zero]
      exact div_nonneg joinedConePrincipalConstant_nonneg (Nat.cast_nonneg _)

local notation "s[" N "," Λ "]" => angularRadial N Λ
local notation "k[" N "," Λ "]" => angularWaveVector N Λ

private theorem norm_joinedCone_radialFactor_le (s : ℝ) (l : Harm) :
    ‖waveShiftRadialFactor l.1 s‖ ≤ |s| * ω[l.1] := by
  rw [waveShiftRadialFactor, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, mul_comm |(l.1 : ℝ)|]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (abs_nonneg _)

/-- The sum of projected chart pairings, before taking its norm. -/
@[expose] noncomputable def joinedConeProjectedForm {N : ℕ}
    (F W : AngularIndex N → Op) (U : L²) : ℂ :=
  ∑ i : AngularIndex N, inner ℂ (F i (W i (F i U))) U

/-- The projected form cost at the final wave scales. -/
@[expose] noncomputable def joinedConeFormCost (N : ℕ) (Q ε : ℝ) : ℝ :=
  5 * joinedConePrincipalConstant / Real.sqrt (N : ℝ) + Q * ε ^ (7 / 8 : ℝ)

/-- Uniform norm bound on the projected form. -/
abbrev JoinedConeProjectedBound {N : ℕ} (F W : AngularIndex N → Op) (q : ℝ) : Prop :=
  ∀ U : L², ‖joinedConeProjectedForm F W U‖ ≤ q * ‖U‖ ^ (2 : ℕ)

/-- Section 5.3, (5.34), and (5.6): separated cones for the actual incident amplitudes, with their
Schwartz realization and projected wave form. The symbols are fixed before the envelope and jet
constants; both remainders are uniform in phase and in the allowed scaled charts. -/
theorem exists_joinedConeRemainder_planar {N : ℕ} {Λ : ℝ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) (σ : ℝ) :
    let s := s[N,Λ]
    let k := k[N,Λ]
    ∃ δ > (0 : ℝ), ∃ radius > (0 : ℝ), ∃ (J : AngularIndex N → Space → ℝ)
      (hJ : ∀ i, ContDiff ℝ ∞ (J i)) (hJb : ∀ i ξ, J i ξ ∈ Icc (0 : ℝ) 1)
      (hJt : ∀ i, (Complex.ofReal ∘ J i).HasTemperateGrowth)
      (_hLt : ∀ i, (waveCancellationQuotient (s i) (k i).1 (k i).2 (J i)).HasTemperateGrowth)
      (hL : ∀ i, ContDiff ℝ ∞ (waveCancellationQuotient (s i) (k i).1 (k i).2 (J i)))
      (CL : AngularIndex N → ℝ) (hCL : ∀ i, 0 ≤ CL i)
      (hLo : ∀ (i : AngularIndex N) (n : ℕ), n ≤ 3 → ∀ ξ : Space,
        ‖iteratedFDeriv ℝ n (waveCancellationQuotient (s i) (k i).1 (k i).2 (J i)) ξ‖ ≤
          CL i * Real.sqrt (1 + ‖ξ‖ ^ 2) ^ (-2 - (n : ℝ))),
    let L (i : AngularIndex N) : Op := boundedFourierMultiplierL2 (waveCancellationQuotient (s i) (k i).1 (k i).2 (J i))
      (hL i).continuous.measurable (norm_symbol_le_of_order (neg_nonpos.mpr (zero_le_two : (0 : ℝ) ≤ 2)) (hCL i) (hLo i))
    let M (i : AngularIndex N) : Op := boundedFourierMultiplierL2 (fun ξ => 1 + (J i ξ : ℂ))
      (measurable_of_temperate_symbol ((Function.HasTemperateGrowth.const (1 : ℂ)).add (hJt i)))
      (norm_wave_add_cutoff_le (hJb i))
    (∀ i, Function.Even (J i)) ∧
    (Pairwise fun i k => Disjoint (Function.support (J i) ∩ (Metric.closedBall (0 : Space) radius)ᶜ)
      (Function.support (J k) ∩ (Metric.closedBall (0 : Space) radius)ᶜ)) ∧
    (∀ i (n : ℕ), ∃ c > (0 : ℝ), ∀ ξ,
      ‖iteratedFDeriv ℝ n (J i) ξ‖ ≤ c * (1 + ‖ξ‖) ^ (-(n : ℝ))) ∧
    ∀ lam : ℝ × ℝ → ℝ, ContDiff ℝ ∞ lam → HasCompactSupport lam →
      (∀ y, lam y ∈ Icc (0 : ℝ) 1) → ∀ A ≥ (0 : ℝ),
      ∃ R Q : ℝ, 0 ≤ Q ∧ 0 ≤ R ∧
      ∀ ε ∈ Icc (0 : ℝ) 1, ∀ (P : Space →ᴬ[ℝ] ProfilePoint) (χ : Space → ℝ) (θ : OuterTorus),
        ContDiff ℝ ∞ χ → HasCompactSupport χ → (∀ y, |χ y| ≤ 1) →
        (∀ y ∈ tsupport χ, 1 - δ < (P y).1) → ‖P.contLinear‖ ≤ ε ^ (7 / 8 : ℝ) →
        (∀ n ≤ 12, ∀ y, ‖iteratedFDeriv ℝ n (fun y => (χ y : ℂ)) y‖ ≤
          A * (ε ^ (7 / 8 : ℝ)) ^ n) →
        let a := joinedConeAmplitude N Λ lam P χ θ
        let F : AngularIndex N → Op := fun i => l2FourierCutoffCLM (J i) (hJ i).continuous.measurable (abs_wave_cutoff_le (hJb i))
        ∃ (ha : ∀ (i : AngularIndex N) (l : Harm), ContDiff ℝ ∞ (a i l)) (b : AngularIndex N → Harm → ℝ)
          (hb : ∀ i l y, ‖a i l y‖ ≤ b i l)
          (b' : AngularIndex N → Harm → ℝ≥0)
          (hb' : ∀ i l y, ‖waveShiftRadialFactor l.1 (s i) * a i l y‖ ≤ b' i l),
        let W (i : AngularIndex N) : Op := ∑' l : Harm,
          modulatedCoefficientL2 (waveShiftFrequency l.1 (s i) (k i).1 (k i).2)
            (fun y => waveShiftRadialFactor l.1 (s i) * a i l y)
            (measurable_const.mul (ha i l).continuous.measurable) (hb' i l)
        @JoinedConeProjectedBound N F W (joinedConeFormCost N Q ε) ∧
        (∀ i, Summable fun l => (b' i l : ℝ)) ∧
        ∃ C : AngularIndex N → Harm → Op,
          (∀ i, Summable (C i)) ∧
          (∀ i l (u : 𝓢(Space, ℂ)), C i l (u.toLp 2) =
            waveCancellationHarmonicSchwartz l.1 (angularTemporal N i) (s i) (k i).1 (k i).2 σ
              (EuclideanSpace.basisFun (Fin 3) ℝ 0) (EuclideanSpace.basisFun (Fin 3) ℝ 1)
              (EuclideanSpace.basisFun (Fin 3) ℝ 2) (J i) (a i l)
              (ha i l).continuous.measurable (hb i l) (L i) (M i) u) ∧
          ‖(∑ i : AngularIndex N, ∑' l : Harm, C i l) -
            ((-2 * σ : ℝ) : ℂ) • (∑ i : AngularIndex N, (W i - F i * W i * F i))‖ ≤
            R * ε ^ (7 / 8 : ℝ) := by
  intro s k
  have hN₁ : 1 ≤ N := by omega
  obtain ⟨card, hs, hd, hk, hsep⟩ := joinedActualWave_incident_cone_data hN₁
    ((by norm_num : (0 : ℝ) < 4).trans_le hΛ)
  obtain ⟨rad, aperture, J, hJ, hJb, hJt, hL, CL, hCL, hLo, K, Kball,
    hrad, haperture, hK, hKb, hgap, hgeo, hcones, hdisj, hdil, hJs, hLt, hproj₀, hcone⟩ :=
    exists_wave_cancellation_separated_cones (Finset.univ : Finset (AngularIndex N)) N
      (by omega) (by simpa only [Finset.card_univ] using card)
      (angularTemporal N) s (fun i => (k i).1) (fun i => (k i).2) σ hs hd hk hsep
  obtain ⟨δ, hδ, hjets⟩ := exists_joinedConeAmplitude_jets hN hΛ 12 5
  refine ⟨δ, hδ, rad, hrad, J, hJ, hJb, hJt, hLt, hL, CL, hCL, hLo, ?_⟩
  intro L M
  refine ⟨fun i => (hgeo i).1, (fun i j hij => hdisj (Finset.mem_univ i) (Finset.mem_univ j) hij), hJs, ?_⟩
  intro lam hlam hcomp hla A hA
  obtain ⟨B, hB, hj⟩ := hjets lam hlam hcomp hla
  let D (i : AngularIndex N) : ℝ := B i * A
  have hD (i : AngularIndex N) : 0 ≤ D i := mul_nonneg (hB i) hA
  let H : ℝ := ∑' l : Harm, 1 / ω[l.1]^2
  let R : ℝ := (∑ i, K i * D i) * H
  let Q : ℝ := Kball * ∑ i, |s i| * D i
  have hR : 0 ≤ R := mul_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hK i) (hD i))
    (tsum_nonneg fun _ => by positivity)
  have hQ : 0 ≤ Q := mul_nonneg hKb (Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hD i))
  refine ⟨R, Q, hQ, hR, ?_⟩
  intro ε hε P χ θ hχ hχc hχb hsl hP ht a F
  let t := ε ^ (7 / 8 : ℝ)
  have ht₀ : 0 ≤ t := Real.rpow_nonneg hε.1 _
  have ht₁ : t ≤ 1 := Real.rpow_le_one hε.1 hε.2 (by norm_num)
  obtain ⟨ha, hc, haj, hap⟩ := hj P χ θ hχ hχc hχb hsl ht₀ hP hA ht
  let b (i : AngularIndex N) (l : Harm) := D i / ω[l.1]^5
  have hb (i : AngularIndex N) (l : Harm) (y : Space) : ‖a i l y‖ ≤ b i l := by
    simpa only [norm_iteratedFDeriv_zero, pow_zero, mul_one] using haj i l 0 (by decide) y
  let b' (i : AngularIndex N) (l : Harm) : ℝ≥0 := ⟨|s i| * D i / ω[l.1]^2,
    div_nonneg (mul_nonneg (abs_nonneg _) (hD i)) (by positivity)⟩
  have hb' (i : AngularIndex N) (l : Harm) (y : Space) :
      ‖waveShiftRadialFactor l.1 (s i) * a i l y‖ ≤ b' i l := by
    rw [norm_mul]
    have hw : 1 ≤ ω[l.1] := le_add_of_nonneg_right (abs_nonneg _)
    calc
      _ ≤ (|s i| * ω[l.1]) * b i l := mul_le_mul (norm_joinedCone_radialFactor_le (s i) l)
        (hb i l y) (norm_nonneg _) (by positivity)
      _ = (|s i| * D i) / ω[l.1]^4 := by dsimp only [b]; field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (hD i)) (by positivity)
        (pow_le_pow_right₀ hw (by decide))
  have hsb (i : AngularIndex N) : Summable fun l => (b' i l : ℝ) := by
    change Summable fun l : Harm => |s i| * D i / ω[l.1]^2
    simpa only [div_eq_mul_inv, one_mul] using
      (summable_shift_harmonic_inverse_square.mul_left (|s i| * D i))
  have hjet (i : AngularIndex N) (l : Harm) (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 12) (y : Space) :
      ‖iteratedFDeriv ℝ n (a i l) y‖ ≤ t * D i / ω[l.1]^5 :=
    (haj i l n hn' y).trans (div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht₀ ht₁ hn) (hD i)).trans_eq (by rw [pow_one, mul_comm]))
      (by positivity))
  obtain ⟨⟨C, hsum, hcore, hnorm⟩, hproj⟩ :=
    hcone hε.1 a ha hc D hD hjet b hb b' hb' (fun i _ => hsb i)
  refine ⟨ha, b, hb, b', hb', ?_, hsb, C, fun i => hsum i (Finset.mem_univ i), hcore, ?_⟩
  · intro U
    exact (hproj _ joinedConePrincipalConstant_nonneg (fun i _ => hap i) U).trans_eq (by
      dsimp only [joinedConeFormCost, Q, t]; rw [mul_comm (ε ^ (7 / 8 : ℝ))])
  · exact hnorm.trans_eq (by dsimp only [R, H, t]; ring)

/-- The universal coefficient of the inverse-square-root wave cost. -/
noncomputable def joinedConeWaveConstant : ℝ := 5 * joinedConePrincipalConstant

theorem joinedConeWaveConstant_nonneg : 0 ≤ joinedConeWaveConstant :=
  mul_nonneg (by norm_num) joinedConePrincipalConstant_nonneg

/-- The phase-fibre cost before the averaged load transfer. -/
@[expose] noncomputable def joinedConeLocalCost (ε : ℝ) (j N : ℕ) (R Δ Q : ℝ) : ℝ :=
  (R * ε ^ (7 / 8 : ℝ) + Δ * ε ^ (7 / 8 : ℝ)) / 2 +
    ((j : ℝ) + 1 / 2) * joinedConeFormCost N Q ε

/-- Section 5.4, (5.40): after the cone count is fixed, the slow, metric, and load constants are
fixed before shrinking epsilon. The two inequalities are the scalar budget of the integrated chart
test and the absorption budget of the native coercivity theorem, respectively. -/
theorem eventually_joinedConeRemainder_budgets (m : ℕ) :
    ∃ Nmin : ℕ, 56033280 ≤ Nmin ∧ ∀ N ≥ Nmin,
      ∀ (C R Δ Q B₀ D Rrad p : ℝ), 0 < p → 0 ≤ R → 0 ≤ Δ → 0 ≤ Q → 0 ≤ B₀ → 0 ≤ D →
      let c := joinedConeWaveConstant
      let W := (R + Δ) / 2 + ((m : ℝ) + 1) * Q + B₀ * D
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        0 < ε ∧ ε ≤ 1 ∧ 1 ≤ radialCut ε ∧
        outerZeroOrderBudget ε (ε ^ (3 / 64 : ℝ)) (radialCut ε) C c
          (Rrad * ε ^ p) (W * ε ^ (7 / 8 : ℝ)) m N ≤ 1 / 16 ∧
        ∀ j ≤ m, 0 ≤ joinedConeLocalCost ε j N R Δ Q ∧
          joinedConeLocalCost ε j N R Δ Q + B₀ * (D * ε ^ (7 / 8 : ℝ)) ≤
            c * ((j : ℝ) + 1 / 2) / Real.sqrt (N : ℝ) + W * ε ^ (7 / 8 : ℝ) := by
  obtain ⟨Nmin, _, hN⟩ := eventually_joinedWave_power_budgets m joinedConeWaveConstant
  refine ⟨max 56033280 Nmin, le_max_left _ _, ?_⟩
  intro N hn C R Δ Q B₀ D Rrad p hp hR hΔ hQ hB₀ hD c W
  filter_upwards [hN N ((le_max_right _ _).trans hn) C Rrad W p hp] with ε hε
  obtain ⟨he, he₁, hK, hb⟩ := hε
  refine ⟨he, he₁, hK, hb, ?_⟩
  intro j hj
  have hpow := Real.rpow_nonneg he.le (7 / 8 : ℝ)
  have hs : 0 ≤ (j : ℝ) + 1 / 2 := by positivity
  have hcost : 0 ≤ joinedConeFormCost N Q ε := by
    unfold joinedConeFormCost
    exact add_nonneg (div_nonneg (mul_nonneg (by norm_num) joinedConePrincipalConstant_nonneg)
      (Real.sqrt_nonneg _)) (mul_nonneg hQ hpow)
  refine ⟨add_nonneg (div_nonneg (add_nonneg (mul_nonneg hR hpow) (mul_nonneg hΔ hpow))
    (by norm_num)) (mul_nonneg hs hcost), ?_⟩
  have hσ : (j : ℝ) + 1 / 2 ≤ (m : ℝ) + 1 :=
    add_le_add (Nat.cast_le.mpr hj) (by norm_num)
  have hh := joinedWave_chart_budget_le (N := N) (C := c) ((j : ℝ) + 1 / 2) hB₀
    (le_refl (R * ε ^ (7 / 8 : ℝ))) (le_refl (Δ * ε ^ (7 / 8 : ℝ)))
    (show joinedConeFormCost N Q ε ≤ c / Real.sqrt (N : ℝ) + Q * ε ^ (7 / 8 : ℝ) from le_rfl)
    (le_refl (D * ε ^ (7 / 8 : ℝ)))
  rw [abs_of_nonneg hs] at hh
  exact hh.trans (add_le_add_right (mul_le_mul_of_nonneg_right
    (add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_right hσ hQ) _) _) hpow) _)

section Local

local notation "S" => 𝓢(Space, ℂ)
local notation "End" => Module.End ℂ S
local notation "e" => shellWaveEmbedding

/-- Section 5.3, Lemma 5.5: convert the planar cone bound and a smooth-core metric/cutoff comparison
to the local remainder with the *individual* flux jet used in the integrated chart test. The load
and field are read back on the smooth core; the primitive is not replaced by an operator on the
field. -/
theorem abs_re_inner_joinedConeRemainder_local_le {ι : Type*} {N j : ℕ} {ε R Δ Q : ℝ}
    (A D W : ι → C(OuterTorus, Op)) (u v : ι → C(OuterTorus, L²))
    (i : ι) (θ : OuterTorus) (w load : L²)
    (X M K M₁ G : End) (F₀ : Op) (P V : AngularIndex N → Op)
    (z f : S) (hε : 0 ≤ ε) (hΔ : 0 ≤ Δ)
    (hD : ∀ z', D i θ (e z') = e ((X * M₁ * X) z'))
    (hF₀ : ∀ z', F₀ (e z') = e (G z'))
    (hg : WaveGain schwartzWaveSeminorm 0 (Δ * ε ^ (7 / 8 : ℝ))
      (waveTestCommutator X M K 0 - X * M₁ * X - G))
    (hF : ‖F₀ - ((-2 * ((j : ℝ) + 1 / 2) : ℝ) : ℂ) •
      (∑ k : AngularIndex N, (V k - P k * V k * P k))‖ ≤ R * ε ^ (7 / 8 : ℝ))
    (hP : JoinedConeProjectedBound P V (joinedConeFormCost N Q ε))
    (hW : W i θ = ∑ k : AngularIndex N, V k)
    (hX : ∀ a b, ⟪e (X a), e b⟫_ℂ = ⟪e a, e (X b)⟫_ℂ)
    (hM : ∀ a b, ⟪e (M a), e b⟫_ℂ = ⟪e a, e (M b)⟫_ℂ)
    (hK : ∀ a b, ⟪e (K a), e b⟫_ℂ = ⟪e a, e (K b)⟫_ℂ)
    (hXK : Commute X K) (hf : M (K (X f + Complex.I • z)) = 0)
    (hw : w = e z) (huz : u i θ = e z) (hAz : A i θ (e z) = e ((X * M * X) z))
    (hload : load = v i θ - (1 / 4 : ℂ) • e (K f)) :
    |(⟪load, A i θ w⟫_ℂ).re + ((j : ℝ) + 1 / 2) * (⟪W i θ w, w⟫_ℂ).re -
      joinedWaveTransferFluxJet A D u v i θ / 2| ≤ joinedConeLocalCost ε j N R Δ Q * ‖w‖ ^ 2 := by
  let Y := ∑ k : AngularIndex N, P k * V k * P k
  have hf' : ‖F₀ - ((-2 * ((j : ℝ) + 1 / 2) : ℝ) : ℂ) • (W i θ - Y)‖ ≤
      R * ε ^ (7 / 8 : ℝ) := by
    rw [hW, ← Finset.sum_sub_distrib]
    exact hF
  have hp' : ‖⟪Y (e z), e z⟫_ℂ‖ ≤ joinedConeFormCost N Q ε * ‖e z‖ ^ 2 := by
    open ContinuousLinearMap in
    simpa only [Y, sum_apply, sum_inner, mul_apply_eq_comp, joinedConeProjectedForm] using hP (e z)
  obtain ⟨F, hFn, hFc⟩ := exists_joinedWaveCorrectedCommutator_of_planar X M K M₁ G
    (D i θ) F₀ (W i θ) Y (mul_nonneg hΔ (Real.rpow_nonneg hε _)) hD hF₀ hg hf'
  have h := abs_re_inner_waveCancellation_add_le hFn hp'
  have hsp := re_inner_joinedWave_metric_eq_commutator e X M K hX hM hK hXK hf
  have hzero : waveTestCommutator X M K 0 = (Complex.I / 4 : ℂ) • waveSpatialDifference X M K := by
    simp [waveTestCommutator]
  have hc : (⟪F (e z), e z⟫_ℂ).re =
      2 * (⟪-(1 / 4 : ℂ) • e (K f), A i θ (e z)⟫_ℂ).re - (⟪e z, D i θ (e z)⟫_ℂ).re := by
    have hre : (⟪D i θ (e z), e z⟫_ℂ).re = (⟪e z, D i θ (e z)⟫_ℂ).re :=
      inner_re_symm (𝕜 := ℂ) _ _
    rw [hFc, hzero, inner_sub_left, Complex.sub_re, hre]
    change (⟪e ((Complex.I / 4 : ℂ) • (waveSpatialDifference X M K) z), e z⟫_ℂ).re - _ = _
    rw [← hsp, map_smul, hAz]
  have he : (⟪load, A i θ w⟫_ℂ).re - joinedWaveTransferFluxJet A D u v i θ / 2 =
      (⟪F (e z), e z⟫_ℂ).re / 2 := by
    rw [hload, hw, inner_sub_left, Complex.sub_re, hc]
    simp only [joinedWaveTransferFluxJet, ContinuousMap.coe_mk, huz, neg_smul, inner_neg_left,
      Complex.neg_re]
    ring
  have hj : 0 ≤ (j : ℝ) + 1 / 2 := by positivity
  rw [add_sub_right_comm, he, hw]
  simpa only [abs_of_nonneg hj, joinedConeLocalCost] using h

/-- Section 5.4, (5.40): use the cone costs in the integrated physical chart test. The inputs not
supplied by the planar estimate are the shell readbacks and the order-zero comparison with the
planar commutator. -/
theorem abs_inner_joinedConeRemainder_integrated_le {ι : Type*} (I : Finset ι)
    {a b J : ℝ} (hJ : 0 < J) (y : ι → UnitSphere) (χ : ι → UnitSphere × ℝ → ℝ)
    (hχ : ∀ i, Measurable (χ i)) (hχb : ∀ i z, |χ i z| ≤ 1)
    (hk : ∀ᵐ z ∂(physicalSphereArea J).prod (volume : Measure ℝ), ∑ i ∈ I, (χ i z) ^ 2 ≤ 1)
    (A D W : ι → C(OuterTorus, Op)) (L U : JoinedPhysicalShellScalarL2 a b J)
    (u v : ι → C(OuterTorus, L²)) (load : OuterTorus → ι → L²)
    (E : OuterTorus → ι → Op) (Ω : ℝ × ℝ) (τ : ℝ)
    (hA : ∀ i ∈ I, ∀ θ, HasDerivAt (fun t => A i (θ + outerPhaseShift Ω t)) (D i θ) 0)
    (hu : ∀ i ∈ I, ∀ θ, HasDerivAt (fun t => u i (θ + outerPhaseShift Ω t)) (v i θ) 0)
    (hs : ∀ i ∈ I, ∀ θ x y, ⟪A i θ x, y⟫_ℂ = ⟪x, A i θ y⟫_ℂ)
    {ε R Δ Q B₀ d rWave : ℝ} {j m N : ℕ}
    (hε : 0 ≤ ε) (hj : j ≤ m) (hΔ : 0 ≤ Δ) (hB₀ : 0 ≤ B₀) (hd : 0 ≤ d)
    (hr : 0 ≤ joinedConeLocalCost ε j N R Δ Q)
    (hbudget : joinedConeLocalCost ε j N R Δ Q + B₀ * d ≤
      joinedConeWaveConstant * ((j : ℝ) + 1 / 2) / Real.sqrt (N : ℝ) + rWave) :
    let B := fun i => l2ChartMap (l2ShellWaveChart hJ (y i)) (χ i) (hχ i) (hχb i)
    let S₀ := joinedActualWaveCompression (a := a) (b := b) (joinedActualWaveChartFamily I B A)
    let W₀ := joinedActualWaveCompression (a := a) (b := b) (joinedActualWaveChartFamily I B W)
    let avg := joinedShellAverage a b J τ
    let l := joinedNativePhaseSliceLine a b J (avg L)
    let u₀ := joinedNativePhaseSliceLine a b J (avg U)
    (∀ᵐ θ ∂outerTorusMeasure, ∀ i ∈ I, ‖A i θ‖ ≤ B₀ ∧ ‖E θ i‖ ≤ d ∧
      B i (l θ) = load θ i + E θ i (B i (u₀ θ)) ∧
      ∃ (X M K M₁ G : End) (F₀ : Op) (P V : AngularIndex N → Op) (z f : S),
        (∀ z', D i θ (e z') = e ((X * M₁ * X) z')) ∧
        (∀ z', F₀ (e z') = e (G z')) ∧
        WaveGain schwartzWaveSeminorm 0 (Δ * ε ^ (7 / 8 : ℝ))
          (waveTestCommutator X M K 0 - X * M₁ * X - G) ∧
        ‖F₀ - ((-2 * ((j : ℝ) + 1 / 2) : ℝ) : ℂ) •
          (∑ k : AngularIndex N, (V k - P k * V k * P k))‖ ≤ R * ε ^ (7 / 8 : ℝ) ∧
        JoinedConeProjectedBound P V (joinedConeFormCost N Q ε) ∧
        W i θ = (∑ k : AngularIndex N, V k) ∧
        (∀ a b, ⟪e (X a), e b⟫_ℂ = ⟪e a, e (X b)⟫_ℂ) ∧
        (∀ a b, ⟪e (M a), e b⟫_ℂ = ⟪e a, e (M b)⟫_ℂ) ∧
        (∀ a b, ⟪e (K a), e b⟫_ℂ = ⟪e a, e (K b)⟫_ℂ) ∧
        Commute X K ∧ M (K (X f + Complex.I • z)) = 0 ∧
        B i (u₀ θ) = e z ∧ u i θ = e z ∧ A i θ (e z) = e ((X * M * X) z) ∧
        load θ i = v i θ - (1 / 4 : ℂ) • e (K f)) →
    |⟪L, ε • joinedPairingMultiplier avg S₀ U⟫_ℝ +
      ε * ((j : ℝ) + 1 / 2) * ⟪joinedPairingMultiplier avg W₀ U, U⟫_ℝ| ≤
      ε * (joinedConeWaveConstant * (m + 1) / Real.sqrt (N : ℝ) + rWave) * ‖U‖ ^ 2 := by
  intro B S₀ W₀ avg l u₀ hchart
  apply abs_inner_joinedWaveTransfer_integrated_le I hJ y χ hχ hχb hk A D W L U u v load E Ω τ
    hA hu hs hε joinedConeWaveConstant_nonneg hj hB₀ hd hr hbudget
  filter_upwards [hchart] with θ hθ i hi
  obtain ⟨hAn, hEn, hsplit, X, M, K, M₁, G, F₀, P, V, z, f, hD, hG, hg, hF, hP, hW,
    hX, hM, hK, hXK, hf, hw, huz, hAz, hl⟩ := hθ i hi
  exact ⟨hAn, hEn, hsplit, abs_re_inner_joinedConeRemainder_local_le A D W u v i θ
    (B i (u₀ θ)) (load θ i) X M K M₁ G F₀ P V z f hε hΔ hD hG hg hF hP hW
    hX hM hK hXK hf hw huz hAz hl⟩

end Local

end NLW
