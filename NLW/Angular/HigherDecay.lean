module

public import NLW.Angular.HigherSourceRegularity
public import NLW.Angular.ResonantRapidity
public import NLW.Angular.ChartSourceJets

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Prod
import NLW.Angular.EnvelopeWords
import NLW.Angular.ProfileMultipliers
import Mathlib.Tactic.Ring

/-! # Rapid time decay of the higher inward heat forcing

Within jets are taken on the entire time half-space. Their estimates may be
restricted to a spatial set, in particular to the unit sphere.
-/

public section

open Set Function
open scoped ContDiff BigOperators Pointwise

namespace NLW

open SlowProfile

variable {a : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private abbrev slab (a : ℝ) (E : Type*) := Ici a ×ˢ (univ : Set E)

private theorem slab_unique : UniqueDiffOn ℝ (slab a E) :=
  UniqueDiffOn.prod (uniqueDiffOn_Ici a) uniqueDiffOn_univ

/-- Uniform weighted bounds for all joint time and space jets on a closed slab,
measured over a specified set of spatial points. -/
@[expose] def HasTimeJetBound (a : ℝ) (S : Set E) (W : ℝ → ℝ) (f : ℝ × E → ℂ) : Prop :=
  ContDiffOn ℝ ∞ f (Ici a ×ˢ (univ : Set E)) ∧
    ∀ n : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ a, ∀ x ∈ S,
      ‖iteratedFDerivWithin ℝ n f (Ici a ×ˢ (univ : Set E)) (t, x)‖ ≤ M * W t

/-- Rapid time decay of every joint jet, uniformly on the indicated spatial set. -/
@[expose] def HasRapidTimeJets (a : ℝ) (S : Set E) (f : ℝ × E → ℂ) : Prop :=
  ∀ b : ℤ, HasTimeJetBound a S (fun t ↦ (1 + |t|) ^ b) f

private theorem HasTimeJetBound.add {S : Set E} {W : ℝ → ℝ} {f g : ℝ × E → ℂ}
    (hf : HasTimeJetBound a S W f) (hg : HasTimeJetBound a S W g) :
    HasTimeJetBound a S W (fun z ↦ f z + g z) := by
  refine ⟨hf.1.add hg.1, fun n ↦ ?_⟩
  obtain ⟨A, hA, hAb⟩ := hf.2 n
  obtain ⟨B, hB, hBb⟩ := hg.2 n
  refine ⟨A + B, add_nonneg hA hB, fun t ht x hx ↦ ?_⟩
  have hz : (t, x) ∈ slab a E := ⟨ht, mem_univ _⟩
  rw [fun_iteratedFDerivWithin_add_apply (hf.1.contDiffWithinAt hz |>.of_le (by simp))
    (hg.1.contDiffWithinAt hz |>.of_le (by simp)) slab_unique hz, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hAb t ht x hx) (hBb t ht x hx))

private theorem HasTimeJetBound.mul {S : Set E} {W V : ℝ → ℝ} {f g : ℝ × E → ℂ}
    (hf : HasTimeJetBound a S W f) (hg : HasTimeJetBound a S V g)
    (hW : ∀ t ≥ a, 0 ≤ W t) :
    HasTimeJetBound a S (fun t ↦ W t * V t) (fun z ↦ f z * g z) := by
  refine ⟨hf.1.mul hg.1, fun n ↦ ?_⟩
  choose A hA hAb using hf.2
  choose B hB hBb using hg.2
  refine ⟨∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * A k * B (n-k),
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA k)) (hB _),
    fun t ht x hx ↦ ?_⟩
  have hz : (t, x) ∈ slab a E := ⟨ht, mem_univ _⟩
  refine (norm_iteratedFDerivWithin_mul_le hf.1 hg.1 slab_unique hz (by simp)).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k _
  calc
    _ ≤ (n.choose k : ℝ) * (A k * W t) * (B (n-k) * V t) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hAb k t ht x hx) (Nat.cast_nonneg _))
        (hBb (n-k) t ht x hx) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (hA _) (hW t ht)))
    _ = _ := by ring

private theorem HasTimeJetBound.const {S : Set E} (c : ℂ) :
    HasTimeJetBound a S (fun _ ↦ 1) (fun _ ↦ c) := by
  refine ⟨contDiffOn_const, fun n ↦ ⟨‖c‖, norm_nonneg _, fun t ht x _ ↦ ?_⟩⟩
  have hz : (t, x) ∈ slab a E := ⟨ht, mem_univ _⟩
  cases n with
  | zero => simp
  | succ n => simp [iteratedFDerivWithin_succ_const, norm_nonneg]

private theorem HasTimeJetBound.direction {S : Set E} {W : ℝ → ℝ} {f : ℝ × E → ℂ}
    (hf : HasTimeJetBound a S W f) (v : ℝ × E) :
    HasTimeJetBound a S W (fun z ↦ fderivWithin ℝ f (slab a E) z v) := by
  have hD := hf.1.fderivWithin (m := ∞) (slab_unique (E := E) (a := a)) (by simp)
  refine ⟨hD.clm_apply contDiffOn_const, fun n ↦ ?_⟩
  obtain ⟨M, hM, hb⟩ := hf.2 (n+1)
  refine ⟨‖v‖ * M, mul_nonneg (norm_nonneg _) hM, fun t ht x hx ↦ ?_⟩
  have hz : (t, x) ∈ slab a E := ⟨ht, mem_univ _⟩
  have h := norm_iteratedFDerivWithin_clm_apply_const (c := v)
    (hD.contDiffWithinAt hz) slab_unique hz (n := n) (by simp)
  rw [norm_iteratedFDerivWithin_fderivWithin slab_unique hz] at h
  exact h.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hb t ht x hx) (norm_nonneg _))

private theorem HasTimeJetBound.congr {S : Set E} {W : ℝ → ℝ} {f g : ℝ × E → ℂ}
    (hf : HasTimeJetBound a S W f) (he : EqOn f g (slab a E)) :
    HasTimeJetBound a S W g := by
  refine ⟨hf.1.congr fun z hz ↦ (he hz).symm, fun n ↦ ?_⟩
  obtain ⟨M, hM, hb⟩ := hf.2 n
  refine ⟨M, hM, fun t ht x hx ↦ ?_⟩
  rw [← iteratedFDerivWithin_congr he (show (t, x) ∈ slab a E from ⟨ht, mem_univ x⟩) n]
  exact hb t ht x hx

private theorem HasTimeJetBound.timeDeriv {S : Set E} {W : ℝ → ℝ} {f : ℝ × E → ℂ}
    (hf : HasTimeJetBound a S W f) :
    HasTimeJetBound a S W (fun z ↦ derivWithin (fun t ↦ f (t, z.2)) (Ici a) z.1) := by
  refine (hf.direction (1, 0)).congr fun z hz ↦ ?_
  have hline : HasDerivAt (fun t : ℝ ↦ (t, z.2)) (1, 0) z.1 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have hmap : MapsTo (fun t : ℝ ↦ (t, z.2)) (Ici a) (slab a E) :=
    fun t ht ↦ ⟨ht, mem_univ _⟩
  exact (((hf.1.differentiableOn (by simp) z hz).hasFDerivWithinAt.comp_hasDerivWithinAt
    z.1 hline.hasDerivWithinAt hmap).derivWithin (uniqueDiffOn_Ici a z.1 hz.1)).symm

private theorem HasRapidTimeJets.mul_growth {S : Set E} {f g : ℝ × E → ℂ}
    (hf : HasRapidTimeJets a S f)
    (hg : ∃ p : ℤ, HasTimeJetBound a S (fun t ↦ (1 + |t|) ^ p) g) :
    HasRapidTimeJets a S (fun z ↦ f z * g z) := by
  obtain ⟨p, hg⟩ := hg
  intro b
  have hp (t : ℝ) : 0 < 1 + |t| := by positivity
  simpa only [← zpow_add₀ (hp _).ne', sub_add_cancel] using
    (hf (b-p)).mul hg (fun t _ ↦ (zpow_pos (hp t) _).le)

private theorem HasRapidTimeJets.zero (S : Set E) :
    HasRapidTimeJets a S (fun _ ↦ 0) := by
  intro b
  exact ⟨contDiffOn_const, fun n ↦ ⟨0, le_rfl, by simp⟩⟩

private theorem time_base_pos (t : ℝ) : 0 < 1 + |t| := by positivity

private abbrev PolynomialJets (a : ℝ) (S : Set E) (f : ℝ × E → ℂ) :=
  ∃ p : ℤ, HasTimeJetBound a S (fun t ↦ (1 + |t|) ^ p) f

private theorem PolynomialJets.const {S : Set E} (c : ℂ) :
    PolynomialJets a S (fun _ ↦ c) :=
  ⟨0, by simpa only [zpow_zero] using HasTimeJetBound.const (a := a) (S := S) c⟩

private theorem PolynomialJets.mul {S : Set E} {f g : ℝ × E → ℂ}
    (hf : PolynomialJets a S f) (hg : PolynomialJets a S g) :
    PolynomialJets a S (fun z ↦ f z * g z) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨p+q, by
    simpa only [zpow_add₀ (time_base_pos _).ne'] using
      (hp.mul hq fun t _ ↦ (zpow_pos (time_base_pos t) _).le)⟩

private theorem PolynomialJets.add {S : Set E} {f g : ℝ × E → ℂ}
    (hf : PolynomialJets a S f) (hg : PolynomialJets a S g) :
    PolynomialJets a S (fun z ↦ f z + g z) := by
  have raise {u : ℝ × E → ℂ} {p q : ℤ} (hpq : p ≤ q)
      (hu : HasTimeJetBound a S (fun t ↦ (1 + |t|) ^ p) u) :
      HasTimeJetBound a S (fun t ↦ (1 + |t|) ^ q) u := by
    refine ⟨hu.1, fun n ↦ ?_⟩
    obtain ⟨A, hA, h⟩ := hu.2 n
    exact ⟨A, hA, fun t ht x hx ↦ (h t ht x hx).trans
      (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by simp) hpq) hA)⟩
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  exact ⟨max p q, (raise (le_max_left _ _) hp).add (raise (le_max_right _ _) hq)⟩

private theorem PolynomialJets.sum {ι : Type*} {S : Set E} (s : Finset ι)
    {f : ι → ℝ × E → ℂ} (hf : ∀ k ∈ s, PolynomialJets a S (f k)) :
    PolynomialJets a S (fun z ↦ ∑ k ∈ s, f k z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using PolynomialJets.const (a := a) (S := S) 0
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self ..)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem HasRapidTimeJets.sum {ι : Type*} {S : Set E} (s : Finset ι)
    {f : ι → ℝ × E → ℂ} (hf : ∀ k ∈ s, HasRapidTimeJets a S (f k)) :
    HasRapidTimeJets a S (fun z ↦ ∑ k ∈ s, f k z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using HasRapidTimeJets.zero (a := a) S
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    intro b
    exact (hf k (Finset.mem_insert_self ..) b).add
      (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) b)

private theorem HasRapidTimeJets.growth_mul {S : Set E} {f g : ℝ × E → ℂ}
    (hf : PolynomialJets a S f) (hg : HasRapidTimeJets a S g) :
    HasRapidTimeJets a S (fun z ↦ f z * g z) := by
  simpa only [mul_comm] using hg.mul_growth hf

private theorem time_polynomialJets (S : Set E) :
    PolynomialJets a S (fun z : ℝ × E ↦ (z.1 : ℂ)) := by
  let L : ℝ × E →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ E)
  change PolynomialJets a S L
  refine ⟨1, L.contDiff.contDiffOn, fun n ↦ ?_⟩
  cases n with
  | zero =>
    refine ⟨1, zero_le_one, fun t _ x _ ↦ ?_⟩
    simp only [norm_iteratedFDerivWithin_zero, zpow_one, one_mul]
    change ‖(t : ℂ)‖ ≤ 1 + |t|
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact le_add_of_nonneg_left zero_le_one
  | succ n =>
    refine ⟨‖L‖, norm_nonneg _, fun t ht x _ ↦ ?_⟩
    have hz : (t, x) ∈ slab a E := ⟨ht, mem_univ _⟩
    have hL : EqOn (fderivWithin ℝ L (slab a E)) (fun _ ↦ L) (slab a E) :=
      fun z hz ↦ L.hasFDerivAt.hasFDerivWithinAt.fderivWithin (slab_unique z hz)
    rw [← norm_iteratedFDerivWithin_fderivWithin slab_unique hz,
      iteratedFDerivWithin_congr hL hz n]
    simp only [zpow_one]
    cases n with
    | zero =>
      rw [norm_iteratedFDerivWithin_zero]
      exact le_mul_of_one_le_right (norm_nonneg _) (by simp)
    | succ n =>
      simp only [iteratedFDerivWithin_succ_const, Pi.zero_apply, norm_zero]
      positivity

private theorem radial_velocity_polynomialJets (c : ℕ → ℝ) (ℓ : ℝ) (j : ℕ) (S : Set E) :
    PolynomialJets a S (fun z : ℝ × E ↦ (radialProfileVelocity c ℓ z.1 j : ℂ)) := by
  rcases Nat.even_or_odd j with ⟨k, hk⟩ | ⟨k, hk⟩
  · subst j
    rw [← two_mul]
    by_cases h : 0 < k
    · simp only [radialProfileVelocity_even c ℓ _ h, Complex.ofReal_mul, Complex.ofReal_pow]
      refine (PolynomialJets.const _).mul ?_
      induction k - 1 with
      | zero => simpa only [pow_zero] using PolynomialJets.const (a := a) (S := S) 1
      | succ m ih => simpa only [pow_succ] using ih.mul (time_polynomialJets S)
    · have hk : k = 0 := by omega
      subst k
      simpa only [mul_zero, radialProfileVelocity_eq_zero_of_lt_two c ℓ _ (by decide : 0 < 2),
        Complex.ofReal_zero] using PolynomialJets.const (a := a) (S := S) 0
  · have hh : j = 2 * k + 1 := by omega
    subst j
    simpa only [radialProfileVelocity_odd, Complex.ofReal_zero] using
      PolynomialJets.const (a := a) (S := S) 0

private theorem polynomialJets_cauchy {S : Set E} {R : ℕ → ℝ × E → ℂ}
    (hR : ∀ j, PolynomialJets a S (R j)) (l n : ℕ) :
    PolynomialJets a S (fun z ↦ cauchyPowCoeff (fun j ↦ R j z) l n) := by
  induction l generalizing n with
  | zero =>
    rw [show (fun z ↦ cauchyPowCoeff (fun j ↦ R j z) 0 n) =
      (fun _ ↦ if n = 0 then (1 : ℂ) else 0) from funext fun _ ↦ cauchyPowCoeff_zero _ _]
    exact PolynomialJets.const _
  | succ l ih =>
    simp only [cauchyPowCoeff_succ]
    exact PolynomialJets.sum _ fun j _ ↦ (hR j).mul (ih (n - j))

private theorem rapid_cauchy_difference {S : Set E} {R B : ℕ → ℝ × E → ℂ}
    (hR : ∀ j, PolynomialJets a S (R j)) (hB : ∀ j, PolynomialJets a S (B j))
    (hfast : ∀ j, HasRapidTimeJets a S (fun z ↦ R j z - B j z)) (l n : ℕ) :
    HasRapidTimeJets a S (fun z ↦ cauchyPowCoeff (fun j ↦ R j z) l n -
      cauchyPowCoeff (fun j ↦ B j z) l n) := by
  induction l generalizing n with
  | zero => simpa only [cauchyPowCoeff_zero, sub_self] using HasRapidTimeJets.zero (a := a) S
  | succ l ih =>
    simp only [cauchyPowCoeff_succ, ← Finset.sum_sub_distrib]
    apply HasRapidTimeJets.sum
    intro j _ b
    have h := ((hfast j).mul_growth (polynomialJets_cauchy hR l (n-j)) b).add
      (HasRapidTimeJets.growth_mul (hB j) (ih (n-j)) b)
    apply h.congr
    intro z _
    ring

/-- The scalar heat source has rapid time jets wherever the lower slow heat
potentials have rapid time jets. The Taylor coefficients of the radial
background are arbitrary. -/
theorem hasRapidTimeJets_inwardSlowHeatSource {S : Set E}
    (c : ℕ → ℝ) (ℓ : ℝ) {H : ℕ → ℝ × E → ℂ} (i : ℕ)
    (hH : ∀ j, j + 2 < i → HasRapidTimeJets a S (H j)) :
    HasRapidTimeJets a S (fun z ↦ inwardSlowHeatSource a c ℓ H i z.1 z.2) := by
  let B : ℕ → ℝ × E → ℂ := fun j z ↦ truncateProfile i
    (fun k ↦ (radialProfileVelocity c ℓ z.1 k : ℂ)) j
  let R : ℕ → ℝ × E → ℂ := fun j z ↦ truncateProfile i
    (fun k ↦ inwardScalarSlowVelocity a c ℓ H k z.1 z.2) j
  have hB (j : ℕ) : PolynomialJets a S (B j) := by
    by_cases hj : j < i
    · simpa only [B, truncateProfile, ite_eq_left hj] using radial_velocity_polynomialJets c ℓ j S
    · simpa only [B, truncateProfile, ite_eq_right hj] using PolynomialJets.const (a := a) (S := S) 0
  have hdiff (j : ℕ) : HasRapidTimeJets a S (fun z ↦ R j z - B j z) := by
    by_cases hj : j < i
    · simp only [R, B, truncateProfile, ite_eq_left hj, inwardScalarSlowVelocity, add_sub_cancel_left]
      by_cases h₂ : 2 ≤ j
      · simp only [ite_eq_left h₂]
        exact HasRapidTimeJets.growth_mul (PolynomialJets.const 2) (fun b ↦ (hH (j-2) (by omega) b).timeDeriv)
      · simpa only [ite_eq_right h₂] using HasRapidTimeJets.zero (a := a) S
    · simpa only [R, B, truncateProfile, ite_eq_right hj, sub_self] using
        HasRapidTimeJets.zero (a := a) S
  have hR (j : ℕ) : PolynomialJets a S (R j) := by
    obtain ⟨p, hp⟩ := (hB j).add ⟨0, hdiff j 0⟩
    exact ⟨p, hp.congr fun z _ ↦ add_sub_cancel _ _⟩
  have hlog : HasRapidTimeJets a S
      (fun z ↦ logCoeff (z.1 : ℂ) (fun j ↦ R j z) i -
        logCoeff (z.1 : ℂ) (fun j ↦ B j z) i) := by
    simp only [logCoeff, ← Finset.sum_sub_distrib, ← mul_sub]
    apply HasRapidTimeJets.sum
    intro l _
    exact HasRapidTimeJets.growth_mul (PolynomialJets.const _) (rapid_cauchy_difference
      (fun j ↦ (time_polynomialJets S).mul (hR j))
      (fun j ↦ (time_polynomialJets S).mul (hB j))
      (fun j ↦ by simpa only [mul_sub] using HasRapidTimeJets.growth_mul (time_polynomialJets S) (hdiff j)) l i)
  intro b
  have h := HasRapidTimeJets.mul_growth (fun b ↦ (hlog b).timeDeriv)
    (PolynomialJets.const (2 : ℂ)⁻¹) b
  exact h.congr fun z _ ↦ by simp only [inwardSlowHeatSource, div_eq_mul_inv, R, B]

private theorem rapidProfile_of_timeJets_zeroMode {K : ProfilePoint → ℂ}
    (hK : ContDiffOn ℝ ∞ K (profileDomain a)) (h : HasRapidTimeJets a univ K) :
    RapidProfile a (∅ : Set (ℝ × ℝ)) (zeroMode K hK).representative := by
  apply RapidProfile.congr (f := fun z q ↦ K z * latticeDelta q)
  · refine ⟨fun q ↦ hK.mul contDiffOn_const, fun n j b c ↦ ?_⟩
    obtain ⟨M, hM, hb⟩ := (h (-(b : ℤ))).2 n
    refine ⟨M, fun z hz q ↦ ?_⟩
    by_cases hq : q = 0
    · subst q
      have hw : 0 < (1 + |z.1|) ^ b := pow_pos (time_base_pos _) _
      have hbound := hb z.1 hz.1 z.2 (mem_univ _)
      rw [Prod.eta, ← show profileDomain a = Ici a ×ˢ (univ : Set (ℝ × ℝ)) from rfl] at hbound
      simp only [zpow_neg, zpow_natCast] at hbound
      simpa [latticeDelta, latticeWeight, profileSlowWeight, Metric.infDist_empty] using
        (mul_comm _ _).trans_le ((le_div_iff₀ hw).mp (by simpa only [div_eq_mul_inv] using hbound))
    · simpa only [latticeDelta, ite_eq_right hq, mul_zero, iteratedFDerivWithin_fun_zero,
        norm_zero] using hM
  · intro z hz
    funext q
    exact ((zeroMode K hK).representative_apply ⟨z, hz⟩ q).trans (zeroMode_apply K hK ⟨z, hz⟩ q)

private theorem rapid_chart_zero :
    RapidProfile a (∅ : Set (ℝ × ℝ)) (0 : SlowProfile a).representative :=
  (RapidProfile.zero a ∅).congr fun z hz ↦ funext fun q ↦ by
    rw [show z = (⟨z, hz⟩ : profileDomain a).val from rfl, representative_apply, zero_apply]

private theorem rapid_chart_add {U V : SlowProfile a}
    (hU : RapidProfile a (∅ : Set (ℝ × ℝ)) U.representative)
    (hV : RapidProfile a (∅ : Set (ℝ × ℝ)) V.representative) :
    RapidProfile a (∅ : Set (ℝ × ℝ)) (U + V).representative :=
  (hU.add hV).congr fun z hz ↦ funext fun q ↦ by
    let w : profileDomain a := ⟨z, hz⟩
    change (U + V).representative w q = U.representative w q + V.representative w q
    rw [representative_apply, representative_apply, representative_apply, SlowProfile.add_apply]

private theorem rapid_chart_slow {U : SlowProfile a}
    (hU : RapidProfile a (∅ : Set (ℝ × ℝ)) U.representative) :
    RapidProfile a (∅ : Set (ℝ × ℝ)) (kappaDerivation a U).representative := by
  apply (hU.directional_derivative (1, 0, 0)).congr
  intro z hz
  funext q
  exact ((kappaDerivation a U).representative_apply ⟨z, hz⟩ q).trans
    (directionalDerivation_apply (1, 0, 0) U ⟨z, hz⟩ q)

private theorem rapid_chart_fast (d : ℕ) {U : SlowProfile a}
    (hU : RapidProfile a (∅ : Set (ℝ × ℝ)) U.representative) :
    RapidProfile a (∅ : Set (ℝ × ℝ)) (fastAxialDerivation d U).representative := by
  apply (hU.fast_directional_derivative d 0 1).congr
  intro z hz
  funext q
  let w : profileDomain a := ⟨z, hz⟩
  change (fastAxialDerivation d U).representative w q = _
  rw [representative_apply, fastAxialDerivation, fastDirectionalDerivation_apply]
  change _ = latticeCharDerivativeMultiplier d 0 1 q * U.representative w q
  rw [representative_apply]

private theorem rapid_oscillatory_velocity (P d Λ : ℕ) (F : ℕ → SlowProfile a) (j : ℕ)
    (hF : ∀ k < j, RapidProfile a (∅ : Set (ℝ × ℝ)) (F k).representative) :
    RapidProfile a (∅ : Set (ℝ × ℝ))
      (profileVelocity (inwardProfileOperators a P d Λ) F 0 0 j).representative := by
  simp only [profileVelocity, profilePotential, Pi.zero_apply, zero_add, inwardProfileOperators,
    Derivation.coeFn_coe]
  apply rapid_chart_add
  · split
    · rw [two_mul]
      exact rapid_chart_add (rapid_chart_fast d (hF _ (by omega)))
        (rapid_chart_fast d (hF _ (by omega)))
    · exact rapid_chart_zero
  · split
    · rw [two_mul]
      exact rapid_chart_add (rapid_chart_slow (hF _ (by omega)))
        (rapid_chart_slow (hF _ (by omega)))
    · exact rapid_chart_zero

private theorem rapidTimeJets_chart_coefficient {U : SlowProfile a} (q : WaveLattice)
    (hU : RapidProfile a (∅ : Set (ℝ × ℝ)) U.representative) :
    HasRapidTimeJets a univ (fun z ↦ U.representative z q) := by
  intro b
  refine ⟨hU.1 q, fun n ↦ ?_⟩
  obtain ⟨M, hM⟩ := hU.2 n 0 (-b).toNat 0
  refine ⟨max M 0, le_max_right _ _, fun t ht x _ ↦ ?_⟩
  have hb := hM (t, x) ⟨ht, mem_univ _⟩ q
  simp only [pow_zero, one_mul, profileSlowWeight, mul_one] at hb
  have hw : 0 < (1 + |t|) ^ (-b).toNat := pow_pos (time_base_pos _) _
  have hh := (le_div_iff₀ hw).mpr ((mul_comm _ _).trans_le (hb.trans (le_max_left M (0 : ℝ))))
  rw [div_eq_mul_inv, ← zpow_natCast, ← zpow_neg] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (zpow_le_zpow_right₀ (by simp) (by omega)) (le_max_right _ _))

/-- The oscillatory chart contribution has rapid time jets. All products with
slow and radial velocities cancel unless they contain an oscillatory factor. -/
theorem hasRapidTimeJets_inwardOscillatoryHeatSourceAmbient
    (P d Λ : ℕ) (c : ℕ → ℝ) (ℓ : ℝ) (F : ℕ → SlowProfile a)
    (K : ℕ → ProfilePoint → ℂ) (hK : ∀ j, ContDiffOn ℝ ∞ (K j) (profileDomain a))
    (i : ℕ) (hslow : ∀ j, j + 2 < i → HasRapidTimeJets a univ (K j))
    (hF : ∀ j, j + 1 < i → RapidProfile a (∅ : Set (ℝ × ℝ)) (F j).representative) :
    HasRapidTimeJets a univ (inwardOscillatoryHeatSourceAmbient P d Λ c ℓ F K hK i) := by
  let D := inwardProfileOperators a P d Λ
  let Gb := radialPotentialCoeff a c ℓ
  let H := fun j ↦ zeroMode (K j) (hK j)
  let R := profileVelocity D F H Gb
  let B := profileVelocity D 0 H Gb
  have hB (j : ℕ) (hj : j < i) : HasPolynomialTimeGrowth (B j) := by
    simp only [B, D, profileVelocity, profilePotential, Pi.zero_apply, map_zero, mul_zero,
      ite_self, zero_add, add_zero, inwardProfileOperators, Derivation.coeFn_coe]
    split
    · rename_i h₂
      rw [two_mul]
      have hs := hasPolynomialTimeGrowth_of_rapid
        (rapidProfile_of_timeJets_zeroMode (hK (j - 2)) (hslow (j - 2) (by omega)))
      have h := HasPolynomialTimeGrowth.directionalDerivation
        ((hasPolynomialTimeGrowth_radialPotentialCoeff a c ℓ (j-2)).add hs)
        (1, 0, 0)
      exact h.add h
    · exact hasPolynomialTimeGrowth_of_rapid rapid_chart_zero
  have hdiff (j : ℕ) (hj : j < i) :
      RapidProfile a (∅ : Set (ℝ × ℝ)) (R j - B j).representative := by
    rw [show R j - B j = profileVelocity D F 0 0 j from profileVelocity_sub_slow D F H Gb j]
    exact rapid_oscillatory_velocity P d Λ F j fun k hk ↦ hF k (by omega)
  have hR (j : ℕ) (hj : j < i) : HasPolynomialTimeGrowth (R j) := by
    simpa only [add_sub_cancel] using (hB j hj).add (hasPolynomialTimeGrowth_of_rapid (hdiff j hj))
  have hr := rapid_logCoeff_sub_of_lt R B i
    (by simp [R, profileVelocity]) (by simp [B, profileVelocity]) hR hB hdiff
  rw [logCoeff_eq_truncate _ _ (show R 0 = 0 by simp [R, profileVelocity]),
    logCoeff_eq_truncate _ _ (show B 0 = 0 by simp [B, profileVelocity])] at hr
  intro b
  exact ((rapidTimeJets_chart_coefficient 0 (rapid_chart_slow hr)).mul_growth
    (PolynomialJets.const (2 : ℂ)⁻¹) b).congr fun z _ ↦ by
      simp only [inwardOscillatoryHeatSourceAmbient, div_eq_mul_inv, R, B, H, D, Gb]

private theorem exists_uniform_jet_bound {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S : Set X} (hS : IsCompact S) {f : X → Y} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ S, ‖iteratedFDeriv ℝ n f x‖ ≤ M := by
  obtain ⟨M, hM⟩ := (hS.image ((hf.continuous_iteratedFDeriv (by simp)).norm)).bddAbove
  exact ⟨max M 0, le_max_right _ _, fun x hx ↦
    (hM ⟨x, hx, rfl⟩).trans (le_max_left _ _)⟩

private theorem HasTimeJetBound.comp_space {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S : Set E} {T : Set Y} {W : ℝ → ℝ} {f : ℝ × Y → ℂ} {g : E → Y}
    (hf : HasTimeJetBound a T W f) (hg : ContDiff ℝ ∞ g)
    (hS : IsCompact S) (hmap : MapsTo g S T) (hW : ∀ t ≥ a, 0 ≤ W t) :
    HasTimeJetBound a S W (fun z ↦ f (z.1, g z.2)) := by
  let G := fun z : ℝ × E ↦ (z.1, g z.2)
  have hG : ContDiff ℝ ∞ G := contDiff_fst.prodMk (hg.comp contDiff_snd)
  have hmaps : MapsTo G (slab a E) (slab a Y) := fun z hz ↦ ⟨hz.1, mem_univ _⟩
  refine ⟨hf.1.comp hG.contDiffOn hmaps, fun n ↦ ?_⟩
  choose A hA ha using hf.2
  choose B hB hb using fun i ↦ exists_uniform_jet_bound
    (hS.image (continuous_const.prodMk continuous_id : Continuous (fun x : E ↦ ((0 : ℝ), x)))) hG i
  let C := ∑ i ∈ Finset.range (n+1), A i
  let D := 1 + ∑ i ∈ Finset.range (n+1), B i
  have hC : 0 ≤ C := Finset.sum_nonneg fun j _ ↦ hA j
  have hD : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hB j)
  refine ⟨(n.factorial : ℝ) * C * D^n, by positivity, fun t ht x hx ↦ ?_⟩
  have hz : (t, x) ∈ slab a E := ⟨ht, mem_univ _⟩
  change ‖iteratedFDerivWithin ℝ n (f ∘ G) (slab a E) (t, x)‖ ≤ _
  refine (norm_iteratedFDerivWithin_comp_le hf.1 hG.contDiffOn (by simp)
    slab_unique slab_unique hmaps hz (C := C * W t) (D := D) ?_ ?_).trans_eq (by ring)
  · intro i hi
    exact (ha i t ht (g x) (hmap hx)).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ ↦ hA j) (Finset.mem_range.mpr (by omega))) (hW t ht))
  · intro i hi hin
    rw [iteratedFDerivWithin_eq_iteratedFDeriv slab_unique (hG.contDiffAt.of_le (by simp)) hz]
    have he : (fun z : ℝ × E ↦ G (z + (t, 0))) = (fun z ↦ G z + (t, 0)) := by
      funext z
      simp only [G, Prod.mk_add_mk, Prod.fst_add, Prod.snd_add, add_zero]
    have ht' : iteratedFDeriv ℝ i G (t, x) = iteratedFDeriv ℝ i G (0, x) := by
      calc
        _ = iteratedFDeriv ℝ i G (((0 : ℝ), x) + (t, 0)) := by simp
        _ = iteratedFDeriv ℝ i (fun z ↦ G (z + (t, 0))) (0, x) :=
          (iteratedFDeriv_comp_add_right i (t, 0) _).symm
        _ = _ := by rw [he, iteratedFDeriv_add_const_apply hi]
    rw [ht']
    exact (hb i _ ⟨x, hx, rfl⟩).trans
      ((Finset.single_le_sum (fun j _ ↦ hB j) (Finset.mem_range.mpr (by omega))).trans
        ((le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ hD (by omega))))

private theorem spatial_factor_polynomialJets {S : Set E} (hS : IsCompact S)
    {g : E → ℂ} (hg : ContDiff ℝ ∞ g) :
    PolynomialJets a S (fun z : ℝ × E ↦ g z.2) := by
  let L := ContinuousLinearMap.snd ℝ ℝ E
  refine ⟨0, (hg.comp L.contDiff).contDiffOn, fun n ↦ ?_⟩
  obtain ⟨M, hM, hb⟩ := exists_uniform_jet_bound hS hg n
  refine ⟨M * ‖L‖ ^ n, by positivity, fun t ht x hx ↦ ?_⟩
  have hz : (t, x) ∈ slab a E := ⟨ht, mem_univ _⟩
  change ‖iteratedFDerivWithin ℝ n (g ∘ L) (slab a E) (t, x)‖ ≤ _
  rw [iteratedFDerivWithin_eq_iteratedFDeriv slab_unique
    ((hg.comp L.contDiff).contDiffAt.of_le (by simp)) hz, L.iteratedFDeriv_comp_right hg _ (by simp)]
  simp only [zpow_zero, mul_one]
  exact ((iteratedFDeriv ℝ n g x).norm_compContinuousLinearMap_le (fun _ ↦ L)).trans
    (by simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      mul_le_mul_of_nonneg_right (hb x hx) (pow_nonneg (norm_nonneg L) n))

/-- Smooth spatial projections and tapers preserve the rapid joint time jets
on compact spatial sets. -/
theorem HasRapidTimeJets.taper_comp_space {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S : Set E} {T : Set Y} {f : ℝ × Y → ℂ} {g : E → Y} {χ : E → ℂ}
    (hf : HasRapidTimeJets a T f) (hg : ContDiff ℝ ∞ g) (hχ : ContDiff ℝ ∞ χ)
    (hS : IsCompact S) (hmap : MapsTo g S T) :
    HasRapidTimeJets a S (fun z ↦ χ z.2 * f (z.1, g z.2)) :=
  HasRapidTimeJets.growth_mul (spatial_factor_polynomialJets hS hχ)
    (fun b ↦ (hf b).comp_space hg hS hmap fun t _ ↦ (zpow_pos (time_base_pos t) _).le)

private theorem norm_slice_jet_le {f : ℝ × E → ℂ}
    (hf : ContDiffOn ℝ ∞ f (slab a E)) (n : ℕ) {t : ℝ} (ht : a ≤ t) (x : E) :
    ‖iteratedFDeriv ℝ n (fun y ↦ f (t, y)) x‖ ≤
      ‖iteratedFDerivWithin ℝ n f (slab a E) (t, x)‖ := by
  let L := ContinuousLinearMap.inr ℝ ℝ E
  let T := fun z : ℝ × E ↦ z + (t, 0)
  let s := T ⁻¹' slab a E
  have hs : s = slab (a-t) E := by
    ext z
    simp only [s, T, slab, mem_preimage, mem_prod, mem_Ici, mem_univ, and_true, Prod.fst_add]
    exact sub_le_iff_le_add.symm
  have hsu : UniqueDiffOn ℝ s := hs ▸ slab_unique
  have hx : L x ∈ s := by rw [hs]; exact ⟨sub_nonpos.mpr ht, mem_univ _⟩
  have hpre : L ⁻¹' s = univ := Set.eq_univ_of_forall fun y ↦ by
    change L y ∈ s
    rw [hs]
    exact ⟨sub_nonpos.mpr ht, mem_univ _⟩
  have hcomp : ContDiffOn ℝ ∞ (f ∘ T) s :=
    hf.comp (contDiff_id.add contDiff_const).contDiffOn (fun _ ↦ id)
  rw [show (fun y ↦ f (t, y)) = (f ∘ T) ∘ L by
    funext y; simp [T, L, Function.comp_def]]
  rw [← iteratedFDerivWithin_univ, ← hpre,
    L.iteratedFDerivWithin_comp_right hcomp hsu (hpre.symm ▸ uniqueDiffOn_univ) hx (by simp)]
  have he : iteratedFDerivWithin ℝ n (f ∘ T) s (L x) =
      iteratedFDerivWithin ℝ n f (slab a E) (t, x) := by
    have hshift : ((t, 0) : ℝ × E) +ᵥ s = slab a E := by
      rw [← Set.image_vadd]
      simp only [vadd_eq_add, add_comm ((t, 0) : ℝ × E)]
      change T '' s = slab a E
      exact image_preimage_eq _ (fun z ↦ ⟨z - (t, 0), sub_add_cancel _ _⟩)
    simp only [T, Function.comp_def, iteratedFDerivWithin_comp_add_right, hshift, L,
      ContinuousLinearMap.inr_apply, Prod.mk_add_mk, zero_add, add_zero]
  rw [he]
  exact ((iteratedFDerivWithin ℝ n f (slab a E) (t, x)).norm_compContinuousLinearMap_le
    (fun _ ↦ L)).trans (by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ..)))

/-- Rapid complex joint jets on the unit sphere give the scaled heat-source
decay for any real continuous linear component and any positive time scale. -/
theorem HasRapidTimeJets.hasScaledSphereSourceDecay {f : ℝ × Space → ℂ}
    (hf : HasRapidTimeJets a (Metric.sphere 0 1) f) {J s : ℝ} (hJ : 0 < J)
    (ha : 0 ≤ a) (hs : 0 < s) (L : ℂ →L[ℝ] ℝ) :
    HasScaledSphereSourceDecay J a s (fun t x ↦ L (f (t,x))) := by
  intro w j
  let D := max (1 : ℝ) s⁻¹
  have hD : 1 ≤ D := le_max_left _ _
  obtain ⟨hfs, hb⟩ := hf (-(j : ℤ))
  choose A _hA hAb using hb
  obtain ⟨P, hP, hword⟩ := exists_bound_scaledSphereWord_of_iteratedFDeriv
    (fun n ↦ ‖L‖ * A n) w.length
  let M := (J⁻¹)^w.length * P
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  refine ⟨M * D^j, by positivity, fun t ht y ↦ ?_⟩
  have ht0 := ha.trans ht
  have hfₜ : ContDiff ℝ ∞ (fun x ↦ f (t,x)) :=
    hfs.comp_contDiff (contDiff_const.prodMk contDiff_id) fun x ↦ ⟨ht, mem_univ _⟩
  let F := fun x ↦ L (f (t,x))
  have hF : ContDiff ℝ ∞ F := L.contDiff.comp hfₜ
  let W := (1+t)^j
  have hW : 0 < W := pow_pos (by positivity) _
  have hjet (n : ℕ) (_ : n ≤ w.length) (z : UnitSphere) :
      ‖iteratedFDeriv ℝ n (fun x ↦ W * F x) (z : Space)‖ ≤
        (‖L‖ * A n) * ((1 / (1 : ℝ))⁻¹)^n := by
    rw [← show (fun x ↦ W • F x) = (fun x ↦ W * F x) from rfl,
      iteratedFDeriv_const_smul_apply' (hF.contDiffAt.of_le (by simp)), norm_smul,
      Real.norm_of_nonneg hW.le, div_self one_ne_zero, inv_one, one_pow, mul_one]
    have h := (L.norm_iteratedFDeriv_comp_left (x := (z : Space)) hfₜ.contDiffAt
      (n := n) (by simp)).trans (mul_le_mul_of_nonneg_left ((norm_slice_jet_le hfs n ht _).trans
        (hAb n t ht z z.property)) (norm_nonneg _))
    simp only [zpow_neg, zpow_natCast, abs_of_nonneg (ha.trans ht)] at h
    calc
      _ ≤ W * (‖L‖ * (A n * W⁻¹)) := mul_le_mul_of_nonneg_left h hW.le
      _ = _ := by
        rw [show W * (‖L‖ * (A n * W⁻¹)) = (W * W⁻¹) * (‖L‖ * A n) by ring,
          mul_inv_cancel₀ hW.ne', one_mul]
  have hnormalized := hword (J := 1) (d := 1) le_rfl le_rfl (contDiff_const.mul hF) hjet w le_rfl y
  rw [scaledSphereWord_const_mul, abs_mul, abs_of_nonneg hW.le] at hnormalized
  have hscale : scaledSphereWord 1 w (fun z ↦ F (z : Space)) y =
      J ^ w.length * scaledSphereWord J w (fun z ↦ F (z : Space)) y := by
    rw [scaledSphereWord_restrict 1 w hF, scaledSphereWord_restrict J w hF,
      scaledAngularWord_one_eq_mul hJ w hF]
  rw [hscale, abs_mul, abs_of_nonneg (pow_nonneg hJ.le _)] at hnormalized
  have hvalue : |scaledSphereWord J w (fun z ↦ F (z : Space)) y| ≤ M * W⁻¹ := by
    have h : |scaledSphereWord J w (fun z ↦ F (z : Space)) y| ≤ P / (W * J^w.length) := by
      apply (le_div_iff₀ (mul_pos hW (pow_pos hJ _))).mpr
      rw [mul_comm, mul_assoc]
      exact hnormalized
    simpa only [div_eq_mul_inv, mul_inv, ← inv_pow, M, mul_comm, mul_left_comm, mul_assoc] using h
  have htime : 1 + t / s ≤ D * (1 + t) := by
    rw [div_eq_mul_inv, mul_add, mul_one, mul_comm D t]
    exact add_le_add hD (mul_le_mul_of_nonneg_left (le_max_right _ _) (ha.trans ht))
  have hspos : 0 < 1 + t / s := by positivity
  have hweight : ((1+t)^j)⁻¹ ≤ D^j * ((1+t/s)^j)⁻¹ := by
    rw [← div_eq_mul_inv, ← one_div]
    apply (div_le_div_iff₀ (pow_pos (by positivity) _) (pow_pos hspos _)).mpr
    rw [one_mul, ← mul_pow]
    exact pow_le_pow_left₀ hspos.le htime _
  exact hvalue.trans ((mul_le_mul_of_nonneg_left hweight hM).trans_eq (mul_assoc _ _ _).symm)

/-- Both real components of the finite patched ambient source satisfy the heat
inverse's source-decay hypotheses. The input estimates concern only the lower
slow potentials and the lower oscillatory profile coefficients. -/
theorem hasScaledSphereSourceDecay_globalInwardHeatSourceAmbient
    {ι : Type*} [Fintype ι] {J s : ℝ} (hJ : 0 < J) (ha : 0 ≤ a) (hs : 0 < s)
    (P d Λ : ℕ) (c : ℕ → ℝ) (ℓ : ℝ) (H : ℕ → ℝ × Space → ℂ)
    (F : ι → ℕ → SlowProfile a) (K : ι → ℕ → ProfilePoint → ℂ)
    (hK : ∀ k j, ContDiffOn ℝ ∞ (K k j) (profileDomain a))
    (project : ι → Space → ℝ × ℝ) (taper : ι → Space → ℝ)
    (hproject : ∀ k, ContDiff ℝ ∞ (project k)) (htaper : ∀ k, ContDiff ℝ ∞ (taper k))
    (i : ℕ) (hH : ∀ j, j + 2 < i → HasRapidTimeJets a (Metric.sphere 0 1) (H j))
    (hslow : ∀ k j, j + 2 < i → HasRapidTimeJets a univ (K k j))
    (hF : ∀ k j, j + 1 < i → RapidProfile a (∅ : Set (ℝ × ℝ)) (F k j).representative) :
    let G := globalInwardHeatSourceAmbient P d Λ c ℓ H F K hK project taper i
    HasScaledSphereSourceDecay J a s (fun t x ↦ (G (t,x)).re) ∧
      HasScaledSphereSourceDecay J a s (fun t x ↦ (G (t,x)).im) := by
  have hpacket (k : ι) : HasRapidTimeJets a (Metric.sphere (0 : Space) 1) (fun z ↦
      (taper k z.2 : ℂ) *
        inwardOscillatoryHeatSourceAmbient P d Λ c ℓ (F k) (K k) (hK k) i
          (z.1, project k z.2)) :=
    (hasRapidTimeJets_inwardOscillatoryHeatSourceAmbient P d Λ c ℓ (F k) (K k) (hK k) i
      (hslow k) (hF k)).taper_comp_space (hproject k) (Complex.ofRealCLM.contDiff.comp (htaper k))
      (isCompact_sphere _ _) (fun _ _ ↦ mem_univ _)
  have hG : HasRapidTimeJets a (Metric.sphere 0 1)
      (globalInwardHeatSourceAmbient P d Λ c ℓ H F K hK project taper i) :=
    fun b ↦ (hasRapidTimeJets_inwardSlowHeatSource c ℓ i hH b).add
      (HasRapidTimeJets.sum Finset.univ (fun k _ ↦ hpacket k) b)
  exact ⟨hG.hasScaledSphereSourceDecay hJ ha hs Complex.reCLM,
    hG.hasScaledSphereSourceDecay hJ ha hs Complex.imCLM⟩

open Filter
open scoped Topology

private noncomputable def planarEquiv : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (PiLp.continuousLinearEquiv 2 ℝ _).symm

private theorem planarEquiv_apply (x : ℝ × ℝ) :
    planarEquiv x = !₂[x.1, x.2] := by
  ext i
  fin_cases i <;> rfl

/-- The actual compact planar cutoff and chart lift preserve rapid time jets
of the ambient slow potential measured along the unit sphere. -/
theorem HasRapidTimeJets.inwardChartSlowPotential {J B C : ℝ}
    {H : ℝ × Space → ℂ} (hH : HasRapidTimeJets a (Metric.sphere 0 1) H)
    (p : UnitSphere) (hB : 0 < B) (hBC : B < C) (hCJ : C < J) :
    HasRapidTimeJets a univ (NLW.inwardChartSlowPotential p J hB hBC H) := by
  have hC : 0 < C := hB.trans hBC
  have hJ : 0 < J := hC.trans hCJ
  let C' := (C + J) / 2
  have hCC' : C < C' := by dsimp only [C']; linarith
  have hC'J : C' < J := by dsimp only [C']; linarith
  let b := inwardPlanarBump hC hCC'
  let S := planarEquiv ⁻¹' Metric.closedBall 0 C
  have hS : IsCompact S := planarEquiv.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)
  let g := fun x : ℝ × ℝ ↦ b (planarEquiv x) • (J⁻¹ • frameChart p J x)
  have hg : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ frameChartDisk J
    · exact (b.contDiff.comp planarEquiv.contDiff).contDiffAt.smul
        ((contDiffAt_frameChart p hx).const_smul _)
    · have hx' : C' < ‖planarEquiv x‖ := by
        apply hC'J.trans_le
        rw [planarEquiv_apply]
        exact le_of_not_gt hx
      have hloc : g =ᶠ[𝓝 x] (fun _ ↦ (0 : Space)) := by
        filter_upwards [(isOpen_lt continuous_const planarEquiv.continuous.norm).mem_nhds hx'] with y hy
        have hyb : b (planarEquiv y) = 0 := b.zero_of_le_dist (by
          rw [dist_zero_right]; exact (show C' < ‖planarEquiv y‖ from hy).le)
        simp only [g, hyb, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hloc
  have hg_eq (x : ℝ × ℝ) (hx : ‖planarEquiv x‖ ≤ C) : g x = J⁻¹ • frameChart p J x := by
    have hbx : b (planarEquiv x) = 1 :=
      b.one_of_mem_closedBall (Metric.mem_closedBall.mpr (by rwa [dist_zero_right]))
    simp only [g, hbx, one_smul]
  have hmap : MapsTo g S (Metric.sphere 0 1) := by
    intro x hx
    have hxC : ‖planarEquiv x‖ ≤ C := by simpa only [S, mem_preimage, Metric.mem_closedBall,
      dist_zero_right] using hx
    rw [hg_eq x hxC, mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hJ.le),
      norm_frameChart p (by rw [← planarEquiv_apply]; exact hxC.trans hCJ.le),
      inv_mul_cancel₀ hJ.ne']
  let χ := fun x : ℝ × ℝ ↦ (inwardPlanarBump hB hBC (planarEquiv x) : ℂ)
  have hχ : ContDiff ℝ ∞ χ :=
    Complex.ofRealCLM.contDiff.comp ((inwardPlanarBump hB hBC).contDiff.comp planarEquiv.contDiff)
  have hlocal := hH.taper_comp_space hg hχ hS hmap
  have hEq : (fun z : ProfilePoint ↦ χ z.2 * H (z.1, g z.2)) =
      NLW.inwardChartSlowPotential p J hB hBC H := by
    funext z
    by_cases hz : ‖planarEquiv z.2‖ ≤ C
    · simp only [χ, hg_eq _ hz, planarEquiv_apply, NLW.inwardChartSlowPotential]
    · have hzχ : inwardPlanarBump hB hBC (planarEquiv z.2) = 0 :=
        (inwardPlanarBump hB hBC).zero_of_le_dist (by rw [dist_zero_right]; exact (lt_of_not_ge hz).le)
      simp only [χ, NLW.inwardChartSlowPotential, ← planarEquiv_apply, hzχ, Complex.ofReal_zero, zero_mul]
  rw [hEq] at hlocal
  intro e
  refine ⟨(hlocal e).1, fun n ↦ ?_⟩
  obtain ⟨M, hM, hbd⟩ := (hlocal e).2 n
  refine ⟨M, hM, fun t ht x _ ↦ ?_⟩
  by_cases hx : x ∈ S
  · exact hbd t ht x hx
  · have hx' : C < ‖planarEquiv x‖ := lt_of_not_ge (by
      simpa only [S, mem_preimage, Metric.mem_closedBall, dist_zero_right] using hx)
    let U := NLW.inwardChartSlowPotential p J hB hBC H
    have hvanish (z : ProfilePoint) (hz : C < ‖planarEquiv z.2‖) : U z = 0 := by
      have hzχ : inwardPlanarBump hB hBC (planarEquiv z.2) = 0 :=
        (inwardPlanarBump hB hBC).zero_of_le_dist (by rw [dist_zero_right]; exact hz.le)
      simp only [U, NLW.inwardChartSlowPotential, ← planarEquiv_apply, hzχ, Complex.ofReal_zero, zero_mul]
    have hnear : U =ᶠ[𝓝[profileDomain a] (t,x)] (fun _ ↦ (0 : ℂ)) :=
      eventually_of_mem (mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_const (planarEquiv.continuous.comp continuous_snd).norm).mem_nhds hx'))
        hvanish
    change ‖iteratedFDerivWithin ℝ n U (profileDomain a) (t,x)‖ ≤ _
    rw [hnear.iteratedFDerivWithin_eq (hvanish (t,x) hx') n]
    cases n with
    | zero => simp only [norm_iteratedFDerivWithin_zero, norm_zero]; positivity
    | succ n => simp only [iteratedFDerivWithin_succ_const, Pi.zero_apply, norm_zero]; positivity

/-- The inward packet source has a jointly smooth ambient realization whose
real and imaginary parts satisfy the scaled heat-source decay. The planar slow
inputs are the actual cut-off pullbacks of the ambient potentials. -/
theorem exists_contDiff_hasScaledSphereSourceDecay_inwardPacketHeatSource
    {ι : Type*} [Fintype ι] {J s r R B C : ℝ}
    (ha : 0 ≤ a) (hs : 0 < s) (P d Λ : ℕ) (c : ℕ → ℝ) (ℓ : ℝ)
    (H : ℕ → ℝ × Space → ℂ)
    (hH : ∀ j, ContDiffOn ℝ ∞ (H j) (Ici a ×ˢ (univ : Set Space)))
    (F : ι → ℕ → SlowProfile a) (p : ι → UnitSphere)
    (hr : 0 < r) (hrR : r < R) (hB : 0 < B) (hBC : B < C) (hCJ : C < J)
    (i : ℕ) (hslow : ∀ j, j + 2 < i → HasRapidTimeJets a (Metric.sphere 0 1) (H j))
    (hF : ∀ k j, j + 1 < i → RapidProfile a (∅ : Set (ℝ × ℝ)) (F k j).representative) :
    ∃ f : ℝ → Space → ℂ, ContDiff ℝ ∞ (uncurry f) ∧
      (∀ (t : Ici a) (y : UnitSphere),
        f t y = inwardPacketHeatSource P d Λ c ℓ H hH F p hr hrR hB hBC hCJ i t y) ∧
      HasScaledSphereSourceDecay J a s (fun t x ↦ (f t x).re) ∧
      HasScaledSphereSourceDecay J a s (fun t x ↦ (f t x).im) := by
  let K := fun k j ↦ inwardChartSlowPotential (p k) J hB hBC (H j)
  let hK := fun k j ↦ contDiffOn_inwardChartSlowPotential (p k) hB hBC hCJ (hH j)
  let project := fun k (x : Space) ↦ frameProjection (p k) (J • x)
  let taper := fun k (x : Space) ↦ radialCutoff hr hrR (x - (p k : Space))
  let G := globalInwardHeatSourceAmbient P d Λ c ℓ H F K hK project taper i
  have hproject (k : ι) : ContDiff ℝ ∞ (project k) :=
    (frameProjectionCLM (p k)).contDiff.comp (contDiff_id.const_smul J)
  have htaper (k : ι) : ContDiff ℝ ∞ (taper k) :=
    (contDiff_radialCutoff hr hrR).comp (contDiff_id.sub contDiff_const)
  have hG : ContDiffOn ℝ ∞ G (slab a Space) :=
    contDiffOn_globalInwardHeatSourceAmbient P d Λ c ℓ hH F K hK hproject htaper i
  have hJ := (hB.trans hBC).trans hCJ
  obtain ⟨hre, him⟩ := hasScaledSphereSourceDecay_globalInwardHeatSourceAmbient hJ ha hs
    P d Λ c ℓ H F K hK project taper hproject htaper i hslow
    (fun k j hj ↦ (hslow j hj).inwardChartSlowPotential (p k) hB hBC hCJ) hF
  obtain ⟨g, hg, hEq⟩ := exists_contDiff_eqOn_timeSlab_unitSphere hG
  have hsource (t : Ici a) (y : UnitSphere) :
      G (t, y) = inwardPacketHeatSource P d Λ c ℓ H hH F p hr hrR hB hBC hCJ i t y := by
    unfold G
    rw [globalInwardHeatSourceAmbient_apply, inwardPacketHeatSource, globalInwardHeatSource,
      globalInwardHeatSource, inward_slow_heat_source_comp_chart a c ℓ H (fun z : UnitSphere ↦
        (z : Space))]
    rfl
  refine ⟨curry g, by simpa only [uncurry_curry] using hg, fun t y ↦ (hEq t y).trans (hsource t y),
    ?_, ?_⟩
  · intro w n
    obtain ⟨M, hM, hb⟩ := hre w n
    refine ⟨M, hM, fun t ht y ↦ ?_⟩
    rw [show (fun z : UnitSphere ↦ (curry g t (z : Space)).re) =
      (fun z : UnitSphere ↦ (G (t, (z : Space))).re) from
        funext fun z ↦ congrArg Complex.re (hEq ⟨t, ht⟩ z)]
    exact hb t ht y
  · intro w n
    obtain ⟨M, hM, hb⟩ := him w n
    refine ⟨M, hM, fun t ht y ↦ ?_⟩
    rw [show (fun z : UnitSphere ↦ (curry g t (z : Space)).im) =
      (fun z : UnitSphere ↦ (G (t, (z : Space))).im) from
        funext fun z ↦ congrArg Complex.im (hEq ⟨t, ht⟩ z)]
    exact hb t ht y

end NLW
