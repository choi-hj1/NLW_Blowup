module

public import NLW.Oscillator.TrialActualLowerJets
public import NLW.Oscillator.TrialBallProjection

import all NLW.Oscillator.TrialActualLowerJets
import all NLW.Oscillator.TrialResidualJetBudget
import all NLW.Scalar.TrialBallReflection
import Mathlib.Algebra.Order.ToIntervalMod

/-! # Global periodic jets of trial sources

Translations preserve the joint Fréchet jet. On a spatial ball the remaining
extension acts only in the spatial variable.
-/

public section

open Function Set Filter Metric Finset
open scoped ContDiff Topology

namespace NLW

section Periods

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem Periodic.iteratedFDeriv_translation {f : E → F} {a : E}
    (h : Periodic f a) (j : ℕ) : Periodic (iteratedFDeriv ℝ j f) a := by
  intro x
  rw [← iteratedFDeriv_comp_add_right, show (fun y => f (y + a)) = f from funext h]

private theorem Periodic.contDiffAt_translation {f : E → F} {a x : E} {m : ℕ}
    (h : Periodic f a) (hx : ContDiffAt ℝ m f x) : ContDiffAt ℝ m f (x + a) := by
  have he : (fun y : E => f (y + -a)) = f := funext h.neg
  have hx' : ContDiffAt ℝ m f ((x + a) + -a) := by simpa using hx
  have hc := hx'.comp (x + a) (f := fun y : E => y + -a)
    (contDiffAt_id.add contDiffAt_const)
  change ContDiffAt ℝ m (fun y => f (y + -a)) (x + a) at hc
  rwa [he] at hc

/-- A positive period has a representative in its closed interval, with
the original point obtained by an integer translation. -/
theorem exists_trial_period_representative {T : ℝ} (hT : 0 < T) (t : ℝ) :
    ∃ θ ∈ Icc 0 T, ∃ k : ℤ, θ + k • T = t :=
  ⟨toIcoMod hT 0 t, Ico_subset_Icc_self (toIcoMod_mem_Ico' hT t),
    toIcoDiv hT 0 t, toIcoMod_add_toIcoDiv_zsmul hT 0 t⟩

/-- Separate translations by the two coordinate periods reduce the slow
angles to one closed rectangle. -/
theorem exists_trial_two_period_representatives {L₁ L₂ : ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂)
    (a : ℝ × ℝ) :
    ∃ b ∈ Icc 0 L₁ ×ˢ Icc 0 L₂, ∃ k l : ℤ,
      b + k • (L₁, 0) + l • (0, L₂) = a := by
  obtain ⟨b₁, hb₁, k, hk⟩ := exists_trial_period_representative h₁ a.1
  obtain ⟨b₂, hb₂, l, hl⟩ := exists_trial_period_representative h₂ a.2
  exact ⟨(b₁, b₂), ⟨hb₁, hb₂⟩, k, l, Prod.ext (by simpa using hk) (by simpa using hl)⟩

/-- Compact bounds for a joint jet extend by integer slow and angle
translations. The slow representatives use two prescribed generators. -/
theorem exists_trialMixedJets_of_period_cell
    {F : E → ℝ → ℝ} {periods : Set E} {K : Set E} {a b : E} {T : ℝ} {m : ℕ}
    (hK : IsCompact K) (ha : a ∈ periods) (hb : b ∈ periods)
    (hcover : ∀ x, ∃ y ∈ K, ∃ k l : ℤ, y + k • a + l • b = x)
    (hT : 0 < T)
    (hslow : ∀ u ∈ periods, Periodic F u) (hangle : ∀ x, Periodic (F x) T)
    (hreg : ∀ x ∈ K, ∀ t ∈ Icc 0 T, ContDiffAt ℝ m (uncurry F) (x, t)) :
    ∃ B ≥ 0, TrialMixedJets periods T m 0 F B := by
  let G := uncurry F
  have hsp (u : E) (hu : u ∈ periods) : Periodic G (u, 0) := fun z => by
    simpa only [G, uncurry, Prod.fst_add, Prod.snd_add, add_zero] using congrFun (hslow u hu z.1) z.2
  have hap : Periodic G (0, T) := fun z => by
    simpa only [G, uncurry, Prod.fst_add, Prod.snd_add, add_zero] using hangle z.1 z.2
  have hglobal : ContDiff ℝ m G := contDiff_iff_contDiffAt.mpr fun z => by
    obtain ⟨x, hx, k, l, hkl⟩ := hcover z.1
    obtain ⟨t, ht, j, hj⟩ := exists_trial_period_representative hT z.2
    have he : (x, t) + k • (a, (0 : ℝ)) + l • (b, (0 : ℝ)) + j • ((0 : E), T) = z :=
      Prod.ext (by simpa using hkl) (by simpa using hj)
    rw [← he]
    exact (Periodic.contDiffAt_translation (hap.zsmul j)
      (Periodic.contDiffAt_translation ((hsp b hb).zsmul l)
        (Periodic.contDiffAt_translation ((hsp a ha).zsmul k) (hreg x hx t ht))))
  have hbounded (j : Fin (m + 1)) :
      ∃ C ≥ (0 : ℝ), ∀ z ∈ K ×ˢ Icc 0 T, ‖iteratedFDeriv ℝ j.val G z‖ ≤ C := by
    have hc : Continuous (fun z => ‖iteratedFDeriv ℝ j.val G z‖) :=
      (hglobal.continuous_iteratedFDeriv (by exact_mod_cast Nat.le_of_lt_succ j.isLt)).norm
    obtain ⟨C, hC⟩ := ((hK.prod isCompact_Icc).image hc).bddAbove
    exact ⟨max C 0, le_max_right _ _, fun z hz => (hC ⟨z, hz, rfl⟩).trans (le_max_left _ _)⟩
  choose C hC hbound using hbounded
  refine ⟨∑ j, C j, sum_nonneg (fun j _ => hC j),
    (TrialJointJets.to_mixedJets ⟨hglobal, hangle, hslow, ?_⟩)⟩
  intro x t ht j hj
  obtain ⟨y, hy, k, l, hkl⟩ := hcover x
  have he : (y, t) + k • (a, (0 : ℝ)) + l • (b, (0 : ℝ)) = (x, t) :=
    Prod.ext (by simpa using hkl) (by simp)
  change ‖iteratedFDeriv ℝ j G (x, t)‖ ≤ _
  rw [← he, Periodic.iteratedFDeriv_translation ((hsp b hb).zsmul l) j _,
    Periodic.iteratedFDeriv_translation ((hsp a ha).zsmul k) j _]
  exact (hbound ⟨j, by omega⟩ (y, t) ⟨hy, ht⟩).trans
    (single_le_sum (fun i _ => hC i) (mem_univ _))

end Periods

section Centered

local notation "ST" => ℝ × Space
local notation "rateOf" => (fun i : Fin 4 => Prod.fst (spacetimeBasisDirection i))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def parameterWord (L : ST →L[ℝ] E) (δ : ℝ) (q : ℕ) :
    List (Fin 4) → (E → ℝ) → E → ℝ
  | [], u => u
  | i :: I, u => trialDegreeField δ (rateOf i) (fun _ => L (spacetimeBasisDirection i)) q
      (parameterWord L δ q I u)

private theorem contDiff_parameterWord (L : ST →L[ℝ] E) (δ : ℝ) (q : ℕ)
    (I : List (Fin 4)) {m : ℕ} {u : E → ℝ}
    (hu : ContDiff ℝ (↑(m + I.length) : ℕ∞ω) u) :
    ContDiff ℝ m (parameterWord L δ q I u) := by
  induction I generalizing m with
  | nil => simpa only [List.length_nil, add_zero, parameterWord] using hu
  | cons i I ih =>
    have h := ih (m := m + 1) (by
      simpa only [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm m I.length 1] using hu)
    have hD : ContDiff ℝ m (fderiv ℝ (parameterWord L δ q I u)) :=
      h.fderiv_right (by exact_mod_cast (le_rfl : m + 1 ≤ m + 1))
    exact (hD.clm_apply contDiff_const).sub (contDiff_const.mul
      (h.of_le (by exact_mod_cast Nat.le_succ m)))

private theorem parameterWord_comp (L : ST →L[ℝ] E) (c : E) (δ : ℝ) (q : ℕ)
    (I : List (Fin 4)) {u : E → ℝ} (hu : ContDiff ℝ (↑I.length : ℕ∞ω) u) :
    graphTrialDegreeWord δ q I (fun z => u (L z + c)) =
      fun z => parameterWord L δ q I u (L z + c) := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    have hle : (↑I.length : ℕ∞ω) ≤ ↑(i :: I).length := by
      exact_mod_cast Nat.le_succ I.length
    have hd : Differentiable ℝ (parameterWord L δ q I u) :=
      (contDiff_parameterWord L δ q I (m := 1) (by
        simpa only [List.length_cons, Nat.add_comm] using hu)).differentiable (by simp)
    simp only [graphTrialDegreeWord, ih (hu.of_le hle), parameterWord]
    funext z
    have hL : HasFDerivAt (fun w : ST => L w + c) L z := L.hasFDerivAt.add_const c
    have hD := ((hd (L z + c)).hasFDerivAt.comp z hL).fderiv
    unfold trialDegreeField acousticFieldDeriv trialChartDirection
    rw [show fderiv ℝ (fun z => parameterWord L δ q I u (L z + c)) z = _ from hD]
    rfl

local notation "First" => ST × (ℝ × (Fin 4 → ℝ))
local notation "Second" => First × (Fin 4 → Fin 4 → ℝ)
local notation "Third" => Second × (Fin 4 → Fin 4 → Fin 4 → ℝ)
local notation "Value" => (ℝ × (Fin 4 → ℝ)) × (Fin 4 → Fin 4 → ℝ) × (Fin 4 → Fin 4 → Fin 4 → ℝ)

private noncomputable def parameterValue (L : ST →L[ℝ] E) (δ : ℝ) (q : ℕ)
    (u : E → ℝ) (x : E) : Value :=
  ((u x, fun i => parameterWord L δ q [i] u x),
    (fun i j => parameterWord L δ q [i, j] u x),
    fun i j k => parameterWord L δ q [i, j, k] u x)

private theorem contDiff_parameterValue (L : ST →L[ℝ] E) (δ : ℝ) (q : ℕ)
    {m : ℕ} {u : E → ℝ} (hu : ContDiff ℝ (↑(m + 3) : ℕ∞ω) u) :
    ContDiff ℝ m (parameterValue L δ q u) := by
  have h (I : List (Fin 4)) (hI : I.length ≤ 3) :
      ContDiff ℝ m (parameterWord L δ q I u) :=
    contDiff_parameterWord L δ q I (hu.of_le (by exact_mod_cast Nat.add_le_add_left hI m))
  exact ((h [] (by decide)).prodMk (contDiff_pi.mpr fun i => h [i] (by simp))).prodMk
    ((contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => h [i, j] (by simp)).prodMk
      (contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => contDiff_pi.mpr fun k =>
        h [i, j, k] (by simp)))

private noncomputable def parameterState (z : ST) (a : Value) : Third :=
  (((z, a.1), a.2.1), a.2.2)

private noncomputable def parameterPath (L : ST →L[ℝ] E) (δ : ℝ) (N : ℕ)
    (u : ℕ → E → ℝ) (z : ST) (x : E) (H : ℝ) : Third :=
  parameterState z (∑ j : Fin (N + 1), H ^ (j : ℕ) • parameterValue L δ j (u j) x)

private theorem parameterPath_eq (L : ST →L[ℝ] E) (δ : ℝ) (N : ℕ) (c : E)
    {u : ℕ → E → ℝ} (hu : ∀ j ≤ N, ContDiff ℝ 3 (u j)) (z : ST) (H : ℝ) :
    graphTrialActualThirdState δ (trialGraphPolynomial N (fun j s => u j (L s + c))) (z, H) =
      parameterPath L δ N u z (L z + c) H := by
  let v : ℕ → ST → ℝ := fun j s => u j (L s + c)
  have hv : ∀ j ≤ N, ContDiffAt ℝ 3 (v j) z := fun j hj =>
    ((hu j hj).comp (L.contDiff.add contDiff_const)).contDiffAt
  rw [show (fun j s => u j (L s + c)) = v from rfl,
    graphTrialActualThirdState_polynomial H hv]
  congr 1
  apply sum_congr rfl
  intro j _
  congr 1
  have hw (I : List (Fin 4)) (hI : I.length ≤ 3) :=
    congrFun (parameterWord_comp L c δ j.val I
      ((hu j (by omega)).of_le (by exact_mod_cast hI))) z
  refine Prod.ext (Prod.ext rfl ?_) (Prod.ext ?_ ?_)
  · funext i
    exact hw [i] (by simp)
  · funext i k
    exact hw [i, k] (by simp)
  · funext i k l
    exact hw [i, k, l] (by simp)

private theorem parameterPath_zero (L : ST →L[ℝ] E) (δ : ℝ) (N : ℕ)
    (u : ℕ → E → ℝ) (z : ST) (x : E) :
    parameterPath L δ N u z x 0 = parameterState z (parameterValue L δ 0 (u 0) x) := by
  unfold parameterPath
  congr 1
  rw [sum_eq_single (0 : Fin (N + 1))]
  · simp
  · intro j _ hj
    have h : j.val ≠ 0 := fun e => hj (Fin.ext e)
    simp [zero_pow h]
  · simp

private theorem contDiffAt_parameterTaylorCoeff
    {m k N : ℕ} (L : ST →L[ℝ] E) (δ : ℝ) {u : ℕ → E → ℝ} {z : E → ST} {x : E}
    {G : Third → ℝ}
    (hu : ∀ j ≤ N, ContDiff ℝ (↑(m + 3) : ℕ∞ω) (u j))
    (hz : ContDiffAt ℝ m z x)
    (hG : ContDiffAt ℝ ∞ G (parameterPath L δ N u (z x) x 0)) :
    ContDiffAt ℝ m (fun y => trialTaylorCoeff (fun H => G (parameterPath L δ N u (z y) y H)) k) x := by
  let A := ST × (Fin (N + 1) → Value)
  let v : E → A := fun y => (z y, fun j => parameterValue L δ j (u j) y)
  let W : A × ℝ → Third := fun y => parameterState y.1.1
    (∑ j : Fin (N + 1), y.2 ^ (j : ℕ) • y.1.2 j)
  have hv : ContDiffAt ℝ m v x := hz.prodMk (contDiffAt_pi.mpr fun j =>
    (contDiff_parameterValue L δ j (hu j (by omega))).contDiffAt)
  have hwj (j : Fin (N + 1)) : AnalyticAt ℝ (fun y : A × ℝ => y.1.2 j) (v x, 0) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1) => Value) j).analyticAt _).comp
      (analyticAt_snd.comp analyticAt_fst)
  have hp : AnalyticAt ℝ (fun y : A × ℝ => ∑ j : Fin (N + 1), y.2 ^ (j : ℕ) • y.1.2 j)
      (v x, 0) := Finset.analyticAt_fun_sum _ fun j _ => (analyticAt_snd.pow j.val).fun_smul (hwj j)
  have hw : AnalyticAt ℝ W (v x, 0) :=
    (((analyticAt_fst.comp analyticAt_fst).prod (analyticAt_fst.comp hp)).prod
      (analyticAt_fst.comp (analyticAt_snd.comp hp))).prod
        (analyticAt_snd.comp (analyticAt_snd.comp hp))
  have hg : ContDiffAt ℝ (↑(m + k) : ℕ∞ω) (G ∘ W) (v x, 0) :=
    (hG.of_le (by simp)).comp (v x, 0) hw.contDiffAt
  exact contDiffAt_trialTaylorCoeff_comp hg hv

private theorem parameterPath_margins (L : ST →L[ℝ] E) (δ : ℝ) (N : ℕ) (c : E)
    {u : ℕ → E → ℝ} (hu : ∀ j ≤ N, ContDiff ℝ 3 (u j)) (z : ST)
    (hs : 1 + (parameterPath L δ N u z (L z + c) 0).1.1.2.2 0 ≠ 0)
    (hm : trialAcousticMassSq (parameterPath L δ N u z (L z + c) 0).1.1 ≠ 0) :
    let ψ := trialGraphPolynomial N (fun j s => u j (L s + c))
    ∀ᶠ H : ℝ in 𝓝 0, ContDiffAt ℝ 3 ψ (z, H) ∧
      1 + acousticFieldDeriv (trialClockField δ 1 (fun _ => (1, 0))) ψ (z, H) ≠ 0 ∧
        graphTrialMassSq δ ψ (z, H) ≠ 0 := by
  intro ψ
  have hψ (H : ℝ) : ContDiffAt ℝ 3 ψ (z, H) :=
    contDiffAt_trialPolynomial_finite N _ (fun j hj =>
      ((hu j hj).comp (L.contDiff.add contDiff_const)).contDiffAt)
  let A : ℝ → First := fun H => graphTrialActualFirstState δ ψ (z, H)
  have he (H : ℝ) : A H = (parameterPath L δ N u z (L z + c) H).1.1 :=
    congrArg (fun s : Third => s.1.1) (parameterPath_eq L δ N c hu z H)
  have hA : ContinuousAt A 0 :=
    ((contDiffAt_actualFirstState (n := 1) ((hψ 0).of_le (by norm_num))).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id))
  have hs' : 1 + (A 0).2.2 0 ≠ 0 := by rwa [he]
  have hm' : trialAcousticMassSq (A 0) ≠ 0 := by rwa [he]
  have hsl : ContinuousAt (fun H => 1 + (A H).2.2 0) 0 :=
    continuousAt_const.add (continuousAt_pi.mp hA.snd.snd 0)
  have hmc := (analyticAt_actualMass hs').continuousAt.comp hA
  filter_upwards [hsl.eventually_ne hs', hmc.eventually_ne hm'] with H hH hH'
  exact ⟨hψ H, by simpa only [A, actual_state_slope] using hH,
    by simpa only [Function.comp_apply, A, actual_state_mass] using hH'⟩

private theorem parameterPath_acoustic (L : ST →L[ℝ] E) (α δ : ℝ) (N : ℕ) (c : E)
    {u : ℕ → E → ℝ} (hu : ∀ j ≤ N, ContDiff ℝ 3 (u j)) (z : ST)
    (hs : 1 + (parameterPath L δ N u z (L z + c) 0).1.1.2.2 0 ≠ 0)
    (hm : trialAcousticMassSq (parameterPath L δ N u z (L z + c) 0).1.1 ≠ 0) :
    let ψ := trialGraphPolynomial N (fun j s => u j (L s + c))
    ∀ᶠ H : ℝ in 𝓝 0,
      graphTrialAcoustic α δ ψ (z, H) =
        let s := parameterPath L δ N u z (L z + c) H
        graphTrialAcousticJetMap α δ z (s.1.1.2.1, s.1.1.2.2, s.1.2) := by
  intro ψ
  filter_upwards [parameterPath_margins L δ N c hu z hs hm] with H hH
  dsimp only
  rw [← parameterPath_eq L δ N c hu z H]
  exact graphTrialAcoustic_eq_jetMap α δ (hH.1.of_le (by norm_num)) hH.2.1 hH.2.2

private theorem parameterPath_wave (L : ST →L[ℝ] E) (α δ : ℝ) (N : ℕ) (c : E)
    {u : ℕ → E → ℝ} (hu : ∀ j ≤ N, ContDiff ℝ 3 (u j)) (z : ST)
    (hs : 1 + (parameterPath L δ N u z (L z + c) 0).1.1.2.2 0 ≠ 0)
    (hm : trialAcousticMassSq (parameterPath L δ N u z (L z + c) 0).1.1 ≠ 0) :
    let ψ := trialGraphPolynomial N (fun j s => u j (L s + c))
    ∀ᶠ H : ℝ in 𝓝 0,
      let s := parameterPath L δ N u z (L z + c) H
      (∀ i j, (graphTrialSlowWaveCoeffs α δ ψ).principal (z, H) i j =
        graphTrialWavePrincipalJetMap α δ i j s.1.1) ∧
      (∀ i, (graphTrialSlowWaveCoeffs α δ ψ).first (z, H) i =
        graphTrialWaveFirstJetMap α δ i s.1) ∧
      (graphTrialSlowWaveCoeffs α δ ψ).zeroth (z, H) = graphTrialWaveZerothJetMap α δ s := by
  intro ψ
  filter_upwards [parameterPath_margins L δ N c hu z hs hm] with H hH
  dsimp only
  rw [← parameterPath_eq L δ N c hu z H]
  exact ⟨fun i j => graphTrialSlowWave_principal_eq_actualJetMap α δ ψ (z, H) i j,
    fun i => graphTrialSlowWave_first_eq_actualJetMap α δ i (hH.1.of_le (by norm_num))
      hH.2.1 hH.2.2, graphTrialSlowWave_zeroth_eq_actualJetMap α δ hH.1 hH.2.1 hH.2.2⟩

private theorem parameter_angle_eq (L : ST →L[ℝ] E) (c e : E) {U : E → ℝ}
    (hU : Differentiable ℝ U) (z : ST) :
    deriv (fun t : ℝ => U (L z + c + t • e)) 0 = fderiv ℝ U (L z + c) e := by
  have h := (hasDerivAt_id (0 : ℝ)).smul_const e |>.const_add (L z + c)
  have hD : HasFDerivAt U (fderiv ℝ U (L z + c)) (L z + c + (0 : ℝ) • e) := by
    simpa only [zero_smul, add_zero] using (hU (L z + c)).hasFDerivAt
  change deriv (U ∘ fun t : ℝ => L z + c + t • e) 0 = _
  simpa only [id_eq, one_smul] using (hD.comp_hasDerivAt 0 h).deriv

/-- Physical lower terms on an affine spacetime slice through the slow and
angle parameters. The output is evaluated at the center of each slice. -/
@[expose] noncomputable def graphTrialCenteredPhysicalLowerTerms
    (p n N : ℕ) (δ : ℝ) (L : ST →L[ℝ] E) (e : E) (z : E → ST)
    (u U : ℕ → E → ℝ) (x : E) : ℝ :=
  let c := x - L (z x)
  graphTrialPhysicalLowerTerms p n N δ (fun j s => u j (L s + c))
    (fun j s t => U j (L s + c + t • e)) (z x, 0)

private theorem contDiffAt_parameterAcousticMap (α δ : ℝ) (s : Third)
    (hs : 1 + s.1.1.2.2 0 ≠ 0) (hm : trialAcousticMassSq s.1.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun s : Third =>
      graphTrialAcousticJetMap α δ s.1.1.1 (s.1.1.2.1, s.1.1.2.2, s.1.2)) s := by
  have h₁ : ContDiffAt ℝ ∞ (fun y : Third => y.1.1) s :=
    contDiffAt_fst.comp s contDiffAt_fst
  have h₂ := contDiffAt_snd.comp s h₁
  exact (analyticAt_graphTrialAcousticJetMap_joint α δ
    (s.1.1.1, (s.1.1.2.1, s.1.1.2.2, s.1.2)) hs hm).contDiffAt.comp s
      ((contDiffAt_fst.comp s h₁).prodMk
        ((contDiffAt_fst.comp s h₂).prodMk ((contDiffAt_snd.comp s h₂).prodMk
          (contDiffAt_snd.comp s contDiffAt_fst))))

/-- Differentiating the physical lower terms jointly in the slow parameters
and oscillator angle costs three graph derivatives and two profile
derivatives. The only graph conditions are the two zero-scale denominators. -/
private theorem contDiffAt_graphTrialCenteredPhysicalLowerTerms
    {p n m N : ℕ} (δ : ℝ) (L : ST →L[ℝ] E) (e : E) {z : E → ST}
    {u U : ℕ → E → ℝ} {x : E}
    (hz : ContDiffAt ℝ m z x)
    (hu : ∀ j ≤ N, ContDiff ℝ (↑(m + 3) : ℕ∞ω) (u j))
    (hU : ∀ j < n, ContDiff ℝ (↑(m + 2) : ℕ∞ω) (U j))
    (hs : 1 + (parameterState (z x) (parameterValue L δ 0 (u 0) x)).1.1.2.2 0 ≠ 0)
    (hm : trialAcousticMassSq (parameterState (z x) (parameterValue L δ 0 (u 0) x)).1.1 ≠ 0) :
    ContDiffAt ℝ m (graphTrialCenteredPhysicalLowerTerms p n N δ L e z u U) x := by
  let α := 2 / ((p : ℝ) - 1)
  let c := fun y => y - L (z y)
  let ψ := fun y => trialGraphPolynomial N (fun j s => u j (L s + c y))
  let s := fun y H => parameterPath L δ N u (z y) y H
  let W := fun j => if j < n then U j else 0
  have hw (j : ℕ) : ContDiff ℝ (↑(m + 2) : ℕ∞ω) (W j) := by
    by_cases h : j < n
    · simpa only [W, ite_eq_left h] using hU j h
    · simp only [W, ite_eq_right h]
      exact contDiff_const
  have hu₃ (j : ℕ) (hj : j ≤ N) : ContDiff ℝ 3 (u j) :=
    (hu j hj).of_le (by exact_mod_cast (show 3 ≤ m + 3 by omega))
  have hc (y : E) : L (z y) + c y = y := by
    dsimp [c]
    abel
  have hstate (y : E) (H : ℝ) : graphTrialActualThirdState δ (ψ y) (z y, H) = s y H := by
    dsimp only [ψ, s]
    rw [parameterPath_eq L δ N (c y) hu₃, hc]
  have hs' : 1 + (s x 0).1.1.2.2 0 ≠ 0 := by simpa only [s, parameterPath_zero] using hs
  have hm' : trialAcousticMassSq (s x 0).1.1 ≠ 0 := by simpa only [s, parameterPath_zero] using hm
  have hSc : ContinuousAt (fun y => (s y 0).1.1) x := by
    simp only [s, parameterPath_zero, parameterState]
    exact hz.continuousAt.prodMk
      ((contDiff_parameterValue L δ 0 (hu 0 (Nat.zero_le N))).continuous.continuousAt.fst)
  have hsl : ContinuousAt (fun y => 1 + (s y 0).1.1.2.2 0) x :=
    continuousAt_const.add (continuousAt_pi.mp hSc.snd.snd 0)
  have hmc : ContinuousAt (fun y => trialAcousticMassSq (s y 0).1.1) x :=
    (analyticAt_actualMass (s := (s x 0).1.1) hs').continuousAt.comp
      (f := fun y => (s y 0).1.1) hSc
  have hnear : ∀ᶠ y in 𝓝 x, 1 + (s y 0).1.1.2.2 0 ≠ 0 ∧
      trialAcousticMassSq (s y 0).1.1 ≠ 0 :=
    (hsl.eventually_ne hs').and (hmc.eventually_ne hm')
  have hTaylor {k : ℕ} {G : Third → ℝ} {F : E → ℝ → ℝ}
      (hG : ContDiffAt ℝ ∞ G (s x 0))
      (he : ∀ᶠ y in 𝓝 x, ∀ᶠ H in 𝓝 (0 : ℝ), F y H = G (s y H)) :
      ContDiffAt ℝ m (fun y => trialTaylorCoeff (F y) k) x :=
    (contDiffAt_parameterTaylorCoeff (k := k) L δ hu hz hG).congr_of_eventuallyEq
      (he.mono fun _ h => trialTaylorCoeff_congr h k)
  have hAc (k : ℕ) : ContDiffAt ℝ m
      (fun y => trialTaylorCoeff (fun H => graphTrialAcoustic α δ (ψ y) (z y, H)) k) x := by
    apply hTaylor (contDiffAt_parameterAcousticMap α δ (s x 0) hs' hm')
    filter_upwards [hnear] with y hy
    have h := parameterPath_acoustic L α δ N (c y) hu₃ (z y)
      (by simpa only [hc] using hy.1) (by simpa only [hc] using hy.2)
    simpa only [hc, s, ψ, parameterPath, parameterState] using h
  have hDr (k : ℕ) (i : Fin 4) : ContDiffAt ℝ m
      (fun y => trialTaylorCoeff (fun H => graphTrialLiftedDriftCoeff δ (ψ y) i (z y, H)) k) x := by
    apply hTaylor (((analyticAt_graphTrialDriftJetMap i (s x 0).1.1 hs' hm').contDiffAt).comp
      (s x 0) (contDiffAt_fst.comp (s x 0) contDiffAt_fst))
    exact Eventually.of_forall fun y => Eventually.of_forall fun H => by
      rw [graphTrialLiftedDriftCoeff_eq_actualJetMap, ← hstate y H]
      rfl
  have hWa (y : E) (hy : 1 + (s y 0).1.1.2.2 0 ≠ 0 ∧
      trialAcousticMassSq (s y 0).1.1 ≠ 0) :
      ∀ᶠ H : ℝ in 𝓝 0,
        (∀ i j, (graphTrialSlowWaveCoeffs α δ (ψ y)).principal (z y, H) i j =
          graphTrialWavePrincipalJetMap α δ i j (s y H).1.1) ∧
        (∀ i, (graphTrialSlowWaveCoeffs α δ (ψ y)).first (z y, H) i =
          graphTrialWaveFirstJetMap α δ i (s y H).1) ∧
        (graphTrialSlowWaveCoeffs α δ (ψ y)).zeroth (z y, H) =
          graphTrialWaveZerothJetMap α δ (s y H) := by
    have h := parameterPath_wave L α δ N (c y) hu₃ (z y) (by simpa only [hc] using hy.1) (by simpa only [hc] using hy.2)
    simpa only [hc, s, ψ, parameterPath, parameterState] using h
  let C := fun k y => trialTaylorOperatorCoeff (graphTrialSlowWaveCoeffs α δ (ψ y)) k
  have h₂ (k : ℕ) (i j : Fin 4) : ContDiffAt ℝ m (fun y => (C k y).principal (z y) i j) x :=
    hTaylor ((contDiffAt_graphTrialWavePrincipalJetMap α δ i j _ hs' hm').comp (s x 0)
      (contDiffAt_fst.comp (s x 0) contDiffAt_fst))
      (hnear.mono fun y hy => (hWa y hy).mono fun _ h => by simpa only [Function.comp_apply] using h.1 i j)
  have h₁ (k : ℕ) (i : Fin 4) : ContDiffAt ℝ m (fun y => (C k y).first (z y) i) x :=
    hTaylor ((contDiffAt_graphTrialWaveFirstJetMap α δ i _ hs' hm').comp (s x 0) contDiffAt_fst)
      (hnear.mono fun y hy => (hWa y hy).mono fun _ h => by simpa only [Function.comp_apply] using h.2.1 i)
  have h₀ (k : ℕ) : ContDiffAt ℝ m (fun y => (C k y).zeroth (z y)) x :=
    hTaylor (contDiffAt_graphTrialWaveZerothJetMap α δ _ hs' hm')
      (hnear.mono fun y hy => (hWa y hy).mono fun _ h => h.2.2)
  let A := fun q y => fderiv ℝ (W q) y e
  have hA (q : ℕ) : ContDiff ℝ (↑(m + 1) : ℕ∞ω) (A q) :=
    ((hw q).fderiv_right (by exact_mod_cast (le_rfl : m + 1 + 1 ≤ m + 2))).clm_apply contDiff_const
  have hW (q : ℕ) (I : List (Fin 4)) (hI : I.length ≤ 2) :
      ContDiff ℝ m (parameterWord L δ q I (W q)) :=
    contDiff_parameterWord L δ q I ((hw q).of_le (by exact_mod_cast Nat.add_le_add_left hI m))
  have hEq (y : E) (q : ℕ) (I : List (Fin 4)) (hI : I.length ≤ 2) :
      graphTrialDegreeWord δ q I (fun v => W q (L v + c y)) (z y) =
        parameterWord L δ q I (W q) y := by
    rw [parameterWord_comp L (c y) δ q I ((hw q).of_le (by exact_mod_cast
      (show I.length ≤ m + 2 by omega)))]
    dsimp only
    rw [hc]
  have hAngle (y : E) (q : ℕ) :
      (fun v => deriv (fun t : ℝ => W q (L v + c y + t • e)) 0) =
        fun v => A q (L v + c y) :=
    funext (parameter_angle_eq L (c y) e ((hw q).differentiable (by simp)))
  have hPow (l k : ℕ) : ContDiffAt ℝ m (cauchyPowCoeff W l k) x := by
    induction l generalizing k with
    | zero =>
      rw [cauchyPowCoeff_zero]
      split <;> exact contDiffAt_const
    | succ l ih =>
      rw [cauchyPowCoeff_succ]
      rw [show (∑ j ∈ range (k + 1), W j * cauchyPowCoeff W l (k - j)) =
        fun y => ∑ j ∈ range (k + 1), W j y * cauchyPowCoeff W l (k - j) y from
          funext fun _ => by simp only [Finset.sum_apply, Pi.mul_apply]]
      exact ContDiffAt.sum fun j _ => (hW j [] (by simp)).contDiffAt.mul (ih (k - j))
  have hPowerEq (y : E) (l k : ℕ) (V : ℕ → ST → ℝ → ℝ)
      (hV : ∀ q, V q (z y) 0 = W q y) :
      cauchyPowCoeff V l k (z y) 0 = cauchyPowCoeff W l k y := by
    induction l generalizing k with
    | zero => simp only [cauchyPowCoeff_zero]; split <;> rfl
    | succ l ih =>
      simp only [cauchyPowCoeff_succ, Finset.sum_apply, Pi.mul_apply, hV, ih]
  have hcut (y : E) : (fun q => if q < n then (fun v (t : ℝ) => U q (L v + c y + t • e)) else 0) =
      fun q v t => W q (L v + c y + t • e) := by
    funext q v t
    by_cases hq : q < n
    · rw [ite_eq_left hq]
      simp only [W, ite_eq_left hq]
    · rw [ite_eq_right hq]
      simp only [W, ite_eq_right hq, Pi.zero_apply]
  let D := fun q i => trialDegreeField δ (rateOf i) (trialChartDirection i) q
  let input (y : E) := fun q v (t : ℝ) => W q (L v + c y + t • e)
  have he (y : E) :
      graphTrialCenteredPhysicalLowerTerms p n N δ L e z u U y =
        cauchyPowCoeff (input y) p n (z y) 0 +
        (∑ k ∈ range n,
          let q := n - 1 - k
          2 * (∑ i, trialTaylorCoeff (fun H => graphTrialLiftedDriftCoeff δ (ψ y) i (z y, H)) k *
            D q i (fun v => deriv (input y q v) 0) (z y)) +
            trialTaylorCoeff (fun H => graphTrialAcoustic α δ (ψ y) (z y, H)) k *
              deriv (input y q (z y)) 0) +
        (∑ k ∈ range (n - 1),
          let q := n - 2 - k
          (∑ i, ∑ j, (C k y).principal (z y) i j *
            D q i (D q j (fun v => input y q v 0)) (z y)) +
          (∑ i, (C k y).first (z y) i * D q i (fun v => input y q v 0) (z y)) +
          (C k y).zeroth (z y) * input y q (z y) 0) := by
    unfold graphTrialCenteredPhysicalLowerTerms graphTrialPhysicalLowerTerms
    have hc' := hcut y
    dsimp only at hc' ⊢
    rw [hc']
    have hr (q : ℕ) :
        (if q < n then (fun v (t : ℝ) => U q (L v + (y - L (z y)) + t • e)) else 0) =
          fun v t => W q (L v + (y - L (z y)) + t • e) := congrFun hc' q
    simp_rw [hr]
    rfl
  rw [funext he]
  simp only [D, input]
  have hp (y : E) : cauchyPowCoeff (input y) p n (z y) 0 = cauchyPowCoeff W p n y :=
    hPowerEq y p n (input y) (fun q => by simp only [input, zero_smul, add_zero, hc])
  simp_rw [show ∀ y : E, cauchyPowCoeff (fun q v (t : ℝ) =>
    W q (L v + c y + t • e)) p n (z y) 0 = _ from hp]
  simp only [zero_smul, add_zero]
  have ha (y : E) (q : ℕ) :
      deriv (fun t : ℝ => W q (L (z y) + c y + t • e)) 0 = A q y := by
    have h := congrFun (hAngle y q) (z y)
    simpa only [hc] using h
  simp_rw [hAngle, ha]
  refine ((hPow p n).add (ContDiffAt.sum fun k _ => ?_)).add (ContDiffAt.sum fun k _ => ?_)
  · let q := n - 1 - k
    have he (i : Fin 4) (y : E) :
        trialDegreeField δ (rateOf i) (trialChartDirection i) q
          (fun v => A q (L v + c y)) (z y) = parameterWord L δ q [i] (A q) y := by
      change graphTrialDegreeWord δ q [i] (fun v => A q (L v + c y)) (z y) = _
      rw [parameterWord_comp L (c y) δ q [i] ((hA q).of_le (by simp))]
      dsimp only
      rw [hc]
    dsimp only [q] at he
    simpa only [he] using (contDiffAt_const.mul (ContDiffAt.sum fun i _ => (hDr k i).mul
      (contDiff_parameterWord L δ q [i] (hA q)).contDiffAt)).add
        ((hAc k).mul ((hA q).of_le (by exact_mod_cast Nat.le_succ m)).contDiffAt)
  · let q := n - 2 - k
    have he₁ (i : Fin 4) (y : E) :
        trialDegreeField δ (rateOf i) (trialChartDirection i) q
          (fun v => W q (L v + c y)) (z y) = parameterWord L δ q [i] (W q) y := hEq y q [i] (by simp)
    have he₂ (i j : Fin 4) (y : E) :
        trialDegreeField δ (rateOf i) (trialChartDirection i) q
          (trialDegreeField δ (rateOf j) (trialChartDirection j) q
            (fun v => W q (L v + c y))) (z y) =
          parameterWord L δ q [i, j] (W q) y := hEq y q [i, j] (by simp)
    dsimp only [q] at he₂ he₁
    simpa only [he₂, he₁, hc] using ((ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      (h₂ k i j).mul (hW q [i, j] (by simp)).contDiffAt).add
      (ContDiffAt.sum fun i _ => (h₁ k i).mul (hW q [i] (by simp)).contDiffAt)).add
        ((h₀ k).mul ((hw q).of_le (by exact_mod_cast (show m ≤ m + 2 by omega))).contDiffAt)

/-- Each common translation of the phase and profile inputs is a period
of the physical lower terms when the physical evaluation point is fixed
under that translation. -/
theorem periodic_graphTrialCenteredPhysicalLowerTerms
    (p n N : ℕ) (δ : ℝ) (L : ST →L[ℝ] E) (e : E) {z : E → ST}
    {u U : ℕ → E → ℝ} {a : E}
    (hz : Periodic z a) (hu : ∀ j, Periodic (u j) a) (hU : ∀ j, Periodic (U j) a) :
    Periodic (graphTrialCenteredPhysicalLowerTerms p n N δ L e z u U) a := by
  intro x
  unfold graphTrialCenteredPhysicalLowerTerms
  rw [hz x]
  have he (q : ST) : L q + (x + a - L (z x)) = L q + (x - L (z x)) + a := by abel
  have hg : (fun j q => u j (L q + (x + a - L (z x)))) =
      fun j q => u j (L q + (x - L (z x))) := by
    funext j q
    rw [he, hu j]
  have hV : (fun j q (t : ℝ) => U j (L q + (x + a - L (z x)) + t • e)) =
      fun j q t => U j (L q + (x - L (z x)) + t • e) := by
    funext j q t
    rw [he, add_right_comm _ a, hU j]
  dsimp only
  rw [hg, hV]

/-- Centering at an affine slice preserves exactly the physical recursion
coefficient, including the nonlinear polynomial and the ordered slow words.
The hypotheses concern the frozen phase and earlier coefficients. -/
private theorem graphTrialCenteredPhysicalLowerTerms_eq_actual
    {p n m : ℕ} (hn : 2 ≤ n) (ho : n + 2 ≤ m + 3) (δ : ℝ)
    (L : ST →L[ℝ] E) (e : E) (z : E → ST) (b : E → ℝ)
    (f U : ℕ → E → ℝ) (x : E)
    (hu : ∀ j ≤ n - 1, ContDiff ℝ (↑(m + 3) : ℕ∞ω)
      (if j = 0 then b else if j < n - 1 then f j else 0))
    (hU : ∀ j < n, ContDiff ℝ (↑(m + 2) : ℕ∞ω) (U j))
    (hs : 1 + (parameterState (z x) (parameterValue L δ 0 b x)).1.1.2.2 0 ≠ 0)
    (hm : trialAcousticMassSq (parameterState (z x) (parameterValue L δ 0 b x)).1.1 ≠ 0)
    (hbase : graphTrialAcousticJetMap (2 / ((p : ℝ) - 1)) δ (z x)
      ((parameterValue L δ 0 b x).1.1, (parameterValue L δ 0 b x).1.2,
        (parameterValue L δ 0 b x).2.1) = 0) :
    let c := x - L (z x)
    let B := fun q : ST => b (L q + c)
    let F := fun j (q : ST) => f j (L q + c)
    let V := fun j (q : ST) (t : ℝ) => U j (L q + c + t • e)
    graphTrialCenteredPhysicalLowerTerms p n (n - 1) δ L e z
      (fun j => if j = 0 then b else if j < n - 1 then f j else 0) U x =
      (graphTrialAlphaFormalData (2 / ((p : ℝ) - 1)) δ B).lowerResidualCoeff p
        (fun j => TrialFormalData.liftSlow (F j)) V n (z x) 0 := by
  intro c B F V
  let u : ℕ → E → ℝ := fun j => if j = 0 then b else if j < n - 1 then f j else 0
  have hc : L (z x) + c = x := by dsimp [c]; abel
  have he : graphTrialActualLowerGraphCoeff n B F = fun j q => u j (L q + c) := by
    funext j q
    cases j with
    | zero => rfl
    | succ j =>
      dsimp [graphTrialActualLowerGraphCoeff, u, F]
      split <;> rfl
  have hu₃ (j : ℕ) (hj : j ≤ n - 1) : ContDiff ℝ 3 (u j) :=
    (hu j hj).of_le (by exact_mod_cast (show 3 ≤ m + 3 by omega))
  have hu' (j : ℕ) (hj : j ≤ n - 1) : ContDiffAt ℝ (↑(n + 2) : ℕ∞ω)
      (graphTrialActualLowerGraphCoeff n B F j) (z x) := by
    rw [he]
    exact (((hu j hj).of_le (by exact_mod_cast ho)).comp
      (L.contDiff.add contDiff_const)).contDiffAt
  have hV' (j : ℕ) (hj : j < n) : ContDiffAt ℝ 2 (uncurry (V j)) (z x, 0) :=
    (((hU j hj).of_le (by exact_mod_cast (show 2 ≤ m + 2 by omega))).comp
      (((L.contDiff.comp contDiff_fst).add contDiff_const).add (contDiff_snd.smul contDiff_const))).contDiffAt
  have hsl : 1 + (parameterPath L δ (n - 1) u (z x) (L (z x) + c) 0).1.1.2.2 0 ≠ 0 := by
    simpa only [hc, parameterPath_zero, u, ite_true] using hs
  have hmass : trialAcousticMassSq (parameterPath L δ (n - 1) u (z x) (L (z x) + c) 0).1.1 ≠ 0 := by
    simpa only [hc, parameterPath_zero, u, ite_true] using hm
  have hnear : ∀ᶠ H : ℝ in 𝓝 0,
      1 + acousticFieldDeriv (trialClockField δ 1 (fun _ => (1, 0)))
        (trialGraphPolynomial (n - 1) (graphTrialActualLowerGraphCoeff n B F)) (z x, H) ≠ 0 ∧
      graphTrialMassSq δ (trialGraphPolynomial (n - 1) (graphTrialActualLowerGraphCoeff n B F))
        (z x, H) ≠ 0 := by
    rw [he]
    exact (parameterPath_margins L δ (n - 1) c hu₃ (z x) hsl hmass).mono fun _ h => h.2
  have hzero := Filter.EventuallyEq.eq_of_nhds (parameterPath_acoustic L (2 / ((p : ℝ) - 1)) δ (n - 1) c hu₃
    (z x) hsl hmass)
  simp only [hc, parameterPath_zero, u, ite_true] at hzero
  have heq := graphTrialPhysicalLowerTerms_eq_actualLowerResidual hn δ B F V (z x) 0 hu' hV'
    hnear (by rw [he]; exact hzero.trans hbase)
  rw [← heq, he]
  rfl

end Centered

section Ball

local notation "Slow" => (ℝ × ℝ) × Space

/-- Joint regularity on one closed slow rectangle, one spatial ball and one
closed oscillator period yields a global mixed-jet forcing extension.
The equivalence on the ball holds at every angle and at every slow translate. -/
theorem exists_trialMixedJets_ball_of_period_cell {L₁ L₂ T R : ℝ} {m : ℕ}
    {F : Slow → ℝ → ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hT : 0 < T) (hR : 0 < R)
    (hs₁ : Periodic F ((L₁, 0), 0)) (hs₂ : Periodic F ((0, L₂), 0))
    (ha : ∀ x, Periodic (F x) T)
    (hr : ∀ a ∈ Icc 0 L₁ ×ˢ Icc 0 L₂, ∀ y ∈ closedBall (0 : Space) R,
      ∀ t ∈ Icc 0 T, ContDiffAt ℝ m (uncurry F) ((a, y), t)) :
    ∃ S : Slow → ℝ → ℝ, ∃ B ≥ 0,
      TrialMixedJets (((fun a : ℝ × ℝ => (a, (0 : Space))) '' {(L₁, 0), (0, L₂)})) T m 0 S B ∧
      ∀ x ∈ trialBallDomain (ℝ × ℝ) R, S x = F x := by
  let P : Set (ℝ × ℝ) := {(L₁, 0), (0, L₂)}
  let K : Set (Slow × ℝ) :=
    ((Icc 0 L₁ ×ˢ Icc 0 L₂) ×ˢ closedBall (0 : Space) R) ×ˢ Icc 0 T
  let G := uncurry F
  have hK : IsCompact K := ((isCompact_Icc.prod isCompact_Icc).prod
    (isCompact_closedBall _ _)).prod isCompact_Icc
  have hp₁ : Periodic G (((L₁, 0), 0), 0) := fun z => by
    simpa only [G, uncurry, Prod.fst_add, Prod.snd_add, add_zero] using congrFun (hs₁ z.1) z.2
  have hp₂ : Periodic G (((0, L₂), 0), 0) := fun z => by
    simpa only [G, uncurry, Prod.fst_add, Prod.snd_add, add_zero] using congrFun (hs₂ z.1) z.2
  have hpT : Periodic G (0, T) := fun z => by
    simpa only [G, uncurry, Prod.fst_add, Prod.snd_add, add_zero] using ha z.1 z.2
  have hcell : ∀ z ∈ K, ContDiffAt ℝ m G z := fun z hz =>
    hr z.1.1 hz.1.1 z.1.2 hz.1.2 z.2 hz.2
  have hs (z : Slow × ℝ) (hy : z.1.2 ∈ closedBall (0 : Space) R) :
      ∃ w ∈ K, ∃ k l j : ℤ,
        w + k • (((L₁, 0), 0), 0) + l • (((0, L₂), 0), 0) + j • (0, T) = z := by
    obtain ⟨b, hb, k, l, hkl⟩ := exists_trial_two_period_representatives h₁ h₂ z.1.1
    obtain ⟨t, ht, j, hj⟩ := exists_trial_period_representative hT z.2
    refine ⟨((b, z.1.2), t), ⟨⟨hb, hy⟩, ht⟩, k, l, j, Prod.ext (Prod.ext ?_ ?_) ?_⟩
    · simpa using hkl
    · simp
    · simpa using hj
  have hreg (z : Slow × ℝ) (hy : z.1.2 ∈ closedBall (0 : Space) R) : ContDiffAt ℝ m G z := by
    obtain ⟨w, hw, k, l, j, rfl⟩ := hs z hy
    exact Periodic.contDiffAt_translation (hpT.zsmul j)
      (Periodic.contDiffAt_translation (hp₂.zsmul l)
        (Periodic.contDiffAt_translation (hp₁.zsmul k) (hcell w hw)))
  let e : (((ℝ × ℝ) × ℝ) × Space) ≃L[ℝ] (Slow × ℝ) :=
    (ContinuousLinearEquiv.prodAssoc ℝ (ℝ × ℝ) ℝ Space).trans
      (((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)).prodCongr
        (ContinuousLinearEquiv.prodComm ℝ ℝ Space)).trans
        (ContinuousLinearEquiv.prodAssoc ℝ (ℝ × ℝ) Space ℝ).symm)
  let g := G ∘ e
  let K' := e.symm '' K
  have hK' : IsCompact K' := hK.image e.symm.continuous
  have hgc : ∀ w ∈ K', ContDiffAt ℝ m g w := by
    rintro _ ⟨z, hz, rfl⟩
    exact ContDiffAt.comp _ (by simpa only [e.apply_symm_apply] using hcell z hz) e.contDiff.contDiffAt
  have hg (w : ((ℝ × ℝ) × ℝ) × Space) (hw : w ∈ trialBallDomain ((ℝ × ℝ) × ℝ) R) :
      ContDiffAt ℝ m g w :=
    (hreg (e w) hw.2).comp w e.contDiff.contDiffAt
  have hg₁ : Periodic g (((L₁, 0), 0), 0) := fun x => by
    change G (e (x + _)) = G (e x)
    rw [map_add]
    exact hp₁ (e x)
  have hg₂ : Periodic g (((0, L₂), 0), 0) := fun x => by
    change G (e (x + _)) = G (e x)
    rw [map_add]
    exact hp₂ (e x)
  have hgT : Periodic g ((0, T), 0) := fun x => by
    change G (e (x + _)) = G (e x)
    rw [map_add]
    exact hpT (e x)
  have hbd (j : Fin (m + 1)) : ∃ C ≥ (0 : ℝ),
      ∀ w ∈ K', ‖iteratedFDeriv ℝ j.val g w‖ ≤ C := by
    have hc : ContinuousOn (fun w => ‖iteratedFDeriv ℝ j.val g w‖) K' := fun w hw =>
      ((hgc w hw).continuousAt_iteratedFDeriv
        (by exact_mod_cast Nat.le_of_lt_succ j.isLt)).norm.continuousWithinAt
    obtain ⟨C, hC⟩ := (hK'.image_of_continuousOn hc).bddAbove
    exact ⟨max C 0, le_max_right _ _, fun w hw => (hC ⟨w, hw, rfl⟩).trans (le_max_left _ _)⟩
  choose C hC hbound using hbd
  let B := ∑ j, C j
  have hB : 0 ≤ B := sum_nonneg fun j _ => hC j
  obtain ⟨D, hD, hext⟩ := exists_trialBall_forcing_extension (Y := Space) (periods := P) (T := T) m hR
  obtain ⟨S, hS, hEq⟩ := hext (F := g) hB
    (fun w hw => (hg w hw).contDiffWithinAt) (by
      intro j hj w hw
      rw [iteratedFDerivWithin_eq_iteratedFDeriv
        (uniqueDiffOn_trialBallDomain hR) ((hg w hw).of_le (by exact_mod_cast hj)) hw]
      obtain ⟨z, hz, k, l, n, h⟩ := hs (e w) hw.2
      have he := congrArg e.symm h
      simp only [map_add, map_zsmul, e.symm_apply_apply] at he
      rw [← he]
      change ‖iteratedFDeriv ℝ j g
        (e.symm z + k • (((L₁, 0), 0), 0) + l • (((0, L₂), 0), 0) + n • ((0, T), 0))‖ ≤ _
      rw [Periodic.iteratedFDeriv_translation (hgT.zsmul n) j _,
        Periodic.iteratedFDeriv_translation (hg₂.zsmul l) j _,
        Periodic.iteratedFDeriv_translation (hg₁.zsmul k) j _]
      exact (hbound ⟨j, by omega⟩ (e.symm z) ⟨z, hz, rfl⟩).trans
        (single_le_sum (fun i _ => hC i) (mem_univ _))) (by
      intro a ha y _ t b
      rcases (show a = (L₁, 0) ∨ a = (0, L₂) by simpa [P] using ha) with rfl | rfl
      · simpa only [Prod.mk_add_mk, add_zero] using hg₁ ((b, t), y)
      · simpa only [Prod.mk_add_mk, add_zero] using hg₂ ((b, t), y)) (by
      intro a y _ t
      simpa only [Prod.mk_add_mk, add_zero] using hgT ((a, t), y))
  exact ⟨S, D * B, mul_nonneg hD hB, hS.to_mixedJets, hEq⟩

local notation "ST" => ℝ × Space
local notation "First" => ST × (ℝ × (Fin 4 → ℝ))
local notation "Second" => First × (Fin 4 → Fin 4 → ℝ)

/-- Lift a physical chart direction to the independent slow angles and space. -/
@[expose] noncomputable def trialTorusDirection (r : ℝ × ℝ) : ST →L[ℝ] Slow :=
  ((ContinuousLinearMap.fst ℝ ℝ Space).smulRight r).prod
    (ContinuousLinearMap.snd ℝ ℝ Space)

/-- At the center, the base state contains the two ordered derivatives of
the frozen phase along the torus flow and the spatial directions. -/
noncomputable def trialTorusBaseState (r : ℝ × ℝ) (b : Slow → ℝ) (x : Slow) :
    Second :=
  (parameterState (0, x.2) (parameterValue (trialTorusDirection r) 0 0 b x)).1

/-- The torus base state equals the ordered physical state of the centered
spacetime restriction with scale held independent. -/
theorem trialTorusBaseState_eq (r : ℝ × ℝ) (δ : ℝ) {b : Slow → ℝ}
    (hb : ContDiff ℝ 3 b) (x : Slow) :
    trialTorusBaseState r b x =
      graphTrialActualSecondState δ
        (fun w : ST × ℝ => b (trialTorusDirection r w.1 + (x.1, 0))) ((0, x.2), 0) := by
  let z : ST := (0, x.2)
  let c : Slow := (x.1, 0)
  let L := trialTorusDirection r
  have hL : L z + c = x := by
    refine Prod.ext ?_ ?_ <;> simp [L, z, c, trialTorusDirection]
  have he : trialGraphPolynomial 0 (fun (_ : ℕ) (q : ST) => b (L q + c)) =
      fun w : ST × ℝ => b (L w.1 + c) := by
    funext w
    simp [trialGraphPolynomial]
  have h := congrArg (fun y : (((ST × (ℝ × (Fin 4 → ℝ))) ×
    (Fin 4 → Fin 4 → ℝ)) × (Fin 4 → Fin 4 → Fin 4 → ℝ)) => y.1)
      (parameterPath_eq L δ 0 c (u := fun _ => b) (fun _ _ => hb) z 0)
  rw [he, parameterPath_zero, hL] at h
  have hword (I : List (Fin 4)) :
      parameterWord L δ 0 I b = parameterWord L 0 0 I b := by
    induction I with
    | nil => rfl
    | cons i I ih =>
      rw [parameterWord, parameterWord, ih]
      funext q
      simp only [trialDegreeField, Nat.cast_zero, zero_mul, sub_zero]
  simpa only [trialTorusBaseState, parameterState, parameterValue, hword, graphTrialActualThirdState]
    using h.symm

/-- Radial finite reflection supplies the ambient base regularity for the
torus source while preserving its ball values and slow periods. -/
theorem exists_trialTorus_base_extension {R : ℝ} {k : ℕ} {b : Slow → ℝ}
    {periods : Set (ℝ × ℝ)} (hR : 0 < R)
    (hb : ContDiffOn ℝ k b (trialBallDomain (ℝ × ℝ) R))
    (hbound : ∃ B ≥ 0, ∀ j ≤ k, ∀ x ∈ trialBallDomain (ℝ × ℝ) R,
      ‖iteratedFDerivWithin ℝ j b (trialBallDomain (ℝ × ℝ) R) x‖ ≤ B)
    (hper : ∀ a ∈ periods, ∀ y ∈ closedBall (0 : Space) R,
      Periodic (fun x => b (x, y)) a) :
    ∃ b' : Slow → ℝ, ContDiff ℝ k b' ∧
      EqOn b' b (trialBallDomain (ℝ × ℝ) R) ∧
      ∀ a ∈ periods, Periodic b' (a, 0) := by
  obtain ⟨B, hB, hjet⟩ := hbound
  let e := ContinuousLinearEquiv.refl ℝ Slow
  obtain ⟨hreg, _, heq, hp, _, _⟩ := trialBallCoefficientExtension_jets e hR hB hb hjet hper
  exact ⟨trialBallCoefficientExtension e k R b, hreg, heq, hp⟩

/-- Lift a spacetime direction with zero component in the independent oscillator angle. -/
@[expose] noncomputable def trialTorusJointDirection (r : ℝ × ℝ) : ST →L[ℝ] Slow × ℝ :=
  (trialTorusDirection r).prod 0

private theorem baseState_joint (r : ℝ × ℝ) (δ : ℝ) (b : Slow → ℝ)
    (hb : ContDiff ℝ 2 b) (x : Slow × ℝ) :
    (parameterState (0, x.1.2)
      (parameterValue (trialTorusJointDirection r) δ 0 (b ∘ Prod.fst) x)).1 =
      trialTorusBaseState r b x.1 := by
  have hw (I : List (Fin 4)) (hI : I.length ≤ 2) :
      parameterWord (trialTorusJointDirection r) δ 0 I (b ∘ Prod.fst) =
        parameterWord (trialTorusDirection r) 0 0 I b ∘ Prod.fst := by
    induction I with
    | nil => rfl
    | cons i I ih =>
      have hd : Differentiable ℝ (parameterWord (trialTorusDirection r) 0 0 I b) :=
        (contDiff_parameterWord _ _ _ I (m := 1) (hb.of_le (by
          exact_mod_cast (show 1 + I.length ≤ 2 by simpa [Nat.add_comm] using hI)))).differentiable
          (by simp)
      rw [parameterWord, parameterWord, ih (by simpa using Nat.le_of_succ_le hI)]
      funext y
      simp only [Function.comp_apply, trialDegreeField, acousticFieldDeriv, Nat.cast_zero,
        zero_mul, sub_zero]
      rw [fderiv_comp y (hd y.1) differentiableAt_fst, fderiv_fst]
      rfl
  refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) ?_
  · funext i
    exact congrFun (hw [i] (by simp)) x
  · funext i j
    exact congrFun (hw [i, j] (by simp)) x

/-- The actual physical source of degree `n` on the independent slow torus
and the oscillator circle, before spatial reflection. -/
@[expose] noncomputable def trialTorusLowerSource
    (p n : ℕ) (δ : ℝ) (r : ℝ × ℝ) (b : Slow → ℝ)
    (f : ℕ → Slow → ℝ) (V : ℕ → Slow → ℝ → ℝ) : Slow → ℝ → ℝ :=
  fun x t => graphTrialCenteredPhysicalLowerTerms p n (n - 1) δ (trialTorusJointDirection r) (0, 1)
    (fun y => (0, y.1.2))
    (fun j => (if j = 0 then b else if j < n - 1 then f j else 0) ∘ Prod.fst)
    (fun j => uncurry (if j < n then V j else 0)) (x, t)

/-- The reflected torus forcing has global mixed jets and realizes the
actual lower residual on each centered physical chart in the ball. The
bounds on the earlier coefficients reserve three graph derivatives and
two profile derivatives. -/
theorem exists_trialTorusLowerSource_mixedJets
    {p n m : ℕ} {L₁ L₂ T R δ : ℝ} (hn : 2 ≤ n) (ho : n + 2 ≤ m + 3)
    (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hT : 0 < T) (hR : 0 < R)
    (r : ℝ × ℝ) (b : Slow → ℝ) (f : ℕ → Slow → ℝ) (V : ℕ → Slow → ℝ → ℝ)
    (hb : ContDiff ℝ (↑(m + 3) : ℕ∞ω) b)
    (hf : ∀ j, 0 < j → j < n - 1 → ContDiff ℝ (↑(m + 3) : ℕ∞ω) (f j))
    (hV : ∀ j < n, ContDiff ℝ (↑(m + 2) : ℕ∞ω) (uncurry (V j)))
    (hbper : ∀ a ∈ ({(L₁, 0), (0, L₂)} : Set (ℝ × ℝ)), Periodic b (a, 0))
    (hfper : ∀ a ∈ ({(L₁, 0), (0, L₂)} : Set (ℝ × ℝ)), ∀ j,
      0 < j → j < n - 1 → Periodic (f j) (a, 0))
    (hVper : ∀ a ∈ ({(L₁, 0), (0, L₂)} : Set (ℝ × ℝ)), ∀ j < n, Periodic (V j) (a, 0))
    (hVT : ∀ j < n, ∀ x, Periodic (V j x) T)
    (hs : ∀ x ∈ trialBallDomain (ℝ × ℝ) R, 1 + (trialTorusBaseState r b x).1.2.2 0 ≠ 0)
    (hm : ∀ x ∈ trialBallDomain (ℝ × ℝ) R, trialAcousticMassSq (trialTorusBaseState r b x).1 ≠ 0)
    (hbase : ∀ x ∈ trialBallDomain (ℝ × ℝ) R,
      let s := trialTorusBaseState r b x
      graphTrialAcousticJetMap (2 / ((p : ℝ) - 1)) δ (0, x.2) (s.1.2.1, s.1.2.2, s.2) = 0) :
    ∃ S : Slow → ℝ → ℝ, ∃ B ≥ 0,
      TrialMixedJets ((fun a : ℝ × ℝ => (a, (0 : Space))) '' {(L₁, 0), (0, L₂)}) T m 0 S B ∧
      ∀ x ∈ trialBallDomain (ℝ × ℝ) R, ∀ t,
        let A := fun q : ST => trialTorusDirection r q + (x.1, (0 : Space))
        let F := (fun j q => f j (A q))
        let W := (fun j q s => V j (A q) (t + s))
        S x t = (graphTrialAlphaFormalData (2 / ((p : ℝ) - 1)) δ (b ∘ A)).lowerResidualCoeff
          p (fun j => TrialFormalData.liftSlow (F j)) W n (0, x.2) 0 := by
  have hb₂ : ContDiff ℝ 2 b := hb.of_le (by exact_mod_cast (show 2 ≤ m + 3 by omega))
  have hstate := baseState_joint r δ b hb₂
  let L := trialTorusJointDirection r
  let z : Slow × ℝ → ST := fun y => (0, y.1.2)
  let u : ℕ → Slow × ℝ → ℝ :=
    fun j => (if j = 0 then b else if j < n - 1 then f j else 0) ∘ Prod.fst
  let W : ℕ → Slow × ℝ → ℝ := fun j => uncurry (if j < n then V j else 0)
  have hu (j : ℕ) : ContDiff ℝ (↑(m + 3) : ℕ∞ω) (u j) := by
    dsimp only [u]
    split
    · exact hb.comp contDiff_fst
    next hj =>
      split
      next hj' => exact (hf j (Nat.pos_of_ne_zero hj) hj').comp contDiff_fst
      next => exact contDiff_const
  have hW (j : ℕ) (hj : j < n) : ContDiff ℝ (↑(m + 2) : ℕ∞ω) (W j) := by
    simpa only [W, ite_eq_left hj] using hV j hj
  let G := fun (x : Slow) (t : ℝ) =>
    graphTrialCenteredPhysicalLowerTerms p n (n - 1) δ L (0, 1) z u W (x, t)
  have hper (a : ℝ × ℝ) (ha : a ∈ ({(L₁, 0), (0, L₂)} : Set (ℝ × ℝ))) :
      Periodic G (a, 0) := by
    have h := periodic_graphTrialCenteredPhysicalLowerTerms p n (n - 1) δ L (0, 1)
      (z := z) (u := u) (U := W) (a := ((a, 0), 0)) (fun y => by simp [z])
      (fun j y => by
        dsimp only [u, Function.comp_apply, Prod.fst_add]
        split
        · exact hbper a ha y.1
        next hj =>
          split
          next hj' => exact hfper a ha j (Nat.pos_of_ne_zero hj) hj' y.1
          next => rfl)
      (fun j y => by
        by_cases hj : j < n
        · simpa only [W, ite_eq_left hj, uncurry, Prod.fst_add, Prod.snd_add, add_zero]
            using congrFun (hVper a ha j hj y.1) y.2
        · simp only [W, ite_eq_right hj, uncurry, Pi.zero_apply])
    intro x
    funext t
    simpa only [G, Prod.mk_add_mk, add_zero] using h (x, t)
  have hang (x : Slow) : Periodic (G x) T := by
    have h := periodic_graphTrialCenteredPhysicalLowerTerms p n (n - 1) δ L (0, 1)
      (z := z) (u := u) (U := W) (a := (0, T)) (fun y => by simp [z])
      (fun j y => by simp [u])
      (fun j y => by
        by_cases hj : j < n
        · simpa only [W, ite_eq_left hj, uncurry, Prod.fst_add, Prod.snd_add, add_zero]
            using hVT j hj y.1 y.2
        · simp only [W, ite_eq_right hj, uncurry, Pi.zero_apply])
    intro t
    simpa only [G, Prod.mk_add_mk, add_zero] using h (x, t)
  obtain ⟨S, B, hB, hS, hEq⟩ := exists_trialMixedJets_ball_of_period_cell
    (F := G) h₁ h₂ hT hR (hper _ (by simp)) (hper _ (by simp)) hang (by
      intro a _ y hy t _
      have hx : (a, y) ∈ trialBallDomain (ℝ × ℝ) R := ⟨mem_univ _, hy⟩
      apply contDiffAt_graphTrialCenteredPhysicalLowerTerms δ L (0, 1)
        (z := z) (u := u) (U := W)
      · exact contDiffAt_const.prodMk (contDiffAt_snd.comp _ contDiffAt_fst)
      · exact fun j _ => hu j
      · exact hW
      · have he := congrArg (fun s : Second => 1 + s.1.2.2 0) (hstate ((a, y), t))
        simpa only [u, ite_true, z, L, he] using hs (a, y) hx
      · have he := congrArg (fun s : Second => trialAcousticMassSq s.1) (hstate ((a, y), t))
        simpa only [u, ite_true, z, L, he] using hm (a, y) hx)
  refine ⟨S, B, hB, hS, fun x hx t => ?_⟩
  rw [hEq x hx]
  -- The discarded profiles have no effect on the lower residual.
  have hactual := graphTrialCenteredPhysicalLowerTerms_eq_actual hn ho δ L (0, 1) z
    (b ∘ Prod.fst) (fun j => f j ∘ Prod.fst) W (x, t)
    (fun j _ => by
      convert hu j using 1
      split <;> rename_i hj
      · simp only [u, ite_eq_left hj]
      · simp only [u, ite_eq_right hj]
        split <;> rfl) hW
    (by
      have he := congrArg (fun s : Second => 1 + s.1.2.2 0) (hstate (x, t))
      simpa only [L, z, he] using hs x hx)
    (by
      have he := congrArg (fun s : Second => trialAcousticMassSq s.1) (hstate (x, t))
      simpa only [L, z, he] using hm x hx)
    (by
      have he := hstate (x, t)
      exact congrArg (fun s : Second =>
        graphTrialAcousticJetMap (2 / ((p : ℝ) - 1)) δ (0, x.2) (s.1.2.1, s.1.2.2, s.2))
          he |>.trans (hbase x hx))
  -- Rewriting the affine chart at the center does not change any phase prefix.
  have harg (q : ST) : (L q + ((x, t) - L (z (x, t)))).1 =
      trialTorusDirection r q + (x.1, (0 : Space)) := by
    refine Prod.ext ?_ ?_ <;> simp [L, z, trialTorusJointDirection, trialTorusDirection]
  have harg' (q : ST) (s : ℝ) :
      L q + ((x, t) - L (z (x, t))) + s • ((0 : Slow), (1 : ℝ)) =
        (trialTorusDirection r q + (x.1, (0 : Space)), t + s) := by
    exact Prod.ext (by simpa using harg q) (by simp [L, z, trialTorusJointDirection])
  dsimp only at hactual
  have hu_eq : u = fun j => if j = 0 then b ∘ Prod.fst else if j < n - 1 then
      f j ∘ Prod.fst else 0 := by
    funext j
    by_cases hj : j = 0
    · simp only [u, ite_eq_left hj]
    · simp only [u, ite_eq_right hj]
      split <;> rfl
  change G x t = _
  dsimp only [G]
  rw [hu_eq, hactual]
  simp only [z, W, harg', Function.comp_apply, uncurry]
  have hA (q : ST) : (L q + ((x, t) - L (0, x.2))).1 =
      trialTorusDirection r q + (x.1, 0) := harg q
  simp_rw [hA]
  apply congrArg (fun U : ST → ℝ → ℝ => U (0, x.2) 0)
  apply TrialFormalData.lowerResidualCoeff_congr
  · intro j hj
    simp only [ite_eq_left hj]
  · intro j _ _
    rfl

/-- The degree-by-degree source estimate with the recursion's earlier
phase and corrector inputs. The backward seventy-order gaps pay exactly for
the graph and profile losses at the current degree. -/
theorem exists_trialTorusLowerSource_recursion_jets
    {p i : ℕ} {L₁ L₂ T R δ : ℝ} (hi : 2 ≤ i) (hi' : i ≤ 200)
    (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hT : 0 < T) (hR : 0 < R)
    (r : ℝ × ℝ) (b : Slow → ℝ) (f : ℕ → Slow → ℝ) (V : ℕ → Slow → ℝ → ℝ)
    {P v : ℝ → ℝ} (hP : ∀ t, HasDerivAt P (v t) t)
    (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t) (hPT : Periodic P T)
    (hf₁ : f 1 = 0) (hV₀ : V 0 = fun _ => P) (hV₁ : V 1 = 0)
    (hb : ContDiff ℝ (↑(trialWaveBallOrder 2 + 3) : ℕ∞ω) b)
    (hbper : ∀ a ∈ ({(L₁, 0), (0, L₂)} : Set (ℝ × ℝ)), Periodic b (a, 0))
    (hf : ∀ j, 2 ≤ j → j < i - 1 → ∃ A ≥ 0,
      TrialSlowJets ((fun a : ℝ × ℝ => (a, (0 : Space))) '' {(L₁, 0), (0, L₂)})
        (trialPhaseBallOrder j) (f j) A)
    (hV : ∀ j, 2 ≤ j → j < i → ∃ A ≥ 0,
      TrialCorrectorJets ((fun a : ℝ × ℝ => (a, (0 : Space))) '' {(L₁, 0), (0, L₂)})
        T v (trialWaveBallOrder j) (V j) A)
    (hs : ∀ x ∈ trialBallDomain (ℝ × ℝ) R, 1 + (trialTorusBaseState r b x).1.2.2 0 ≠ 0)
    (hm : ∀ x ∈ trialBallDomain (ℝ × ℝ) R, trialAcousticMassSq (trialTorusBaseState r b x).1 ≠ 0)
    (hbase : ∀ x ∈ trialBallDomain (ℝ × ℝ) R,
      let s := trialTorusBaseState r b x
      graphTrialAcousticJetMap (2 / ((p : ℝ) - 1)) δ (0, x.2) (s.1.2.1, s.1.2.2, s.2) = 0) :
    ∃ S : Slow → ℝ → ℝ, ∃ B ≥ 0,
      TrialMixedJets ((fun a : ℝ × ℝ => (a, (0 : Space))) '' {(L₁, 0), (0, L₂)})
        T (trialWaveBallOrder i) 0 S B ∧
      ∀ x ∈ trialBallDomain (ℝ × ℝ) R, ∀ t,
        let A := fun q : ST => trialTorusDirection r q + (x.1, (0 : Space))
        let F := (fun j q => f j (A q))
        let W := (fun j q s => V j (A q) (t + s))
        S x t = (graphTrialAlphaFormalData (2 / ((p : ℝ) - 1)) δ (b ∘ A)).lowerResidualCoeff
          p (fun j => TrialFormalData.liftSlow (F j)) W i (0, x.2) 0 := by
  obtain ⟨hmin, _, hVorder, hforder⟩ := trial_ball_order_budget hi'
  have hbOrder : trialWaveBallOrder i ≤ trialWaveBallOrder 2 := by
    unfold trialWaveBallOrder
    omega
  refine exists_trialTorusLowerSource_mixedJets hi (m := trialWaveBallOrder i)
    (by omega) h₁ h₂ hT hR r b f V (hb.of_le (by exact_mod_cast Nat.add_le_add_right hbOrder 3))
    ?_ ?_ hbper ?_ ?_ ?_ hs hm hbase
  · intro j hj hji
    by_cases he : j = 1
    · rw [he, hf₁]
      exact contDiff_const
    · obtain ⟨_, _, h⟩ := hf j (by omega) hji
      exact h.contDiff.of_le (by exact_mod_cast hforder j hji)
  · intro j hji
    rcases j with _ | j
    · rw [hV₀]
      exact (TrialFormalData.contDiff_trial_leading_profile hP hv _).1.comp contDiff_snd
    rcases j with _ | j
    · rw [hV₁]
      exact contDiff_const
    · obtain ⟨_, _, h⟩ := hV (j + 2) (by omega) hji
      exact h.contDiff.of_le (by exact_mod_cast hVorder (j + 2) hji)
  · intro a ha j hj hji
    by_cases he : j = 1
    · rw [he, hf₁]
      exact fun _ => rfl
    · obtain ⟨_, _, h⟩ := hf j (by omega) hji
      exact h.periodic _ ⟨a, ha, rfl⟩
  · intro a ha j hji
    rcases j with _ | j
    · rw [hV₀]
      exact fun _ => rfl
    rcases j with _ | j
    · rw [hV₁]
      exact fun _ => rfl
    · obtain ⟨_, _, h⟩ := hV (j + 2) (by omega) hji
      exact h.slowPeriodic _ ⟨a, ha, rfl⟩
  · intro j hji x
    rcases j with _ | j
    · rw [hV₀]
      exact hPT
    rcases j with _ | j
    · rw [hV₁]
      exact fun _ => rfl
    · obtain ⟨_, _, h⟩ := hV (j + 2) (by omega) hji
      exact h.anglePeriodic x

end Ball

end NLW
