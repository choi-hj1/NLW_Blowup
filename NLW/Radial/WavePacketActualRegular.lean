module

public import NLW.Radial.WavePacketActualSandwich

import all NLW.Radial.JoinedWavePremise
import NLW.Radial.JoinedAnnularJets
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The commutators of the phase family of one chart

Lemma 5.5, (5.31), and the bounds of the commutators. The phase family `A` of a chart is Lipschitz
in the phase, commutes with the flat momenta up to bounded operators, and `[A, g] D` is bounded for
a bounded smooth coefficient `g` and a flat momentum `D`. The last two statements are written as
forms on Schwartz functions, so no regularity of the values of `A` is used.
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff InnerProductSpace SchwartzMap Topology

namespace NLW

local notation "S" => 𝓢(Space, ℂ)
local notation "End" => Module.End ℂ S
local notation "CM" => SchwartzMap.smulLeftCLM ℂ
local notation "e" => shellWaveEmbedding
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²
local notation "Harm" => {l : ℤ // l ≠ 0}
local notation "ω[" l "]" => (1 + |(l : ℝ)|)

/-- The regularity of a phase family of operators on a chart, with constant `P`: Lipschitz in
the phase, and bounded commutators with the flat momenta and with smooth coefficients
composed with a flat momentum. -/
structure IsWavePacketRegular (P : ℝ) (A : C(OuterTorus, Op)) : Prop where
  shift : ∀ θ (Ω : ℝ × ℝ) (t : ℝ),
    ‖A (θ + outerPhaseShift Ω t) - A θ‖ ≤ P * (|Ω.1| + |Ω.2|) * |t|
  momentum : ∀ θ j (u v : S), ‖⟪e v, A θ (e (wavePacketMomentum j u))⟫_ℂ -
    ⟪e (wavePacketMomentum j v), A θ (e u)⟫_ℂ‖ ≤ P * (‖e v‖ * ‖e u‖)
  coefficient : ∀ θ j {g : Space → ℂ}, g.HasTemperateGrowth → (∀ y, conj (g y) = g y) →
    ∀ {Ka δ : ℝ}, (∀ x, ‖g x‖ ≤ Ka) → 0 ≤ δ →
    (∀ j : ℕ, 1 ≤ j → j ≤ 10 → ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ δ) → ∀ u v : S,
    ‖⟪e v, A θ (e (CM g (wavePacketMomentum j u)))⟫_ℂ -
      ⟪e (CM g v), A θ (e (wavePacketMomentum j u))⟫_ℂ‖ ≤ P * δ * (‖e v‖ * ‖e u‖)

theorem IsWavePacketRegular.mono {P P' : ℝ} {A : C(OuterTorus, Op)} (h : IsWavePacketRegular P A)
    (hP : P ≤ P') : IsWavePacketRegular P' A where
  shift θ Ω t := (h.shift θ Ω t).trans (by gcongr)
  momentum θ j u v := (h.momentum θ j u v).trans (by gcongr)
  coefficient θ j _ hg hgr _ _ hKa hδ hgd u v :=
    (h.coefficient θ j hg hgr hKa hδ hgd u v).trans (by gcongr)

private theorem abs_label_le (k : ℤ × ℤ) (l : ℤ) (Ω : ℝ × ℝ) :
    |(((l • k).1 : ℤ) : ℝ) * Ω.1 + (((l • k).2 : ℤ) : ℝ) * Ω.2| ≤
      |(l : ℝ)| * (|(k.1 : ℝ)| + |(k.2 : ℝ)|) * (|Ω.1| + |Ω.2|) := by
  have h₀ : (((l • k).1 : ℤ) : ℝ) * Ω.1 + (((l • k).2 : ℤ) : ℝ) * Ω.2 =
      l * ((k.1 : ℝ) * Ω.1 + (k.2 : ℝ) * Ω.2) := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Int.cast_mul]
    ring
  rw [h₀, abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (abs_nonneg _)
  rw [abs_mul, abs_mul]
  have h₁ : 0 ≤ |(k.1 : ℝ)| * |Ω.2| + |(k.2 : ℝ)| * |Ω.1| := by positivity
  linarith only [h₁, show (|(k.1 : ℝ)| + |(k.2 : ℝ)|) * (|Ω.1| + |Ω.2|) =
    |(k.1 : ℝ)| * |Ω.1| + |(k.2 : ℝ)| * |Ω.2| + (|(k.1 : ℝ)| * |Ω.2| + |(k.2 : ℝ)| * |Ω.1|) by ring]

/-- A character of the torus is Lipschitz along every flow. -/
theorem norm_wavePacket_character_sub_le (k : ℤ × ℤ) (l : ℤ) (θ : OuterTorus) (Ω : ℝ × ℝ) (t : ℝ) :
    ‖ballTimeCharacter (l • k) (θ + outerPhaseShift Ω t) - ballTimeCharacter (l • k) θ‖ ≤
      2 * Real.pi * (|(l : ℝ)| * (|(k.1 : ℝ)| + |(k.2 : ℝ)|) * (|Ω.1| + |Ω.2|)) * |t| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ) (x := (0 : ℝ)) (y := t)
    (f := fun s => ballTimeCharacter (l • k) (θ + outerPhaseShift Ω s))
    (fun s _ => (hasDerivAt_ballTimeCharacter_translate (l • k) Ω θ s).hasDerivWithinAt)
    (C := 2 * Real.pi * (|(l : ℝ)| * (|(k.1 : ℝ)| + |(k.2 : ℝ)|) * (|Ω.1| + |Ω.2|)))
    (fun s _ => by
      rw [norm_mul, norm_joinedWave_character, mul_one, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]
      exact mul_le_mul_of_nonneg_left (abs_label_le k l Ω) Real.two_pi_pos.le)
    convex_univ (mem_univ _) (mem_univ _)
  have h₀ : θ + outerPhaseShift Ω 0 = θ := by simp [outerPhaseShift, Prod.mk_zero_zero]
  rwa [sub_zero, h₀, Real.norm_eq_abs] at h

section Harmonics

variable {N : ℕ} {M : AngularIndex N → {l : ℤ // l ≠ 0} → Module.End ℂ 𝓢(Space, ℂ)}
  {b : AngularIndex N → {l : ℤ // l ≠ 0} → ℝ} {T : AngularIndex N → {l : ℤ // l ≠ 0} → Op}
  {A : C(OuterTorus, Op)} {c : Space → ℂ} {G : ℝ}

private theorem norm_functional_le {β : AngularIndex N → {l : ℤ // l ≠ 0} → ℝ}
    (hs : ∀ i, Summable fun l => ‖T i l‖) (hA : ∀ θ, A θ = ∑ i, ∑' l : Harm,
      ballTimeCharacter (l.1 • angularLabel N i) θ • T i l) (Φ : Op →L[ℂ] ℂ)
    (hβ : ∀ i, Summable (β i)) (h : ∀ i l, ‖Φ (T i l)‖ ≤ β i l) (θ : OuterTorus) :
    ‖Φ (A θ)‖ ≤ ∑ i, ∑' l, β i l := by
  have hs' (i : AngularIndex N) : Summable fun l : Harm =>
      ballTimeCharacter (l.1 • angularLabel N i) θ • T i l :=
    (hs i).of_norm_bounded fun l => by rw [norm_smul, norm_joinedWave_character, one_mul]
  rw [hA, map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Φ.map_tsum (hs' i)]
  refine tsum_of_norm_bounded (hβ i).hasSum fun l => ?_
  rw [map_smul, norm_smul, norm_joinedWave_character, one_mul]
  exact h i l

/-- Lemma 5.5, (5.31): the phase family of a chart built from middle multipliers with gains `b i l`,
summable with the weight `|l|`, is regular. -/
theorem isWavePacketRegular_of_harmonics (hM : ∀ i l, WavePacketMiddleGains (M i l) (b i l))
    (hb : ∀ i, Summable fun l : Harm => ω[l.1] * b i l) (hc : c.HasTemperateGrowth)
    (hG : ∀ j ≤ 4, ∀ y, ‖iteratedFDeriv ℝ j c y‖ ≤ G)
    (hT : ∀ i l (z : S), T i l (e z) = e (wavePacketSandwich (M i l) c z))
    (hTn : ∀ i l, ‖T i l‖ ≤ (2 * Real.pi) ^ 2 * 27 ^ 2 * G ^ 2 * b i l)
    (hA : ∀ θ, A θ = ∑ i, ∑' l : Harm, ballTimeCharacter (l.1 • angularLabel N i) θ • T i l) :
    IsWavePacketRegular (3 * 27 ^ 3 * (2 * Real.pi) ^ 3 * G ^ 2 *
      ∑ i, (1 + |((angularLabel N i).1 : ℝ)| + |((angularLabel N i).2 : ℝ)|) *
        ∑' l : Harm, ω[l.1] * b i l) A := by
  have hG₀ : 0 ≤ G := (norm_nonneg _).trans (hG 0 (by norm_num) 0)
  have hπ₁ : 1 ≤ 2 * Real.pi := by linarith only [Real.two_le_pi]
  have hb₀ (i : AngularIndex N) (l : Harm) : 0 ≤ b i l := (hM i l).nonneg
  have hω (l : Harm) : 1 ≤ ω[l.1] := le_add_of_nonneg_right (abs_nonneg _)
  have hbω (i : AngularIndex N) (l : Harm) : b i l ≤ ω[l.1] * b i l :=
    le_mul_of_one_le_left (hb₀ i l) (hω l)
  have hsb (i : AngularIndex N) : Summable (b i) := (hb i).of_nonneg_of_le (hb₀ i) (hbω i)
  let κ : ℝ := (2 * Real.pi) ^ 2 * 27 ^ 2 * G ^ 2
  let K : ℝ := 3 * 27 ^ 3 * (2 * Real.pi) ^ 3 * G ^ 2
  have hK : 0 ≤ K := by positivity
  let ν (i : AngularIndex N) : ℝ := 1 + |((angularLabel N i).1 : ℝ)| + |((angularLabel N i).2 : ℝ)|
  have hν (i : AngularIndex N) : 1 ≤ ν i := by
    dsimp only [ν]
    have h₁ := abs_nonneg ((angularLabel N i).1 : ℝ)
    have h₂ := abs_nonneg ((angularLabel N i).2 : ℝ)
    linarith only [h₁, h₂]
  let Z : ℝ := ∑ i, ν i * ∑' l : Harm, ω[l.1] * b i l
  have hsT (i : AngularIndex N) : Summable fun l : Harm => ‖T i l‖ :=
    ((hsb i).mul_left κ).of_nonneg_of_le (fun _ => norm_nonneg _) fun l => hTn i l
  -- a form which is small on every harmonic is small on the family
  have hsum {q : ℝ} (hq : 0 ≤ q) : ∑ i, ∑' l : Harm, q * b i l ≤ q * Z := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [tsum_mul_left]
    refine mul_le_mul_of_nonneg_left ?_ hq
    exact ((hsb i).tsum_le_tsum (hbω i) (hb i)).trans (le_mul_of_one_le_left
      (tsum_nonneg fun l => mul_nonneg (by positivity) (hb₀ i l)) (hν i))
  let Φ (x y : L²) : Op →L[ℂ] ℂ := (innerSL ℂ x).comp (ContinuousLinearMap.apply ℂ L² y)
  have hΦ (x y : L²) (Q : Op) : Φ x y Q = ⟪x, Q y⟫_ℂ := rfl
  have hκK : 3 * 27 ^ 2 * (2 * Real.pi) ^ 2 * G ^ 2 ≤ K := by
    have h₁ : (2 * Real.pi) ^ 2 ≤ (2 * Real.pi) ^ 3 := pow_le_pow_right₀ hπ₁ (by norm_num)
    dsimp only [K]
    gcongr <;> norm_num
  refine ⟨fun θ Ω t => ?_, fun θ j u v => ?_, fun θ j g hg hgr Ka δ hKa hδ hgd u v => ?_⟩
  · let τ : ℝ := (|Ω.1| + |Ω.2|) * |t|
    have hτ : 0 ≤ τ := by positivity
    have hs' (θ : OuterTorus) (i : AngularIndex N) : Summable fun l : Harm =>
        ballTimeCharacter (l.1 • angularLabel N i) θ • T i l :=
      (hsT i).of_norm_bounded fun l => by rw [norm_smul, norm_joinedWave_character, one_mul]
    have hterm (i : AngularIndex N) (l : Harm) :
        ‖ballTimeCharacter (l.1 • angularLabel N i) (θ + outerPhaseShift Ω t) • T i l -
          ballTimeCharacter (l.1 • angularLabel N i) θ • T i l‖ ≤
          2 * Real.pi * κ * τ * ν i * (ω[l.1] * b i l) := by
      rw [show ballTimeCharacter (l.1 • angularLabel N i) (θ + outerPhaseShift Ω t) • T i l -
          ballTimeCharacter (l.1 • angularLabel N i) θ • T i l =
        (ballTimeCharacter (l.1 • angularLabel N i) (θ + outerPhaseShift Ω t) -
          ballTimeCharacter (l.1 • angularLabel N i) θ) • T i l from
            (sub_smul (M := Op) _ _ _).symm, norm_smul]
      have h₁ := norm_wavePacket_character_sub_le (angularLabel N i) l.1 θ Ω t
      have h₂ : |(l.1 : ℝ)| ≤ ω[l.1] := le_add_of_nonneg_left zero_le_one
      have h₃ : |((angularLabel N i).1 : ℝ)| + |((angularLabel N i).2 : ℝ)| ≤ ν i := by
        dsimp only [ν]
        linarith only
      have h₄ := hTn i l
      have h₅ := hb₀ i l
      calc
        _ ≤ 2 * Real.pi * (ω[l.1] * ν i * (|Ω.1| + |Ω.2|)) * |t| * (κ * b i l) := by
          refine mul_le_mul (h₁.trans ?_) h₄ (norm_nonneg _) (by have := hν i; positivity)
          gcongr
        _ = _ := by dsimp only [τ]; ring
    rw [hA, hA, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (g := fun i => 2 * Real.pi * κ * τ * ν i * ∑' l : Harm, ω[l.1] * b i l)
      fun i _ => ?_).trans ?_)
    · rw [← (hs' _ i).tsum_sub (hs' _ i), ← tsum_mul_left]
      exact tsum_of_norm_bounded ((hb i).mul_left _).hasSum (hterm i)
    · have hZ : 0 ≤ Z := Finset.sum_nonneg fun i _ => mul_nonneg (zero_le_one.trans (hν i))
        (tsum_nonneg fun l => mul_nonneg (by positivity) (hb₀ i l))
      have h₁ : 2 * Real.pi * κ ≤ K := by
        have : 0 ≤ (2 * Real.pi) ^ 3 * G ^ 2 := by positivity
        calc
          _ = 27 ^ 2 * ((2 * Real.pi) ^ 3 * G ^ 2) := by dsimp only [κ]; ring
          _ ≤ 3 * 27 ^ 3 * ((2 * Real.pi) ^ 3 * G ^ 2) :=
            mul_le_mul_of_nonneg_right (by norm_num) this
          _ = _ := by dsimp only [K]; ring
      calc
        _ = 2 * Real.pi * κ * (τ * Z) := by
          dsimp only [Z]
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ K * (τ * Z) := mul_le_mul_of_nonneg_right h₁ (mul_nonneg hτ hZ)
        _ = _ := by dsimp only [τ, Z, ν, K]; ring
  · let D := wavePacketMomentum j
    let F : Op →L[ℂ] ℂ := Φ (e v) (e (D u)) - Φ (e (D v)) (e u)
    change ‖F (A θ)‖ ≤ _
    have hF (i : AngularIndex N) (l : Harm) : ‖F (T i l)‖ ≤ K * (‖e v‖ * ‖e u‖) * b i l := by
      have h₁ : F (T i l) = -⟪e v, e ((D * wavePacketSandwich (M i l) c -
          wavePacketSandwich (M i l) c * D) u)⟫_ℂ := by
        change ⟪e v, T i l (e (D u))⟫_ℂ - ⟪e (D v), T i l (e u)⟫_ℂ = _
        rw [hT, hT, show ⟪e (D v), e (wavePacketSandwich (M i l) c u)⟫_ℂ =
          ⟪e v, e (D (wavePacketSandwich (M i l) c u))⟫_ℂ from inner_wavePacket_momentum _ _ _,
          ← inner_sub_right, ← map_sub, ← inner_neg_right, ← map_neg]
        refine congrArg (fun x => ⟪e v, e x⟫_ℂ) ?_
        exact (neg_sub _ _).symm
      have h₂ := waveGainAt_momentum_harmonic_commutator (hM i l) hc hG j u
      rw [add_zero, wavePacket_seminorm_zero, wavePacket_seminorm_zero] at h₂
      rw [h₁, norm_neg]
      refine (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)).trans ?_)
      calc
        _ = 3 * 27 ^ 2 * (2 * Real.pi) ^ 2 * G ^ 2 * ((‖e v‖ * ‖e u‖) * b i l) := by ring
        _ ≤ K * ((‖e v‖ * ‖e u‖) * b i l) :=
          mul_le_mul_of_nonneg_right hκK (mul_nonneg (by positivity) (hb₀ i l))
        _ = _ := by ring
    refine (norm_functional_le hsT hA F (fun i => (hsb i).mul_left _) hF θ).trans
      ((hsum (by positivity)).trans_eq ?_)
    dsimp only [Z, K, ν]
    ring
  · let D := wavePacketMomentum j
    let F : Op →L[ℂ] ℂ := Φ (e v) (e (CM g (D u))) - Φ (e (CM g v)) (e (D u))
    change ‖F (A θ)‖ ≤ _
    have hF (i : AngularIndex N) (l : Harm) : ‖F (T i l)‖ ≤ K * δ * (‖e v‖ * ‖e u‖) * b i l := by
      have h₁ : F (T i l) = ⟪e v, e (((wavePacketSandwich (M i l) c * (CM g).toLinearMap -
          (CM g).toLinearMap * wavePacketSandwich (M i l) c) * D) u)⟫_ℂ := by
        change ⟪e v, T i l (e (CM g (D u)))⟫_ℂ - ⟪e (CM g v), T i l (e (D u))⟫_ℂ = _
        rw [hT, hT, inner_wavePacket_mul hg hgr, ← inner_sub_right, ← map_sub]
        rfl
      have h₂ := waveGainAt_harmonic_coefficient_commutator (hM i l) hc hG hg hKa hδ hgd j u
      rw [add_zero, wavePacket_seminorm_zero, wavePacket_seminorm_zero] at h₂
      rw [h₁]
      refine (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)).trans
        (le_of_eq ?_))
      dsimp only [K]
      ring
    refine (norm_functional_le hsT hA F (fun i => (hsb i).mul_left _) hF θ).trans
      ((hsum (by positivity)).trans_eq ?_)
    dsimp only [Z, K, ν]
    ring

end Harmonics

end NLW
