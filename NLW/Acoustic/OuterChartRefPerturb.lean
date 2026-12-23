module

public import NLW.Acoustic.OuterSlowCoefDiff
public import NLW.Acoustic.OuterSlowCoefBall
import all NLW.Acoustic.OuterSlowCoefDiff
import all NLW.Acoustic.OuterSlowCoefBall
import all NLW.Acoustic.OuterDampingComposition
import all NLW.Acoustic.BaseFamilyOuterPrefixSource
import all NLW.Acoustic.BaseFamilyOuterPrefixReference
import all NLW.Acoustic.FinitePhysicalMixedTame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The coefficients for small `α` over a general graph

Section 6.3, (6.9): the terms with a factor `α` are negligible. For a background of polynomial size
in `ε⁻¹` the words of the coefficients of the finite outgoing system differ from those at `α = 0` by
any prescribed power of `ε`, if `α` is at most a large power. On a small ball of changes of the
comparison and of the difference the coefficients stay within `ε ^ 4` of those of the background at
`α = 0` (`exists_outerChartRef_ball`).
-/

public section

open Set
open scoped ContDiff Topology

namespace NLW

local notation "Vec" => Fin 6 → ℝ
local notation "Bg" => FiniteAcousticBackground
local notation "MixedLetter" => AcousticMixedLetter
local notation "TwoJet" => AcousticOuterFirstJet × AcousticOuterSecondJet
local notation "Z" => FiniteAcousticPoint × (ℝ × ℝ × ℝ × ℝ × ℝ)

/-- Section 6.3, (6.9), the change in `α`, at one point. For every order `M` and all powers `q`, `a`
there are `N`, `ε₀` such that, for `ε < ε₀`, `|α| ≤ ε ^ N`, `|L| ≤ 1` and a background whose words
through order `M` are at most `ε ^ (-q)`, with height speed at least `1 / 2` and velocity at least
`2 / 3`, the coefficient words at zero difference, without damping and shift, are within `ε ^ a` of
those at `α = 0`. -/
theorem exists_outerChartRef_pointWord_sub (Ω : ℝ × ℝ) (M q a : ℕ) :
    ∃ (N : ℕ) (ε₀ : ℝ), 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ ∀ {ε α L : ℝ} {b : List MixedLetter → Bg},
      0 < ε → ε < ε₀ → |α| ≤ ε ^ N → |L| ≤ 1 → (∀ w, w.length ≤ M → ‖b w‖ ≤ (ε ^ q)⁻¹) →
      1 / 2 ≤ (b []).1.1.1.1 → 2 / 3 ≤ (b []).2.1.1.1 → ∀ w, w.length ≤ M →
      ‖outerExactPointWord .outgoing ε α L Ω b w - outerExactPointWord .outgoing ε 0 L Ω b w‖ ≤
        ε ^ a := by
  obtain ⟨K, ε₁, hε₁, hε₁₂, hpt⟩ := exists_outerSlow_point_bounds Ω (M + 1) q
  let c₀ : ℝ := mixedCompositionCount M * ((M + 1) * 2 ^ M)
  have hc₀ : 0 ≤ c₀ := mul_nonneg (mixedCompositionCount_nonneg M) (by positivity)
  let N := K + (q + 2) * M + a + 1
  refine ⟨N, min ε₁ (1 / (c₀ + 1)), by positivity, (min_le_left _ _).trans hε₁₂, ?_⟩
  intro ε α L b hε hεm hα hL hb hd hR w hw
  have hεm₁ := hεm.trans_le (min_le_left _ _)
  have hε₂ : ε ≤ 1 / 2 := hεm₁.le.trans hε₁₂
  have hε1 : ε ≤ 1 := hε₂.trans (by norm_num)
  have hεc : ε * (c₀ + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp
    (hεm.trans_le (min_le_right _ _)).le
  have hNK : ε ^ N ≤ ε ^ K := pow_le_pow_of_le_one hε.le hε1 (by omega)
  have hN₁ : ε ^ N ≤ 1 := pow_le_one₀ hε.le hε1
  have hN₀ : 0 ≤ ε ^ N := by positivity
  have hq1 : 1 ≤ (ε ^ q)⁻¹ := one_le_inv_iff₀.mpr ⟨pow_pos hε q, pow_le_one₀ hε.le hε1⟩
  set P := (ε ^ (q + 2))⁻¹ with hPdef
  have hP : (ε ^ q)⁻¹ ≤ P := inv_anti₀ (pow_pos hε _) (pow_le_pow_of_le_one hε.le hε1 (by omega))
  have hP₁ : 1 ≤ P := hq1.trans hP
  have hP₀ : 0 ≤ P := zero_le_one.trans hP₁
  have hnil (s : ℝ) : paramWord b (ε, s, L, 0, 0) [] = ((b [], 0), (ε, s, L, 0, 0)) := by
    change (_, ite _ _ _) = _
    rw [ite_eq_left rfl]
  have hu0 : ‖(0 : Vec)‖ ≤ ε ^ K := by
    rw [norm_zero]
    positivity
  have hseg {z : Z} (hz : z ∈ segment ℝ (paramWord b (ε, 0, L, 0, 0) [])
      (paramWord b (ε, α, L, 0, 0) [])) : ContDiffAt ℝ ∞ (outerSlowJointCoefficients Ω) z ∧
        ∀ n ≤ M + 1, ‖iteratedFDeriv ℝ n (outerSlowJointCoefficients Ω) z‖ ≤ (ε ^ K)⁻¹ := by
    obtain ⟨θ₁, θ₂, k₁, k₂, k₁₂, rfl⟩ := hz
    have k₂₁ : θ₂ ≤ 1 := by linarith only [k₁, k₁₂]
    have he : θ₁ • paramWord b (ε, 0, L, 0, 0) [] + θ₂ • paramWord b (ε, α, L, 0, 0) [] =
        ((b [], 0), (ε, θ₂ * α, L, 0, 0)) := by
      rw [hnil, hnil]
      have h₃ (r : ℝ) : θ₁ * r + θ₂ * r = r := by rw [← add_mul, k₁₂, one_mul]
      refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext (h₃ ε) (Prod.ext ?_ (Prod.ext (h₃ L)
        (Prod.ext (h₃ 0) (h₃ 0)))))
      · change θ₁ • b [] + θ₂ • b [] = b []
        rw [← add_smul, k₁₂, one_smul]
      · change θ₁ • (0 : Vec) + θ₂ • (0 : Vec) = 0
        rw [smul_zero, smul_zero, add_zero]
      · change θ₁ * 0 + θ₂ * α = θ₂ * α
        rw [mul_zero, zero_add]
    have hsα : |θ₂ * α| ≤ ε ^ K := by
      rw [abs_mul, abs_of_nonneg k₂]
      exact (mul_le_of_le_one_left (abs_nonneg _) k₂₁).trans (hα.trans hNK)
    rw [he]
    obtain ⟨-, h₂, h₃⟩ := hpt (β := b []) hε hεm₁ hsα hL ((hb [] (Nat.zero_le _)).trans
      (by linarith only [hq1])) hd hR hu0
    exact ⟨h₂, fun n hn => (h₃ n hn).1⟩
  have hdiff (p : List MixedLetter) :
      ‖paramWord b (ε, α, L, 0, 0) p - paramWord b (ε, 0, L, 0, 0) p‖ ≤ ε ^ N := by
    refine norm_prod_le_iff.mpr ⟨?_, ?_⟩
    · change ‖((b p, (0 : Vec)) : FiniteAcousticPoint) - (b p, 0)‖ ≤ _
      rwa [sub_self, norm_zero]
    · change ‖ite _ _ _ - ite _ _ _‖ ≤ _
      by_cases h : p = []
      · rw [ite_eq_left h, ite_eq_left h]
        refine norm_prod_le_iff.mpr ⟨?_, norm_prod_le_iff.mpr ⟨?_, norm_prod_le_iff.mpr
          ⟨?_, norm_prod_le_iff.mpr ⟨?_, ?_⟩⟩⟩⟩
        · change ‖ε - ε‖ ≤ _
          rwa [sub_self, norm_zero]
        · change ‖α - 0‖ ≤ _
          rwa [sub_zero]
        · change ‖L - L‖ ≤ _
          rwa [sub_self, norm_zero]
        all_goals
          change ‖(0 : ℝ) - 0‖ ≤ _
          rwa [sub_self, norm_zero]
      · rw [ite_eq_right h, ite_eq_right h, sub_self, norm_zero]
        exact hN₀
  have hD : 0 ≤ (ε ^ K)⁻¹ := by positivity
  have hs₁ := hseg (right_mem_segment ℝ _ _)
  have hs₀ := hseg (left_mem_segment ℝ _ _)
  rw [pointWord_eq_chain (hnil α ▸ hs₁.1), pointWord_eq_chain (hnil 0 ▸ hs₀.1)]
  let x₀ : OuterTorus × UnitSphere :=
    (0, ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩)
  have hmain := norm_finiteAcousticCompositionJet_sub_le (f := outerSlowJointCoefficients Ω)
    (u := fun p _ _ => paramWord b (ε, α, L, 0, 0) p)
    (v := fun p _ _ => paramWord b (ε, 0, L, 0, 0) p) hD hP₁ hN₀ (low := M) (m := M)
    (by omega) (t := 0) (x := x₀) (fun i hi => hs₁.2 i (by omega))
    (fun i hi => (norm_iteratedFDeriv_sub_le_of_segment i (fun z hz => (hseg hz).1)
      (fun z hz => (hseg hz).2 (i + 1) (by omega))).trans
        (mul_le_mul_of_nonneg_left (hdiff []) hD))
    (fun p hp => ?_) (fun p _ => (hdiff p).trans hN₁) (fun p _ => hdiff p) w hw
  · refine hmain.trans ?_
    have h₁ : (P + 1) ^ M ≤ 2 ^ M * P ^ M := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith only [hP₁]) M
    have h₂ : (ε ^ K)⁻¹ * P ^ M * ε ^ N = ε ^ (a + 1) := by
      rw [hPdef, inv_pow, ← pow_mul, ← mul_inv, ← pow_add,
        show N = K + (q + 2) * M + (a + 1) from by omega, pow_add _ (K + (q + 2) * M),
        inv_mul_cancel_left₀ (by positivity)]
    have hc := mixedCompositionCount_nonneg M
    calc
      _ ≤ mixedCompositionCount M * ((M + 1) * ((ε ^ K)⁻¹ * (2 ^ M * P ^ M) * ε ^ N)) := by gcongr
      _ = c₀ * ((ε ^ K)⁻¹ * P ^ M * ε ^ N) := by ring
      _ = (ε * c₀) * ε ^ a := by
        rw [h₂]
        ring
      _ ≤ 1 * ε ^ a := mul_le_mul_of_nonneg_right (by linarith only [hεc, hε]) (by positivity)
      _ = _ := one_mul _
  · refine norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨?_, norm_zero.le.trans hP₀⟩, ?_⟩
    · exact (hb p hp).trans hP
    change ‖ite _ _ _‖ ≤ _
    by_cases h : p = []
    · rw [ite_eq_left h]
      have hε' : |ε| ≤ 1 := by rwa [abs_of_pos hε]
      refine norm_prod_le_iff.mpr ⟨hε'.trans hP₁, norm_prod_le_iff.mpr ⟨norm_zero.le.trans hP₀,
        norm_prod_le_iff.mpr ⟨hL.trans hP₁, norm_prod_le_iff.mpr ⟨?_, ?_⟩⟩⟩⟩ <;>
        exact norm_zero.le.trans hP₀
    · rw [ite_eq_right h, norm_zero]
      exact hP₀

/-- For every power `q` and order `m` there is `K` such that, at `ε < ε₀`, `|α| ≤ ε ^ (K + 5)`,
`|L| ≤ 1`, and a background `β` of size `ε ^ (-q)` with height speed at least `1 / 2` and velocity
at least `3 / 4`, all changes `v` of the comparison and all differences `u` of size `ε ^ (K + 5)`
stay in the domain of the coefficients. The derivatives through order `m` are at most `ε ^ (-K)`
there, and the coefficients are within `ε ^ 4` of those of `β` at `α = 0`. -/
theorem exists_outerChartRef_ball (Ω : ℝ × ℝ) (m q : ℕ) :
    ∃ (K : ℕ) (ε₀ : ℝ), 0 < ε₀ ∧ ε₀ ≤ 1 / 4 ∧ ∀ {ε α L : ℝ} {β : Bg}, 0 < ε → ε < ε₀ →
      |α| ≤ ε ^ (K + 5) → |L| ≤ 1 → ‖β‖ ≤ (ε ^ q)⁻¹ → 1 / 2 ≤ β.1.1.1.1 → 3 / 4 ≤ β.2.1.1.1 →
      ∀ (v : TwoJet) (u : Vec), ‖v‖ ≤ ε ^ (K + 5) → ‖u‖ ≤ ε ^ (K + 5) →
      (β + outerExactShift v, u) ∈ finiteAcousticPointDomain .outgoing ε α L 0 ∧
      (∀ n ≤ m, ‖iteratedFDeriv ℝ n (outerExactCoefficients .outgoing ε α L 0 0 Ω)
        (β + outerExactShift v, u)‖ ≤ (ε ^ K)⁻¹) ∧
      ‖outerExactCoefficients .outgoing ε α L 0 0 Ω (β + outerExactShift v, u) -
        outerExactCoefficients .outgoing ε 0 L 0 0 Ω (β, 0)‖ ≤ ε ^ 4 := by
  obtain ⟨K, ε₁, hε₁₀, hε₁₂, hpt⟩ := exists_outerSlow_point_bounds Ω (m + 1) q
  refine ⟨K, min ε₁ (1 / 4), lt_min hε₁₀ (by norm_num), min_le_right _ _, ?_⟩
  intro ε α L β hε hεm hα hL hβ hd hR v u hv hu
  have hεm₁ := hεm.trans_le (min_le_left _ _)
  have hε₄ : ε ≤ 1 / 4 := (hεm.trans_le (min_le_right _ _)).le
  have hε₁ : ε ≤ 1 := hε₄.trans (by norm_num)
  have hq1 : 1 ≤ (ε ^ q)⁻¹ := one_le_inv_iff₀.mpr ⟨pow_pos hε q, pow_le_one₀ hε.le hε₁⟩
  have hK5 : ε ^ (K + 5) ≤ ε ^ K := pow_le_pow_of_le_one hε.le hε₁ (Nat.le_add_right _ _)
  have h5 : ε ^ (K + 5) ≤ 1 / 16 := by
    refine (pow_le_pow_of_le_one hε.le hε₁ (by omega : 2 ≤ K + 5)).trans ?_
    exact (pow_le_pow_left₀ hε.le hε₄ 2).trans (by norm_num)
  let β' := β + outerExactShift v
  let z₁ : Z := ((β', u), (ε, α, L, 0, 0))
  let z₀ : Z := ((β, 0), (ε, 0, L, 0, 0))
  have hβ' : ‖β'‖ ≤ 2 * (ε ^ q)⁻¹ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_outerExactShift_apply]
    linarith only [hβ, hv, h5, hq1]
  have hv₁ : |v.1.1| ≤ 1 / 16 := ((norm_fst_le v.1).trans (norm_fst_le v)).trans (hv.trans h5)
  have hRv : 2 / 3 ≤ β'.2.1.1.1 := by
    change 2 / 3 ≤ β.2.1.1.1 + v.1.1
    linarith only [hR, (abs_le.mp hv₁).1]
  have hd' : β'.1.1.1.1 = β.1.1.1.1 := add_zero _
  have hseg {z : Z} (hz : z ∈ segment ℝ z₀ z₁) :
      ContDiffAt ℝ ∞ (outerSlowJointCoefficients Ω) z ∧
        ‖iteratedFDeriv ℝ 1 (outerSlowJointCoefficients Ω) z‖ ≤ (ε ^ K)⁻¹ := by
    obtain ⟨θ₁, θ₂, k₁, k₂, k₁₂, rfl⟩ := hz
    have k₂₁ : θ₂ ≤ 1 := by linarith only [k₁, k₁₂]
    have k₁₁ : θ₁ ≤ 1 := by linarith only [k₂, k₁₂]
    let γ := θ₁ • β + θ₂ • β'
    have he : θ₁ • z₀ + θ₂ • z₁ = ((γ, θ₂ • u), (ε, θ₂ * α, L, 0, 0)) := by
      have h₃ (r : ℝ) : θ₁ * r + θ₂ * r = r := by rw [← add_mul, k₁₂, one_mul]
      refine Prod.ext (Prod.ext rfl ?_) (Prod.ext (h₃ ε) (Prod.ext ?_ (Prod.ext (h₃ L)
        (Prod.ext (h₃ 0) (h₃ 0)))))
      · change θ₁ • (0 : Vec) + θ₂ • u = _
        rw [smul_zero, zero_add]
      · change θ₁ * 0 + θ₂ * α = θ₂ * α
        rw [mul_zero, zero_add]
    have hγ : ‖γ‖ ≤ 4 * (ε ^ q)⁻¹ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg k₁, Real.norm_of_nonneg k₂]
      have h₁ := mul_le_mul k₁₁ hβ (norm_nonneg _) zero_le_one
      have h₂ := mul_le_mul k₂₁ hβ' (norm_nonneg _) zero_le_one
      linarith only [h₁, h₂, hq1]
    have hsα : |θ₂ * α| ≤ ε ^ K := by
      rw [abs_mul, abs_of_nonneg k₂]
      exact (mul_le_of_le_one_left (abs_nonneg _) k₂₁).trans (hα.trans hK5)
    have hsu : ‖θ₂ • u‖ ≤ ε ^ K := by
      rw [norm_smul, Real.norm_of_nonneg k₂]
      exact (mul_le_of_le_one_left (norm_nonneg _) k₂₁).trans (hu.trans hK5)
    have hdγ : 1 / 2 ≤ γ.1.1.1.1 := by
      change 1 / 2 ≤ θ₁ * β.1.1.1.1 + θ₂ * β'.1.1.1.1
      rw [hd', ← add_mul, k₁₂, one_mul]
      exact hd
    have hRγ : 2 / 3 ≤ γ.2.1.1.1 := by
      change 2 / 3 ≤ θ₁ * β.2.1.1.1 + θ₂ * β'.2.1.1.1
      have h₁ := mul_le_mul_of_nonneg_left hR k₁
      have h₂ := mul_le_mul_of_nonneg_left hRv k₂
      linarith only [h₁, h₂, k₁₂, k₁]
    rw [he]
    obtain ⟨-, h₂, h₃⟩ := hpt hε hεm₁ hsα hL hγ hdγ hRγ hsu
    exact ⟨h₂, (h₃ 1 (by omega)).1⟩
  obtain ⟨h₁, -, h₃⟩ := hpt hε hεm₁ (hα.trans hK5) hL (hβ'.trans (by linarith only [hq1]))
    (hd'.symm ▸ hd) hRv (hu.trans hK5)
  refine ⟨h₁, fun n hn => (h₃ n (by omega)).2, ?_⟩
  have hdist : ‖z₁ - z₀‖ ≤ 2 * ε ^ (K + 5) := by
    have hp : 0 ≤ 2 * ε ^ (K + 5) := by positivity
    have hp' : ε ^ (K + 5) ≤ 2 * ε ^ (K + 5) := by linarith only [hp]
    refine norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨?_, ?_⟩, norm_prod_le_iff.mpr ⟨?_,
      norm_prod_le_iff.mpr ⟨?_, norm_prod_le_iff.mpr ⟨?_, norm_prod_le_iff.mpr ⟨?_, ?_⟩⟩⟩⟩⟩
    · change ‖β + outerExactShift v - β‖ ≤ _
      rw [add_sub_cancel_left, norm_outerExactShift_apply]
      exact hv.trans hp'
    · change ‖u - 0‖ ≤ _
      rw [sub_zero]
      exact hu.trans hp'
    · change ‖ε - ε‖ ≤ _
      rwa [sub_self, norm_zero]
    · change ‖α - 0‖ ≤ _
      rw [sub_zero]
      exact hα.trans hp'
    · change ‖L - L‖ ≤ _
      rwa [sub_self, norm_zero]
    all_goals
      change ‖(0 : ℝ) - 0‖ ≤ _
      rwa [sub_self, norm_zero]
  have hmain := norm_iteratedFDeriv_sub_le_of_segment (f := outerSlowJointCoefficients Ω) 0
    (fun z hz => (hseg hz).1) (fun z hz => (hseg hz).2)
  have he : ‖outerSlowJointCoefficients Ω z₁ - outerSlowJointCoefficients Ω z₀‖ ≤
      (ε ^ K)⁻¹ * ‖z₁ - z₀‖ := by
    refine le_trans (le_of_eq ?_) hmain
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    rw [← map_sub, LinearIsometryEquiv.norm_map]
  refine (he.trans (mul_le_mul_of_nonneg_left hdist (by positivity))).trans ?_
  calc (ε ^ K)⁻¹ * (2 * ε ^ (K + 5)) = (2 * ε) * ε ^ 4 := by
        rw [pow_add]
        field_simp
    _ ≤ 1 * ε ^ 4 := mul_le_mul_of_nonneg_right (by linarith only [hε₄]) (by positivity)
    _ = _ := one_mul _

end NLW
