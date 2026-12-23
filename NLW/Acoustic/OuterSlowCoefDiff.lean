module

public import NLW.Acoustic.OuterSlowCoefPoint
public import NLW.Acoustic.OuterSlowFlatJet
public import NLW.Acoustic.OuterExactPoint
import all NLW.Acoustic.OuterExactPoint
import all NLW.Acoustic.OuterDampingComposition
import all NLW.Acoustic.FinitePhysicalMixedTame
import NLW.Acoustic.BaseFamilyOuterPrefixComposition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The coefficients of an almost flat graph against those of the flat graph

(6.9) (Section 6.3) on the slow disks, at one point. If the geometric entries of the background and
their words differ from those of a flat graph by at most a large power of `ε`, and `α` is at most
this power, the words of the coefficients differ from those for the flat geometry and `α = 0` by a
prescribed power of `ε`. This is for small `ε`, `|L| ≤ 1`, words of polynomial size in `ε⁻¹`, height
speed at least `1 / 2` and velocity at least `2 / 3`.
-/

public section

open Set
open scoped ContDiff Topology

namespace NLW

local notation "Vec" => Fin 6 → ℝ
local notation "Bg" => FiniteAcousticBackground
local notation "MixedLetter" => AcousticMixedLetter
local notation "Z" => FiniteAcousticPoint × (ℝ × ℝ × ℝ × ℝ × ℝ)

/-- The words of the point and the constant parameters. -/
private noncomputable def paramWord (b : List MixedLetter → Bg) (c : ℝ × ℝ × ℝ × ℝ × ℝ)
    (w : List MixedLetter) : Z := ((b w, 0), if w = [] then c else 0)

/-- The derivatives at fixed parameters are values of the joint derivatives. -/
private theorem iteratedFDeriv_freeze {E E' G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : E × E' → G} {p : E} {c : E'} (h : ContDiffAt ℝ ∞ F (p, c)) (n : ℕ) (v : Fin n → E) :
    iteratedFDeriv ℝ n (fun q => F (q, c)) p v = iteratedFDeriv ℝ n F (p, c) fun i => (v i, 0) := by
  let L : E →L[ℝ] E × E' := ContinuousLinearMap.inl ℝ E E'
  let a : E × E' := (0, c)
  have hshift (q : E) : L q + a = (q, c) := Prod.ext (add_zero q) (zero_add c)
  obtain ⟨U₀, hU₀, hF₀⟩ := (h.of_le (by exact_mod_cast le_top) : ContDiffAt ℝ n F (p, c)).contDiffOn
    le_rfl (by simp)
  obtain ⟨U, hUU, hU, hpU⟩ := mem_nhds_iff.mp hU₀
  have hF := hF₀.mono hUU
  let V : Set (E × E') := (fun z => z + a) ⁻¹' U
  have hV : IsOpen V := hU.preimage (continuous_id.add continuous_const)
  have hp : L p ∈ V := by
    change L p + a ∈ U
    rwa [hshift]
  have hg : ContDiffOn ℝ n (fun z => F (z + a)) V :=
    hF.comp (contDiff_id.add contDiff_const).contDiffOn (fun _ h => h)
  have he := L.iteratedFDerivWithin_comp_right hg hV.uniqueDiffOn
    (hV.preimage L.continuous).uniqueDiffOn hp (i := n) le_rfl
  rw [iteratedFDerivWithin_of_isOpen _ (hV.preimage L.continuous) hp,
    iteratedFDerivWithin_of_isOpen _ hV hp, iteratedFDeriv_comp_add_right n a (L p), hshift] at he
  have hfun : (fun z => F (z + a)) ∘ L = fun q => F (q, c) :=
    funext fun q => congrArg F (hshift q)
  rw [hfun] at he
  rw [he]
  rfl

/-- A composition word at fixed parameters is a composition word of the joint function. -/
private theorem pointWord_eq_chain {Ω : ℝ × ℝ} {ε a L : ℝ} {b : List MixedLetter → Bg}
    (h : ContDiffAt ℝ ∞ (outerSlowJointCoefficients Ω) ((b [], 0), (ε, a, L, 0, 0)))
    (w : List MixedLetter) : outerExactPointWord .outgoing ε a L Ω b w =
      dampingChain (outerSlowJointCoefficients Ω) (paramWord b (ε, a, L, 0, 0)) w := by
  unfold outerExactPointWord dampingChain
  refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
  have hpos := (mixedChainTerm_order w hp).2
  refine (iteratedFDeriv_freeze h p.arity fun i => (b (p.word i), 0)).trans ?_
  have h₀ : paramWord b (ε, a, L, 0, 0) [] = ((b [], 0), (ε, a, L, 0, 0)) := by
    change (_, ite _ _ _) = _
    rw [ite_eq_left rfl]
  rw [h₀]
  refine congrArg _ (funext fun i => ?_)
  change _ = (_, ite _ _ _)
  rw [ite_eq_right (List.ne_nil_of_length_pos (hpos i))]

/-- (6.9) on the slow disks, the reduction at one point. For every order `M` and all powers `q`, `a`
there are `N`, `ε₀` such that, for `ε < ε₀`, `|α| ≤ ε ^ N`, `|L| ≤ 1` and a background whose words
through order `M` are at most `ε ^ (-q)`, with height speed at least `1 / 2`, velocity at least `2 /
3`, and words within `ε ^ N` of those of its flat part, the coefficient words at zero difference,
without damping and shift, are within `ε ^ a` of those of the flat part at `α = 0`. -/
theorem exists_outerSlow_pointWord_sub (Ω : ℝ × ℝ) (M q a : ℕ) :
    ∃ (N : ℕ) (ε₀ : ℝ), 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ ∀ {ε α L : ℝ} {b : List MixedLetter → Bg},
      0 < ε → ε < ε₀ → |α| ≤ ε ^ N → |L| ≤ 1 → (∀ w, w.length ≤ M → ‖b w‖ ≤ (ε ^ q)⁻¹) →
      1 / 2 ≤ (b []).1.1.1.1 → 2 / 3 ≤ (b []).2.1.1.1 →
      (∀ w, w.length ≤ M → ‖b w - outerSlowFlatWord b w‖ ≤ ε ^ N) → ∀ w, w.length ≤ M →
      ‖outerExactPointWord .outgoing ε α L Ω b w -
        outerExactPointWord .outgoing ε 0 L Ω (outerSlowFlatWord b) w‖ ≤ ε ^ a := by
  obtain ⟨K, ε₁, hε₁, hε₁₂, hpt⟩ := exists_outerSlow_point_bounds Ω (M + 1) q
  let c₀ : ℝ := mixedCompositionCount M * ((M + 1) * 2 ^ M)
  have hc₀ : 0 ≤ c₀ := mul_nonneg (mixedCompositionCount_nonneg M) (by positivity)
  let N := K + (q + 2) * M + a + 1
  refine ⟨N, min ε₁ (1 / (c₀ + 1)), by positivity, (min_le_left _ _).trans hε₁₂, ?_⟩
  intro ε α L b hε hεm hα hL hb hd hR hnear w hw
  have hεm₁ := hεm.trans_le (min_le_left _ _)
  have hε₂ : ε ≤ 1 / 2 := hεm₁.le.trans hε₁₂
  have hε1 : ε ≤ 1 := hε₂.trans (by norm_num)
  have hεc : ε * (c₀ + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp
    (hεm.trans_le (min_le_right _ _)).le
  have hNK : ε ^ N ≤ ε ^ K := pow_le_pow_of_le_one hε.le hε1 (by omega)
  have hN₁ : ε ^ N ≤ 1 := pow_le_one₀ hε.le hε1
  have hN₀ : 0 ≤ ε ^ N := by positivity
  have hq1 : 1 ≤ (ε ^ q)⁻¹ := one_le_inv_iff₀.mpr ⟨pow_pos hε q, pow_le_one₀ hε.le hε1⟩
  have hinv : 2 ≤ ε⁻¹ := by
    rw [le_inv_comm₀ zero_lt_two hε]
    simpa using hε₂
  have hP : 4 * (ε ^ q)⁻¹ ≤ (ε ^ (q + 2))⁻¹ := by
    rw [pow_add, mul_inv, mul_comm 4, ← inv_pow ε 2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ zero_le_two hinv 2
  set P := (ε ^ (q + 2))⁻¹ with hPdef
  have hP₁ : 1 ≤ P := by linarith only [hP, hq1]
  have hP₀ : 0 ≤ P := zero_le_one.trans hP₁
  have hbf (p : List MixedLetter) (hp : p.length ≤ M) : ‖outerSlowFlatWord b p‖ ≤ 2 * (ε ^ q)⁻¹ :=
    (norm_outerSlowFlatWord_le b p).trans (by linarith only [hb p hp, hq1])
  have hflat : (outerSlowFlatWord b []).1.1.1.1 = 1 ∧ (outerSlowFlatWord b []).2 = (b []).2 := by
    rw [outerSlowFlatWord_nil]
    exact ⟨zero_add _, outerSlowFlatten_snd _⟩
  have hnil (p : List MixedLetter → Bg) (s : ℝ) :
      paramWord p (ε, s, L, 0, 0) [] = ((p [], 0), (ε, s, L, 0, 0)) := by
    change (_, ite _ _ _) = _
    rw [ite_eq_left rfl]
  have hu0 : ‖(0 : Vec)‖ ≤ ε ^ K := by
    rw [norm_zero]
    positivity
  have hseg {z : Z} (hz : z ∈ segment ℝ (paramWord (outerSlowFlatWord b) (ε, 0, L, 0, 0) [])
      (paramWord b (ε, α, L, 0, 0) [])) : ContDiffAt ℝ ∞ (outerSlowJointCoefficients Ω) z ∧
        ∀ n ≤ M + 1, ‖iteratedFDeriv ℝ n (outerSlowJointCoefficients Ω) z‖ ≤ (ε ^ K)⁻¹ := by
    obtain ⟨θ₁, θ₂, k₁, k₂, k₁₂, rfl⟩ := hz
    have k₂₁ : θ₂ ≤ 1 := by linarith only [k₁, k₁₂]
    let β := θ₁ • outerSlowFlatWord b [] + θ₂ • b []
    have he : θ₁ • paramWord (outerSlowFlatWord b) (ε, 0, L, 0, 0) [] +
        θ₂ • paramWord b (ε, α, L, 0, 0) [] = ((β, 0), (ε, θ₂ * α, L, 0, 0)) := by
      rw [hnil, hnil]
      have h₃ (r : ℝ) : θ₁ * r + θ₂ * r = r := by rw [← add_mul, k₁₂, one_mul]
      refine Prod.ext (Prod.ext rfl ?_) (Prod.ext (h₃ ε) (Prod.ext ?_ (Prod.ext (h₃ L)
        (Prod.ext (h₃ 0) (h₃ 0)))))
      · change θ₁ • (0 : Vec) + θ₂ • (0 : Vec) = 0
        rw [smul_zero, smul_zero, add_zero]
      · change θ₁ * 0 + θ₂ * α = θ₂ * α
        rw [mul_zero, zero_add]
    have hβ : ‖β‖ ≤ 4 * (ε ^ q)⁻¹ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg k₁, Real.norm_of_nonneg k₂]
      have h₁ := mul_le_mul_of_nonneg_left (hbf [] (Nat.zero_le _)) k₁
      have h₂ := mul_le_mul_of_nonneg_left (hb [] (Nat.zero_le _)) k₂
      have h₃ := mul_le_mul_of_nonneg_right k₂₁ (zero_le_one.trans hq1)
      have h₄ := mul_le_mul_of_nonneg_right (show θ₁ ≤ 1 by linarith only [k₂, k₁₂])
        (zero_le_one.trans hq1)
      linarith only [h₁, h₂, h₃, h₄, hq1]
    have hsα : |θ₂ * α| ≤ ε ^ K := by
      rw [abs_mul, abs_of_nonneg k₂]
      exact (mul_le_of_le_one_left (abs_nonneg _) k₂₁).trans (hα.trans hNK)
    have hd' : 1 / 2 ≤ β.1.1.1.1 := by
      change 1 / 2 ≤ θ₁ * (outerSlowFlatWord b []).1.1.1.1 + θ₂ * (b []).1.1.1.1
      rw [hflat.1]
      have := mul_le_mul_of_nonneg_left hd k₂
      linarith only [this, k₁, k₁₂]
    have hR' : 2 / 3 ≤ β.2.1.1.1 := by
      change 2 / 3 ≤ θ₁ * (outerSlowFlatWord b []).2.1.1.1 + θ₂ * (b []).2.1.1.1
      rw [hflat.2, ← add_mul, k₁₂, one_mul]
      exact hR
    rw [he]
    obtain ⟨-, h₂, h₃⟩ := hpt hε hεm₁ hsα hL hβ hd' hR' hu0
    exact ⟨h₂, fun n hn => (h₃ n hn).1⟩
  have hdiff (p : List MixedLetter) (hp : p.length ≤ M) :
      ‖paramWord b (ε, α, L, 0, 0) p - paramWord (outerSlowFlatWord b) (ε, 0, L, 0, 0) p‖ ≤
        ε ^ N := by
    refine norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨hnear p hp, ?_⟩, ?_⟩
    · change ‖(0 : Vec) - 0‖ ≤ _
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
  rw [pointWord_eq_chain (hnil b α ▸ hs₁.1), pointWord_eq_chain (hnil (outerSlowFlatWord b) 0 ▸ hs₀.1)]
  let x₀ : OuterTorus × UnitSphere :=
    (0, ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩)
  have hmain := norm_finiteAcousticCompositionJet_sub_le (f := outerSlowJointCoefficients Ω)
    (u := fun p _ _ => paramWord b (ε, α, L, 0, 0) p)
    (v := fun p _ _ => paramWord (outerSlowFlatWord b) (ε, 0, L, 0, 0) p) hD hP₁ hN₀ (low := M) (m := M)
    (by omega) (t := 0) (x := x₀) (fun i hi => hs₁.2 i (by omega))
    (fun i hi => (norm_iteratedFDeriv_sub_le_of_segment i (fun z hz => (hseg hz).1)
      (fun z hz => (hseg hz).2 (i + 1) (by omega))).trans
        (mul_le_mul_of_nonneg_left (hdiff [] (Nat.zero_le _)) hD))
    (fun p hp => ?_) (fun p hp => (hdiff p hp).trans hN₁) (fun p hp => hdiff p hp) w hw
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
    · exact (hbf p hp).trans (by linarith only [hP, hq1])
    change ‖ite _ _ _‖ ≤ _
    by_cases h : p = []
    · rw [ite_eq_left h]
      have hε' : |ε| ≤ 1 := by rwa [abs_of_pos hε]
      refine norm_prod_le_iff.mpr ⟨hε'.trans hP₁, norm_prod_le_iff.mpr ⟨norm_zero.le.trans hP₀,
        norm_prod_le_iff.mpr ⟨hL.trans hP₁, norm_prod_le_iff.mpr ⟨?_, ?_⟩⟩⟩⟩ <;>
        exact norm_zero.le.trans hP₀
    · rw [ite_eq_right h, norm_zero]
      exact hP₀

end NLW
