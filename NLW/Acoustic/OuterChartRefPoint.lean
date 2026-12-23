module

public import NLW.Acoustic.OuterChartRefWords
public import NLW.Acoustic.OuterExactPoint
import all NLW.Acoustic.OuterSlowCoefWords
import all NLW.Acoustic.OuterSlowPoint
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.BaseFamilyOuterPrefixScaling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The coefficient estimates at a point over a general graph

Section 6.3, (6.9), on the angular charts, in the form `OuterExactPointBounds .outgoing` which the
comparison on the sphere consumes at every point of the slab. The hypotheses are weighted word
estimates of scalar functions of the background near the point, polynomial bounds of the words of
the background, and the smallness of the residual.
-/

public section

open Filter Set Matrix
open scoped ContDiff Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "Vec" => Fin 6 → ℝ
local notation "Bg" => FiniteAcousticBackground
local notation "MixedLetter" => AcousticMixedLetter
local notation "ω" => mixedWordWeight

/-- Section 6.3, (6.9), at a point over a general graph, in the form `OuterExactPointBounds`. For
every order `M` there is a function `p₀`, and for `C₁ ≥ 0` there is a constant `C`, chosen before
the power `q`, the radius `ε ^ p` and the accuracy `ε ^ a`. For `p ≥ p₀ q` and `a ≥ 4` there are `N`
and `ε₀` as follows. Let `ε < ε₀`, `|α| ≤ ε ^ N`, `|L| ≤ 1`, `ε⁻¹ ≤ J`, `ε ^ 2 ≤ s ≤ 2` and `s₀ ≤
s`. Let `F` be a smooth background which satisfies `OuterChartRefGeometry` near the point `e`. At
`e` its words through order `M` are at most `ε ^ (-q)`, the height speed is in `[1 / 2, 4]`, the
velocity is at least `3 / 4` and the time coefficient `A` is in `[s / 2, 4]`. The normalized speed
and slopes of the graph, the derivatives of the multiplier and `A` belong to the class with constant
`C₁` and factor `ε ^ (1 / 2)`, the words of positive order of `A` have the factor `ε ^ (9 / 4)`,
those of the reaction are bounded by `C₁`, and the words of the forcing are at most `ε ^ (a + 1)`.
Then the bounds hold at `e` with the constant `C`, the lower bound `s / 8` of the time matrix, the
radius `ε ^ p` and the residual `ε ^ a`. -/
theorem exists_outerChartRef_pointBounds (Ω : ℝ × ℝ) (M : ℕ) :
    ∃ p₀ : ℕ → ℕ, ∀ C₁ ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ q : ℕ, ∀ p ≥ p₀ q, ∀ a ≥ 4, ∃ N : ℕ, ∃ ε₀ > (0 : ℝ),
      ∀ {ε α L J s s₀ : ℝ} {F : ℝ × E → Bg} {e : ℝ × E} {d₁ : ℝ × E → ℝ} {g₁ : Fin 3 → ℝ × E → ℝ},
      0 < ε → ε < ε₀ → |α| ≤ ε ^ N → |L| ≤ 1 → ε⁻¹ ≤ J → ε ^ 2 ≤ s → s ≤ 2 → s₀ ≤ s →
      ContDiff ℝ ∞ F → (∀ᶠ z in 𝓝 e, OuterChartRefGeometry (F z)) →
      let b := fun p ↦ dampingAmbientWord J F p e
      let lam := ε ^ (1 / 2 : ℝ)
      let tau := ε ^ (9 / 4 : ℝ)
      (∀ w, w.length ≤ M → ‖b w‖ ≤ (ε ^ q)⁻¹) →
      1 / 2 ≤ (F e).1.1.1.1 → (F e).1.1.1.1 ≤ 4 → 3 / 4 ≤ (F e).2.1.1.1 →
      s / 2 ≤ outerChartRefTimeOf ε (F e) → outerChartRefTimeOf ε (F e) ≤ 4 →
      OuterChartRefScalars J lam tau lam M ε C₁ (fun z ↦ outerChartRefTimeOf ε (F z))
        (fun z ↦ (F z).1.1.1.1) (fun z ↦ outerChartRefSlopeOf (F z)) (fun z ↦ (F z).1.2.1.1) d₁ g₁ e →
      OuterChartRefTame J lam tau tau M C₁ (fun z ↦ outerChartRefTimeOf ε (F z)) e →
      OuterChartRefTame J lam tau 1 M C₁ (fun z ↦ outerChartRefReactionOf ε (F z)) e →
      (∀ w, w.length ≤ M → |dampingAmbientWord J
        (fun z ↦ -(F z).1.1.1.1 * outerChartRefResidualOf L (F z)) w e| ≤ ε ^ (a + 1)) →
      OuterExactPointBounds .outgoing M C (s / 8) (ε ^ p)⁻¹ lam tau ε (ε ^ p)
        (ε ^ a) s₀ (6 * C₁ + 1) ε α L J Ω b := by
  choose K ε₁ hε₁₀ hε₁₄ hball using fun q ↦ exists_outerChartRef_ball Ω (M + 1) q
  refine ⟨fun q ↦ K q + 5 + q, fun C₁ hC₁ ↦ ?_⟩
  obtain ⟨C₂, hC₂, hflat⟩ := exists_outerChartRef_flat_words Ω M hC₁
  refine ⟨C₂ + 3, by positivity, fun q p hp a ha ↦ ?_⟩
  replace hp : K q + 5 + q ≤ p := hp
  replace hε₁₀ := hε₁₀ q
  replace hball := @hball q
  generalize K q = K at hp hball
  generalize ε₁ q = ε₁ at hε₁₀ hball
  obtain ⟨N, ε₂, hε₂₀, -, hsub⟩ := exists_outerChartRef_pointWord_sub Ω M q (a + 1)
  refine ⟨N + (K + 5), min ε₁ (min ε₂ (min (1 / 5) (1 / (16 * (C₁ + 1))))), by positivity, ?_⟩
  intro ε α L J s s₀ F e d₁ g₁ hε hεm hα hL hJ hs hs₂ hs₀ hF hgeo b lam tau hbq hd hd₄ hR hA hA₄ hS hAw
    hcw hrw
  have hεm₁ := hεm.trans_le (min_le_left _ _)
  have hεm₂ := hεm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hεm₃ := hεm.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε₅ : ε ≤ 1 / 5 := hεm₃.trans (min_le_left _ _)
  have hε₆ : (C₁ + 1) * ε ≤ 1 / 16 := by
    have h₁ := (le_div_iff₀ (by positivity : 0 < 16 * (C₁ + 1))).mp (hεm₃.trans (min_le_right _ _))
    linarith only [h₁]
  have hε₁ : ε ≤ 1 := hε₅.trans (by norm_num)
  have hpow {m n : ℕ} (h : m ≤ n) : ε ^ n ≤ ε ^ m := pow_le_pow_of_le_one hε.le hε₁ h
  have hαK : |α| ≤ ε ^ (K + 5) := hα.trans (hpow (Nat.le_add_left _ _))
  have hzero : ‖(0 : AcousticOuterFirstJet × AcousticOuterSecondJet)‖ ≤ ε ^ (K + 5) := by
    rw [norm_zero]
    positivity
  have hzero' : ‖(0 : Vec)‖ ≤ ε ^ (K + 5) := by
    rw [norm_zero]
    positivity
  -- The coefficients are smooth near the point.
  have hΦ : ∀ᶠ z in 𝓝 e, ContDiffAt ℝ ∞ (outerExactCoefficients .outgoing ε 0 L 0 0 Ω) (F z, 0) := by
    have hdom : (F e, (0 : Vec)) ∈ finiteAcousticPointDomain .outgoing ε 0 L 0 := by
      have h := (hball (α := 0) (β := F e) hε hεm₁ (by rw [abs_zero]; positivity) hL
        (hbq [] (Nat.zero_le _)) hd hR 0 0 hzero hzero').1
      rwa [map_zero, add_zero] at h
    have hcont : ContinuousAt (fun z ↦ ((F z, (0 : Vec)) : FiniteAcousticPoint)) e :=
      (hF.continuous.prodMk continuous_const).continuousAt
    have hop := isOpen_finiteAcousticPointDomain .outgoing hε.ne' 0 L 0
    filter_upwards [hcont.eventually (hop.mem_nhds hdom)] with z hz
    exact (contDiffOn_outerExactCoefficients (mode := .outgoing) (α := 0) (ℓ := L) (δ := 0) (γ := 0)
      (Ω := Ω) hε.ne' _ hz).contDiffAt (hop.mem_nhds hz)
  obtain ⟨w₁, w₂, w₃, w₄, w₅⟩ := hflat (L := L) (J := J) hε hε₁ hF hgeo hΦ hS hAw hcw
  let V := outerExactPointWord .outgoing ε 0 L Ω b
  let W := outerExactPointWord .outgoing ε α L Ω b
  have herr (w : List MixedLetter) (hw : w.length ≤ M) :
      ‖(W w).1 - (V w).1‖ ≤ ε ^ (a + 1) ∧ (∀ j, ‖(W w).2.1 j - (V w).2.1 j‖ ≤ ε ^ (a + 1)) ∧
        ‖(W w).2.2.1 - (V w).2.2.1‖ ≤ ε ^ (a + 1) ∧ ‖(W w).2.2.2 - (V w).2.2.2‖ ≤ ε ^ (a + 1) := by
    have h : ‖W w - V w‖ ≤ ε ^ (a + 1) := hsub (b := b) hε hεm₂ (hα.trans (hpow (Nat.le_add_right _ _))) hL
      hbq hd ((by norm_num : (2 : ℝ) / 3 ≤ 3 / 4).trans hR) w hw
    have h₂ := (norm_snd_le _).trans h
    have h₃ := (norm_snd_le _).trans h₂
    exact ⟨(norm_fst_le _).trans h, fun j ↦ (norm_le_pi_norm (W w - V w).2.1 j).trans
      ((norm_fst_le _).trans h₂), (norm_fst_le _).trans h₃, (norm_snd_le _).trans h₃⟩
  have hl : 0 < lam := Real.rpow_pos_of_pos hε _
  have hτ : 0 < tau := Real.rpow_pos_of_pos hε _
  have hl₁ : lam ≤ 1 := Real.rpow_le_one hε.le hε₁ (by norm_num)
  have hτ₁ : tau ≤ 1 := Real.rpow_le_one hε.le hε₁ (by norm_num)
  have hω (w : List MixedLetter) : 0 < ω lam tau w := mixedWordWeight_pos hl hτ w
  have hω₁ (w : List MixedLetter) : ω lam tau w ≤ 1 := mixedWordWeight_le_one hl hτ hl₁ hτ₁ w
  have hnat (n : ℕ) (r : ℝ) (hr : r ≤ n) : ε ^ n ≤ ε ^ r := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ hr
  have hδ₀ : 0 ≤ ε ^ (a + 1) := by positivity
  have hδ4 : ε ^ (a + 1) ≤ ε ^ 4 := hpow (by omega)
  have h4τ : ε ^ (a + 1) ≤ tau := hδ4.trans (hnat 4 _ (by norm_num))
  have h4l : ε ^ (a + 1) ≤ lam := hδ4.trans (hnat 4 _ (by norm_num))
  have h4₁ : ε ^ (a + 1) ≤ 1 := pow_le_one₀ hε.le hε₁
  -- A weighted bound after the change in `α`.
  have key {F' : Type} [NormedAddCommGroup F'] {x y : F'} {v c r : ℝ} (hv : 0 ≤ v) (hv₁ : v ≤ 1)
      (hy : v * ‖y‖ ≤ c * r) (hxy : ‖x - y‖ ≤ r) : v * ‖x‖ ≤ (c + 1) * r := by
    have hr : 0 ≤ r := (norm_nonneg _).trans hxy
    have h₁ : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := norm_le_norm_add_norm_sub' x y
    have h₂ := mul_le_mul_of_nonneg_left (h₁.trans (add_le_add_right hxy ‖y‖)) hv
    have h₃ := mul_le_of_le_one_left hr hv₁
    linarith only [h₂, h₃, hy]
  have hrotε (j : Fin 3) : ε * ‖(W []).2.1 (.inr j)‖ ≤ C₂ + 3 := by
    have h₁ : ‖(W []).2.1 (.inr j)‖ ≤ 2 * ε⁻¹ + C₂ + 1 := by
      have := norm_le_norm_add_norm_sub' ((W []).2.1 (.inr j)) ((V []).2.1 (.inr j))
      linarith only [this, w₃ j, (herr [] (Nat.zero_le _)).2.1 (.inr j), h4₁]
    calc ε * ‖(W []).2.1 (.inr j)‖ ≤ ε * (2 * ε⁻¹ + C₂ + 1) := mul_le_mul_of_nonneg_left h₁ hε.le
      _ = 2 + ε * (C₂ + 1) := by field_simp; ring
      _ ≤ 2 + 1 * (C₂ + 1) := by
        have := mul_le_mul_of_nonneg_right hε₁ (by positivity : 0 ≤ C₂ + 1)
        linarith only [this]
      _ = _ := by ring
  have hr : ε ^ p ≤ ε ^ (K + 5) := hpow (by omega)
  have hΛ {n : ℕ} (hn : n ≤ p) : (ε ^ n)⁻¹ ≤ (ε ^ p)⁻¹ := inv_anti₀ (pow_pos hε p) (hpow hn)
  have hb₀ := hball (β := F e) hε hεm₁ hαK hL (hbq [] (Nat.zero_le _)) hd hR
  have hslope (j : Fin 3) : |outerChartRefSlopeOf (F e) j| ≤ C₁ * ε ^ 2 := by
    have h₁ : outerChartRefSlopeOf (F e) j = ε ^ 2 * g₁ j e := (hS.slope_eq j).self_of_nhds
    rw [h₁, abs_mul, abs_of_nonneg (sq_nonneg ε), mul_comm]
    exact mul_le_mul_of_nonneg_right (hS.slope j).value (sq_nonneg ε)
  have hspeed : |(F e).1.1.1.1| ≤ 4 := abs_le.mpr ⟨by linarith only [hd], hd₄⟩
  have hmp (v : AcousticOuterFirstJet × AcousticOuterSecondJet) (u : Fin 6 → ℝ) (hv : ‖v‖ ≤ ε ^ p)
      (hu : ‖u‖ ≤ ε ^ p) := outerChartRef_mass_principal (α := α) (Ω := Ω) (K := C₁)
    (p := (F e + outerExactShift v, u)) hε hε₅ hs hs₂ hgeo.self_of_nhds hA hA₄ hC₁
    (by linarith only [hε₆, hε]) hslope (by
      change |(F e).1.1.1.1 + 0| ≤ 4
      rwa [add_zero]) hspeed (hb₀ v u (hv.trans hr) (hu.trans hr)).2.2
  have hJ₀ : 0 < J := (inv_pos.mpr hε).trans_le hJ
  refine ⟨fun w hw ↦ (hbq w hw).trans (hΛ (by omega)), fun w hw₀ hw ↦ ?_, fun j w hw₀ hw ↦ ?_,
    fun w hw ↦ ?_, fun j ↦ ?_, hrotε, fun w hw ↦ ?_,
    fun v u hv hu ↦ (hb₀ v u (hv.trans hr) (hu.trans hr)).1,
    fun v u hv hu i hi ↦ ((hb₀ v u (hv.trans hr) (hu.trans hr)).2.1 i hi).trans (hΛ (by omega)),
    fun v u hv hu ↦ (hmp v u hv hu).1, fun v u hv hu ↦ principal_mono hs₀ (hmp v u hv hu).2⟩
  · refine (key (hω w).le (hω₁ w) (w₁ w hw₀ hw) ((herr w hw).1.trans h4τ)).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith only) hτ.le
  · refine (key (hω w).le (hω₁ w) (w₂ j w hw₀ hw) (((herr w hw).2.1 j).trans h4l)).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith only) hl.le
  · have h₂ : ‖outgoingScaleMat ε (W w).2.2.1 - outgoingScaleMat ε (V w).2.2.1‖ ≤ 1 := by
      rw [← map_sub]
      refine (norm_outgoingScaleMat_le hε hε₁ _).trans ?_
      calc _ ≤ ε⁻¹ * ε ^ (a + 1) := mul_le_mul_of_nonneg_left (herr w hw).2.2.1 (by positivity)
        _ = ε ^ a := by
          rw [pow_succ]
          field_simp
        _ ≤ 1 := pow_le_one₀ hε.le hε₁
    exact (key (c := C₂) (hω w).le (hω₁ w) ((w₄ w hw).trans_eq (mul_one _).symm) h₂).trans
      (by linarith only)
  · exact (mul_le_mul_of_nonneg_right (inv_le_of_inv_le₀ hε hJ) (norm_nonneg _)).trans (hrotε j)
  · have h₁ := (w₅ w hw).trans (hrw w hw)
    have := norm_le_norm_add_norm_sub' (W w).2.2.2 (V w).2.2.2
    calc _ ≤ 2 * ε ^ (a + 1) := by linarith only [this, h₁, (herr w hw).2.2.2]
      _ = (2 * ε) * ε ^ a := by ring
      _ ≤ 1 * ε ^ a := mul_le_mul_of_nonneg_right (by linarith only [hε₅]) (by positivity)
      _ = _ := one_mul _

end NLW
