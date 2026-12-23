module

public import NLW.Acoustic.OuterSlowStartClose
import NLW.Acoustic.OuterSlowStartFirst
import NLW.Acoustic.OuterOverlapShort
import NLW.Acoustic.OuterSlowPotentialWords
import NLW.Acoustic.OuterFinalWords
import all NLW.Acoustic.OuterSlowPieces
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.OuterExactModelCurrent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The handover from the transition to the slow solution over one disk

Section 6.3 (the comparison on overlaps). A slow solution starts at `s = ε² Rs` from the traces of a
potential which satisfies the leading equation up to a high power of `ε` and depends on the angles
only at high order there. Then the slow potential and this potential are equal up to a prescribed
power of `ε`, in all words of a fixed order, on the graph `s = ε² R₀`, `R₀ > Rs`. The energy
estimate starts at a graph shortly after `s = ε² Rs`, since the slow potential is defined for later
slow times only. -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "MixedLetter" => AcousticMixedLetter

/-- What is used about the potential `ref` of the transition at the points of the graphs `ε² Rs ≤ t ≤ ε² R₁` over the
disk of slow radius `35 / 2` about `p`: the graphs are simple up to `ε ^ N` in the words through order `n`; the bounds
`OuterOverlapSide` with the constant `Λ₁` and residual at most `ε ^ N`; the words through order `n` are at most
`ε ^ (-q)`; and on the graph `t = ε² Rs` the potential and twice its height derivative are `Gi` and `Ri` up to `ε ^ N`.
-/
structure OuterSlowStartLayer (ε J c₀ ℓ Λ₁ Rs R₁ : ℝ) (n q N : ℕ) (Ω : Angles) (height ref : Phys → ℝ) (Ri Gi : Space → ℝ)
    (p : UnitSphere) : Prop where
  flat : ∀ t ∈ Icc (ε ^ 2 * Rs) (ε ^ 2 * R₁), ∀ (θ : Angles) (y : UnitSphere), ε * J * ‖(y : Space) - p‖ < 35 / 2 →
    OuterChartRefFlatHeight ε c₀ J n N height t θ y
  side : ∀ t ∈ Icc (ε ^ 2 * Rs) (ε ^ 2 * R₁), ∀ (θ : Angles) (y : UnitSphere), ε * J * ‖(y : Space) - p‖ < 35 / 2 →
    OuterOverlapSide (ε * J) (ε ^ 2 * ℓ) (ε⁻¹ • Ω) Λ₁ (ε ^ N) height ref (t, (θ, (y : Space)))
  word : ∀ t ∈ Icc (ε ^ 2 * Rs) (ε ^ 2 * R₁), ∀ (θ : Angles) (y : UnitSphere), ε * J * ‖(y : Space) - p‖ < 35 / 2 →
    ∀ v : List MixedLetter, v.length ≤ n →
      ‖dampingAmbientWord J ref v (height (t, (θ, (y : Space))), (θ, (y : Space)))‖ ≤ (ε ^ q)⁻¹
  potential : ∀ (θ : Angles) (y : UnitSphere), ε * J * ‖(y : Space) - p‖ < 35 / 2 →
    |ref (height (ε ^ 2 * Rs, (θ, (y : Space))), (θ, (y : Space))) - Gi y| ≤ ε ^ N
  velocity : ∀ (θ : Angles) (y : UnitSphere), ε * J * ‖(y : Space) - p‖ < 35 / 2 →
    |2 * fderiv ℝ ref (height (ε ^ 2 * Rs, (θ, (y : Space))), (θ, (y : Space))) (1, (0, 0), 0) - Ri y| ≤ ε ^ N

private theorem eventually_mul_le (c : ℝ) : ∀ᶠ ε : ℝ in 𝓝[>] 0, c * ε ≤ 1 := by
  have h : Tendsto (fun ε : ℝ ↦ c * ε) (𝓝[>] 0) (𝓝 (c * 0)) :=
    (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact h.eventually (ge_mem_nhds (by rw [mul_zero]; exact one_pos))

/-- Section 6.3, the handover over one disk. The order `m`, the exponent `q ≥ 3 m + 7` of the
polynomial bounds, the accuracy `A`, the constants `Λ₁`, `C₀`, `Γ`, `1 ≤ Rs < R₀` and the
frequencies `Ω` are fixed. Then there is an exponent `N`, and for all small `ε` and all `J > 0` with
`ε J ≥ 9` the following holds. Let the height be smooth and periodic with nonzero derivative in `t`,
and let the smooth periodic function `ref` have the properties `OuterSlowStartLayer` over the disk
of slow radius `35 / 2` about `p` up to `t = ε² (R₀ + 1)`. Let a slow solution on `[ε² Rs, 3 / 2 +
ε²]` start from `Ri`, `Gi` over an open set which contains this disk, with its bounds through order
`m + 2`, and with `|Gi| ≤ 1`. Let `Gs` be a periodic function of class `C ^ (m + 3)`, independent of
the angles, which is the slow potential near the points of this disk at the interior slow times.
Then the words through order `m` of `ref - Gs` are at most `ε ^ A` on the graph `t = ε² R₀` over
`p`. -/
theorem exists_outerSlowStart_core (m q A : ℕ) (hq : 3 * (m + 2) + 1 ≤ q) {Λ₁ C₀ Γ Rs R₀ : ℝ} (hΛ₁ : 0 ≤ Λ₁) (hC₀ : 0 ≤ C₀) (hΓ : 0 ≤ Γ)
    (hRs : 1 ≤ Rs) (hR : Rs < R₀) (Ω : Angles) : ∃ N : ℕ, ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {J ℓ c₀ : ℝ} {k : ℕ} {p : UnitSphere} {D : Set UnitSphere} {Ri Gi : Space → ℝ} {V P : ℝ × Space → ℝ} {height ref Gs : Phys → ℝ},
      0 < J → 9 ≤ ε * J → ContDiff ℝ ∞ height → (∀ z, dampingAmbientWord J height [none] z ≠ 0) → ContDiff ℝ ∞ ref →
      ContDiff ℝ (m + 2 + 1 : ℕ) Gs → DampingPeriodic height → DampingPeriodic ref → DampingPeriodic Gs →
      OuterSlowSolution ε c₀ ℓ (ε * J) (ε ^ 2 * Rs) (3 / 2 + ε ^ 2) k D Ri Gi V P →
      OuterSlowBounds ε Γ c₀ C₀ Rs (ε * J) (ε ^ 2 * Rs) (3 / 2 + ε ^ 2) (m + 2) D V P → 1 ≤ k → IsOpen D →
      (∀ y : UnitSphere, ε * J * ‖(y : Space) - p‖ < 35 / 2 → y ∈ D ∧ |Gi (y : Space)| ≤ 1) →
      (∀ (κ : ℝ) (θ θ' : Angles) (x : Space), Gs (κ, (θ, x)) = Gs (κ, (θ', x))) →
      (∀ κ, roundSlowPacketTime ε c₀ κ ∈ Ioo (ε ^ 2 * Rs) (3 / 2 + ε ^ 2) → ∀ (θ : Angles) (y : UnitSphere),
        ε * J * ‖(y : Space) - p‖ < 35 / 2 → OuterSlowStartNear ε c₀ P Gs κ θ y) →
      OuterSlowStartLayer ε J c₀ ℓ Λ₁ Rs (R₀ + 1) (m + 2) q N Ω height ref Ri Gi p →
      ∀ v : List MixedLetter, v.length ≤ m → ∀ θ : Angles,
        ‖dampingAmbientWord J (fun z ↦ ref z - Gs z) v (height (ε ^ 2 * R₀, (θ, (p : Space))), (θ, (p : Space)))‖ ≤ ε ^ A := by
  let Λ := max Λ₁ (9 * Γ / 4)
  have hΛ : 0 ≤ Λ := hΛ₁.trans (le_max_left _ _)
  obtain ⟨A₀, e₁, he₁, hdiff⟩ := exists_outerOverlap_difference m q Λ hΛ A
  obtain ⟨A₂, e₂, he₂, hfirst⟩ := exists_outerSlowStart_first (q + 1) A₀
  let A₃ := A₂ + q + 1
  let N := A₀ + A₃ + 6
  let K := 1 + 9 * Γ / 4
  have hK : 0 ≤ K := by positivity
  have hRR : 0 < R₀ - Rs := sub_pos.mpr hR
  refine ⟨N, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT he₁, Ioo_mem_nhdsGT he₂, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 16),
    eventually_mul_le (16 * (|Ω.1| + |Ω.2|)), eventually_mul_le (C₀ + 4), eventually_mul_le (5 + 2 * K),
    eventually_mul_le (R₀ - Rs)⁻¹, eventually_mul_le (R₀ + 2), eventually_velocity hC₀ hRs]
    with ε hεe₁ hεe₂ hε₁₆ hεΩ hεC hεK hεR hεR₀ hvel
  intro J ℓ c₀ k p D Ri Gi V P height ref Gs hJ hQ hh hrate href hGs hhp hrefp hGsp hsol hbd hk hD hdisk hGsa hnear hL v hv θ
  have hε : 0 < ε := hεe₁.1
  have hε₁ : ε ≤ 1 := hε₁₆.2.le.trans (by norm_num)
  have hε2 : 0 < ε ^ 2 := pow_pos hε 2
  have hpow {i j : ℕ} (h : i ≤ j) : ε ^ j ≤ ε ^ i := pow_le_pow_of_le_one hε.le hε₁ h
  have hinv {i j : ℕ} (h : i ≤ j) : (ε ^ i)⁻¹ ≤ (ε ^ j)⁻¹ := inv_anti₀ (pow_pos hε _) (hpow h)
  have hRs₀ : 0 < Rs := zero_lt_one.trans_le hRs
  have hR₀ : 0 < R₀ := hRs₀.trans hR
  have hεR' : ε ≤ R₀ - Rs := by rwa [inv_mul_le_iff₀ hRR, mul_one] at hεR
  -- The graph on which the estimate starts.
  let a₀ := ε ^ 2 * Rs
  let a := a₀ + ε ^ A₃
  let b := ε ^ 2 * (R₀ + 1)
  have ha₀ : 0 < a₀ := mul_pos hε2 hRs₀
  have ha₀' : ε ^ 2 ≤ a₀ := le_mul_of_one_le_right hε2.le hRs
  have hA₃ : 0 < ε ^ A₃ := pow_pos hε _
  have hA₃' : ε ^ A₃ ≤ ε ^ 2 * (R₀ - Rs) := by
    have h₁ : ε ^ A₃ ≤ ε ^ 2 * ε := by
      rw [← pow_succ]
      exact hpow (by simp only [A₃]; omega)
    exact h₁.trans (mul_le_mul_of_nonneg_left hεR' hε2.le)
  have hb₁ : b ≤ 1 := by
    have h₁ : ε ^ 2 ≤ ε := pow_le_of_le_one hε.le hε₁ two_ne_zero
    calc b ≤ ε * (R₀ + 1) := mul_le_mul_of_nonneg_right h₁ (by positivity)
      _ ≤ (R₀ + 2) * ε := by linarith only [hε]
      _ ≤ 1 := hεR₀
  have hab : ε ^ 2 ≤ b - a := by
    simp only [a, b, a₀]
    linarith only [hA₃']
  have haR : ε ^ 2 * R₀ ∈ Icc a b := by
    simp only [a, b, a₀]
    exact ⟨by linarith only [hA₃'], by linarith only [hε2]⟩
  have hsub {t : ℝ} (ht : t ∈ Icc a b) : t ∈ Icc (ε ^ 2 * Rs) (ε ^ 2 * (R₀ + 1)) := ⟨(le_add_of_nonneg_right hA₃.le).trans ht.1, ht.2⟩
  have hsub' {t : ℝ} (ht : t ∈ Icc a₀ a) : t ∈ Icc (ε ^ 2 * Rs) (ε ^ 2 * (R₀ + 1)) :=
    ⟨ht.1, ht.2.trans (by linarith only [hab, hε2])⟩
  have h17 {y : UnitSphere} (hy : ε * J * ‖(y : Space) - p‖ < 17) : ε * J * ‖(y : Space) - p‖ < 35 / 2 := hy.trans (by norm_num)
  -- The slow time of the points of the graphs.
  have hNA₃ : ε ^ N ≤ ε ^ A₃ / 2 := by
    have h₁ : ε ^ N ≤ ε ^ A₃ * ε := by
      rw [← pow_succ]
      exact hpow (by simp only [N]; omega)
    have h₂ := mul_le_mul_of_nonneg_left hε₁₆.2.le hA₃.le
    linarith only [h₁, h₂, hA₃]
  have htime {t : ℝ} (ht : t ∈ Icc (ε ^ 2 * Rs) (ε ^ 2 * (R₀ + 1))) (θ : Angles) {y : UnitSphere}
      (hy : ε * J * ‖(y : Space) - p‖ < 35 / 2) : |roundSlowPacketTime ε c₀ (height (t, (θ, (y : Space)))) - t| ≤ ε ^ A₃ / 2 := by
    have h₁ := hL.flat t ht θ y hy [] (Nat.zero_le _)
    change |height (t, (θ, (y : Space))) - (1 - t + ε ^ 2 * c₀)| ≤ ε ^ N at h₁
    rw [abs_sub_comm]
    refine le_of_eq_of_le (congrArg abs ?_) (h₁.trans hNA₃)
    unfold roundSlowPacketTime
    ring
  have hmem {t : ℝ} (ht : t ∈ Icc a b) (θ : Angles) {y : UnitSphere} (hy : ε * J * ‖(y : Space) - p‖ < 35 / 2) :
      roundSlowPacketTime ε c₀ (height (t, (θ, (y : Space)))) ∈ Ioo (ε ^ 2 * Rs) (3 / 2 + ε ^ 2) := by
    have h₁ := abs_le.mp (htime (hsub ht) θ hy)
    have h₂ : ε ^ A₃ ≤ 1 := pow_le_one₀ hε.le hε₁
    have h₃ := ht.1
    simp only [a, a₀] at h₃
    exact ⟨by linarith only [h₁.1, h₃, hA₃], by linarith only [h₁.2, ht.2, hb₁, h₂, hε2]⟩
  have hV₁ {y : UnitSphere} (hy : y ∈ D) (s : ℝ) (hs : s ∈ Icc (ε ^ 2 * Rs) (3 / 2 + ε ^ 2)) : |V (s, (y : Space)) - 1| ≤ 1 / 8 :=
    hvel hbd s hs y hy
  -- The words at the graphs.
  have hhw {t : ℝ} (ht : t ∈ Icc (ε ^ 2 * Rs) (ε ^ 2 * (R₀ + 1))) (θ : Angles) {y : UnitSphere}
      (hy : ε * J * ‖(y : Space) - p‖ < 35 / 2) (v : List MixedLetter) (hv₀ : 0 < v.length) (hv : v.length ≤ m + 2) :
      |dampingAmbientWord J height v (t, (θ, (y : Space)))| ≤ 2 :=
    outerFinal_height_word_flat (hL.flat t ht θ y hy) hh hε.le hε₁ hv₀ hv
  have hone : 1 ≤ (ε ^ (3 * (m + 2)))⁻¹ := (one_le_inv₀ (pow_pos hε _)).mpr (pow_le_one₀ hε.le hε₁)
  have hGsw {t : ℝ} (ht : t ∈ Icc a b) (θ : Angles) {y : UnitSphere} (hy : ε * J * ‖(y : Space) - p‖ < 35 / 2)
      (v : List MixedLetter) (hv : v.length ≤ m + 2) :
      |dampingAmbientWord J Gs v (height (t, (θ, (y : Space))), (θ, (y : Space)))| ≤ (ε ^ q)⁻¹ := by
    obtain ⟨hyD, hGi⟩ := hdisk y hy
    have hκ := hmem ht θ hy
    have hP := hsol.abs_potential_le hyD (fun s hs ↦ (hV₁ hyD s hs).trans (by norm_num)) (Ioo_subset_Icc_self hκ)
    have hB : |P (roundSlowPacketTime ε c₀ (height (t, (θ, (y : Space)))), (y : Space))| ≤ 3 := by
      have h₁ : ε ^ 2 ≤ ε := pow_le_of_le_one hε.le hε₁ two_ne_zero
      linarith only [hP, hGi, hκ.2, h₁, hε₁₆.2, ha₀, (show a₀ = ε ^ 2 * Rs from rfl)]
    have h₁ := hsol.potential_word_le hbd hD hε hε₁ hJ hC₀ ha₀' hGs hGsa hyD hκ (hnear _ hκ 0 y hy)
      ((hV₁ hyD _ (Ioo_subset_Icc_self hκ)).trans (by norm_num)) hB θ v hv
    refine h₁.trans ?_
    set x := (ε ^ (3 * (m + 2)))⁻¹ with hx
    calc 3 + (C₀ + 1) * x ≤ (C₀ + 4) * x := by linarith only [hone]
      _ ≤ ε⁻¹ * x := by
          refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hone)
          rw [← one_div, le_div_iff₀ hε]
          exact hεC
      _ = (ε ^ (3 * (m + 2) + 1))⁻¹ := by rw [pow_succ, mul_inv, mul_comm]
      _ ≤ _ := hinv hq
  have hGs₂ : ContDiff ℝ (m + 2 : ℕ) Gs := hGs.of_le (by exact_mod_cast Nat.le_succ (m + 2))
  have href₂ : ContDiff ℝ (m + 2 : ℕ) ref := href.of_le (WithTop.coe_le_coe.mpr le_top)
  have hGs2 : ContDiff ℝ 2 Gs := hGs₂.of_le (by exact_mod_cast (by omega : 2 ≤ m + 2))
  have href2 : ContDiff ℝ 2 ref := href.of_le (by simp)
  let d : Phys → ℝ := fun z ↦ ref z - Gs z
  have hdword (v : List MixedLetter) (hv : v.length ≤ m + 2) (z : Phys) :
      dampingAmbientWord J d v z = dampingAmbientWord J ref v z - dampingAmbientWord J Gs v z :=
    congrFun (dampingAmbientWord_sub J href₂ hGs₂ v hv) z
  have haI : a ∈ Icc a b := ⟨le_rfl, by linarith only [hab, hε2]⟩
  -- The data shortly after the start.
  have hqε : 2 * (ε ^ q)⁻¹ ≤ (ε ^ (q + 1))⁻¹ := by
    rw [pow_succ, mul_inv, mul_comm (ε ^ q)⁻¹]
    refine mul_le_mul_of_nonneg_right ?_ (inv_pos.mpr (pow_pos hε q)).le
    rw [← one_div, le_div_iff₀ hε]
    linarith only [hε₁₆.2]
  have hsmall : (2 * (ε ^ q)⁻¹ + 1 + 9 * Γ / 4) * (2 * ε ^ A₃) + ε ^ N ≤ ε ^ A₂ := by
    have h₁ : (ε ^ q)⁻¹ * ε ^ A₃ = ε ^ A₂ * ε := by
      have : ε ^ A₃ = ε ^ q * (ε ^ A₂ * ε) := by simp only [A₃]; ring
      rw [this, inv_mul_cancel_left₀ (pow_pos hε q).ne']
    have h₂ : ε ^ A₃ ≤ ε ^ A₂ * ε := by
      rw [← pow_succ]
      exact hpow (by simp only [A₃]; omega)
    have h₃ : ε ^ N ≤ ε ^ A₂ * ε := by
      rw [← pow_succ]
      exact hpow (by simp only [N, A₃]; omega)
    have h₄ := mul_le_mul_of_nonneg_left h₂ hK
    calc _ = 4 * ((ε ^ q)⁻¹ * ε ^ A₃) + 2 * (K * ε ^ A₃) + ε ^ N := by simp only [K]; ring
      _ ≤ 4 * (ε ^ A₂ * ε) + 2 * (K * (ε ^ A₂ * ε)) + ε ^ A₂ * ε := by linarith only [h₁, h₃, h₄]
      _ = ε ^ A₂ * ((5 + 2 * K) * ε) := by ring
      _ ≤ ε ^ A₂ * 1 := mul_le_mul_of_nonneg_left hεK (pow_pos hε _).le
      _ = _ := mul_one _
  have hstart := hfirst (ε := ε) (J := J) (a := a) (p := p) (height := height) (d := d) hε hεe₂.2.le hJ hh (href2.sub hGs2) hhp
    (fun t θ y ↦ ⟨congrArg₂ (· - ·) (hrefp t θ y).1 (hGsp t θ y).1, congrArg₂ (· - ·) (hrefp t θ y).2 (hGsp t θ y).2⟩)
    (fun θ y hy ↦ by
      obtain ⟨hyD, -⟩ := hdisk y hy
      have hκ := hmem haI θ hy
      have hκ' := abs_le.mp (htime (hsub haI) θ hy)
      have hc := hsol.outerSlowStart_close hbd hk hD ha₀ ha₀' hΓ hh href2 hGs2 (a := a) (δ := 2 * ε ^ A₃) (τ := ε ^ N)
        (B := (ε ^ q)⁻¹) (θ := θ) hyD (fun s hs ↦ (hV₁ hyD s hs).trans (by norm_num)) (inv_pos.mpr (pow_pos hε q)).le
        (le_add_of_nonneg_right hA₃.le) (by simp only [a, a₀]; linarith only [hA₃]) hκ
        (by
          have h₁ : a = ε ^ 2 * Rs + ε ^ A₃ := rfl
          linarith only [hκ'.2, h₁, hA₃])
        (fun t ht ↦ hhw (hsub' ht) θ hy [none] (by simp) (by simp))
        (fun t ht ↦ ⟨hL.word t (hsub' ht) θ y hy [none] (by simp), hL.word t (hsub' ht) θ y hy [none, none] (by simp)⟩)
        (hnear _ hκ θ y hy) (hL.potential θ y hy) (hL.velocity θ y hy)
      refine ⟨fun v hv₀ hv ↦ hhw (hsub haI) θ hy v hv₀ (by omega), fun v hv ↦ ?_, hc.1.trans hsmall, hc.2.trans hsmall⟩
      rw [hdword v (by omega)]
      refine (abs_sub _ _).trans (le_trans (add_le_add (hL.word a (hsub haI) θ y hy v (by omega)) (hGsw haI θ hy v (by omega))) ?_)
      linarith only [hqε])
  -- The energy estimate.
  have hN₀ : ε ^ N ≤ ε ^ A₀ := hpow (by simp only [N]; omega)
  have htube : OuterExactModelTube (ε * J) (ε ^ 2 * ℓ) (ε⁻¹ • Ω) a b 17 Λ (ε ^ A₀) p height Gs ref := by
    refine OuterExactModelTube.of_sides (fun t ht θ y hy ↦ ?_) (fun t ht θ y hy ↦ ?_) (fun t ht θ y hy ↦ ?_)
    · exact hsol.outerSlowStart_graph hbd hk hD ha₀ hΓ Ω hGs2 hh (hdisk y (h17 hy)).1 (hmem ht θ (h17 hy))
        (hnear _ (hmem ht θ (h17 hy)) θ y (h17 hy)) hε hε₁₆.2.le (by linarith only [hεΩ])
        ⟨ha₀'.trans (hsub ht).1, ht.2.trans (hb₁.trans (by norm_num))⟩ (m := m + 2) (by omega) (N := N) (by simp only [N]; omega)
          (hL.flat t (hsub ht) θ y (h17 hy))
    · exact (hsol.outerSlowStart_side hbd hk hD ha₀ ha₀' hΓ Ω hGs2 (hdisk y (h17 hy)).1 (hmem ht θ (h17 hy))
        (hV₁ (hdisk y (h17 hy)).1 _ (Ioo_subset_Icc_self (hmem ht θ (h17 hy)))) (hnear _ (hmem ht θ (h17 hy)) θ y (h17 hy))).mono
          (le_max_right _ _) (pow_pos hε _).le
    · exact (hL.side t (hsub ht) θ y (h17 hy)).mono (le_max_left _ _) hN₀
  have hqi : 2 ≤ (ε ^ q)⁻¹ := by
    refine le_trans ?_ (hinv (by omega : 1 ≤ q))
    rw [pow_one, ← one_div, le_div_iff₀ hε]
    linarith only [hε₁₆.2]
  have hneg (v : List MixedLetter) (hv : v.length ≤ m + 2) (z : Phys) :
      ‖dampingAmbientWord J (fun z ↦ Gs z - ref z) v z‖ = ‖dampingAmbientWord J d v z‖ := by
    rw [hdword v hv, congrFun (dampingAmbientWord_sub J hGs₂ href₂ v hv) z]
    exact norm_sub_rev _ _
  have hfin := hdiff (L := ε ^ 2 * ℓ) (ν := ε⁻¹ • Ω) hε hεe₁.2 hQ hJ (ha₀'.trans (le_add_of_nonneg_right hA₃.le)) hab
    (hb₁.trans (by norm_num)) htube hh hrate hGs₂ href₂ hhp hGsp hrefp
    (fun w hw₀ hw t ht θ y hy ↦ (hhw (hsub ht) θ (h17 hy) w hw₀ hw).trans hqi)
    (fun w hw t ht θ y hy ↦ ⟨hGsw ht θ (h17 hy) w hw, hL.word t (hsub ht) θ y (h17 hy) w hw⟩)
    (fun w hw θ y hy ↦ (hneg w (by omega) _).trans_le (hstart w hw θ y hy)) v hv (ε ^ 2 * R₀) haR θ
  exact (hneg v (by omega) _).symm.trans_le hfin

end NLW
