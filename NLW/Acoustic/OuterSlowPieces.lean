module

public import NLW.Acoustic.OuterSlowGraphMain
public import NLW.Acoustic.OuterSlowGraphHeight
public import NLW.Acoustic.OuterSlowPotentialWords
public import NLW.Acoustic.OuterSlowProfile
public import NLW.Acoustic.OuterExactPieces
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The slow solution as a piece of the outgoing comparison

Section 6.3, the comparison functions on `[ε² R₀, 3 / 2]`. A solution of Lemma 4.7 on a slightly
larger interval `[ε² R₁, 3 / 2 + ε²]`, `R₁ < R₀`, together with a graph which over a closed set `K`
is close to the simple graph, has all properties used for the slow region in
`OuterExactOutgoingPieces`: the graph is flat, the slow times are interior, the velocity is close to
one, and a function of finite regularity on the whole section equal to the slow potential near `K`
has words of polynomial size.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "MixedLetter" => AcousticMixedLetter

theorem isClosed_outerExactSlowSet {κ : Type} [Fintype κ] (Q R : ℝ) (cen : κ → UnitSphere) :
    IsClosed (outerExactSlowSet Q R cen) :=
  (isClosed_tsupport _).preimage continuous_subtypeVal

/-- The slow velocity on `[ε² R₁, 3 / 2 + ε²]` is within `1 / 8` of one. -/
private theorem eventually_velocity {C₀ R₁ : ℝ} (hC₀ : 0 ≤ C₀) (hR₁ : 1 ≤ R₁) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {Γ c₀ J : ℝ} {n : ℕ} {D : Set UnitSphere} {V P : ℝ × Space → ℝ},
      OuterSlowBounds ε Γ c₀ C₀ R₁ J (ε ^ 2 * R₁) (3 / 2 + ε ^ 2) n D V P →
      ∀ s ∈ Icc (ε ^ 2 * R₁) (3 / 2 + ε ^ 2), ∀ y ∈ D, |V (s, (y : Space)) - 1| ≤ 1 / 8 := by
  have hL : 0 ≤ Real.log R₁ := Real.log_nonneg hR₁
  let A := C₀ * (5 + Real.log R₁)
  have hA : 0 ≤ A := by positivity
  have hs : ∀ᶠ ε : ℝ in 𝓝[>] 0, A * ε < 1 / 8 := by
    have h : Tendsto (fun ε : ℝ ↦ A * ε) (𝓝[>] 0) (𝓝 (A * 0)) :=
      (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact h.eventually_lt_const (by rw [mul_zero]; norm_num)
  filter_upwards [hs, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hAε hε
  intro Γ c₀ J n D V P hb s hsI y hy
  have hε₀ := hε.1
  have hε₂ : 0 < ε ^ 2 := pow_pos hε₀ 2
  have ha : 0 < ε ^ 2 * R₁ := mul_pos hε₂ (zero_lt_one.trans_le hR₁)
  have hs₀ : 0 < s := ha.trans_le hsI.1
  have hε4 : ε ^ 2 ≤ 1 / 4 := by nlinarith only [hε.1, hε.2]
  have hlog : Real.log (s / (ε ^ 2 * R₁)) ≤ 4 / ε := by
    have h₁ : s / (ε ^ 2 * R₁) ≤ (2 / ε) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ ha hε₂]
      have h₂ : s ≤ 2 ^ 2 * R₁ := by linarith only [hsI.2, hε4, hR₁]
      calc s * ε ^ 2 ≤ 2 ^ 2 * R₁ * ε ^ 2 := mul_le_mul_of_nonneg_right h₂ hε₂.le
        _ = _ := by ring
    have h₂ := Real.log_le_log (by positivity) h₁
    rw [Real.log_pow] at h₂
    have h₃ := Real.log_le_self (show 0 ≤ 2 / ε by positivity)
    push_cast at h₂
    calc _ ≤ 2 * Real.log (2 / ε) := h₂
      _ ≤ 2 * (2 / ε) := by linarith only [h₃]
      _ = _ := by ring
  refine (hb.velocity_sub_one_le s hsI y hy).trans (le_trans ?_ hAε.le)
  have hεi : 1 ≤ 1 / ε := (one_le_div hε₀).mpr (by linarith only [hε.2])
  calc C₀ * ε ^ 2 * (1 + Real.log R₁ + Real.log (s / (ε ^ 2 * R₁))) ≤
        C₀ * ε ^ 2 * ((5 + Real.log R₁) * (1 / ε)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h₁ := mul_le_mul_of_nonneg_left hεi (show 0 ≤ 1 + Real.log R₁ by positivity)
        have h₂ : 4 / ε = 4 * (1 / ε) := by ring
        linarith only [hlog, h₁, h₂]
    _ = A * ε := by
        simp only [A]
        field_simp

/-- The slow part of `OuterExactOutgoingPieces`. The net of caps, `Ω`, the orders `M`, `N`, the
exponent `q ≥ 3 M + 7`, the constant `C₀` of Lemma 4.7, `c₀` and `1 ≤ R₁ < R₀` are fixed, then `ε`
is small and `J ≥ ε ^ (-N - 7)`. Assumed are a slow solution on `[ε² R₁, 3 / 2 + ε²]` over an open
set `D` with its bounds through order `M + 2` and `k ≥ M + 3` derivatives of the velocity, a closed
set `K ⊆ D`, a trace `Gi` of polynomial size, and a smooth height with nonzero derivative in `s`,
which is the simple graph up to `ε ^ (N + 7)` through order `M + 2` over `K` for `ε² R₀ ≤ t ≤ 3 / 2`
in the sense of `OuterChartRefFlatHeight`. -/
theorem eventually_exists_outerSlow_pieces {n₀ : ℕ} {pole : Fin n₀ → UnitSphere}
    {ρ : Fin n₀ → Space → UnitSphere} (hnet : OuterExactNet pole ρ) (Ω : Angles) (M N q : ℕ)
    (hq : 3 * M + 7 ≤ q) {C₀ R₁ R₀ : ℝ} (c₀ : ℝ) (hC₀ : 0 ≤ C₀) (hR₁ : 1 ≤ R₁) (hR : R₁ < R₀) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {Γ ℓ J : ℝ} {k : ℕ} {D K : Set UnitSphere} {Ri Gi : Space → ℝ}
      {V P : ℝ × Space → ℝ} {height : Phys → ℝ}, (ε ^ (N + 7))⁻¹ ≤ J →
      OuterSlowSolution ε c₀ ℓ (ε * J) (ε ^ 2 * R₁) (3 / 2 + ε ^ 2) k D Ri Gi V P →
      OuterSlowBounds ε Γ c₀ C₀ R₁ (ε * J) (ε ^ 2 * R₁) (3 / 2 + ε ^ 2) (M + 2) D V P →
      M + 3 ≤ k → IsOpen D → IsClosed K → K ⊆ D →
      (∀ y ∈ K, |Gi (y : Space)| ≤ (ε ^ (3 * (M + 2)))⁻¹) →
      ContDiff ℝ ∞ height → (∀ x, fderiv ℝ height x (1, (0, 0), 0) ≠ 0) →
      (∀ t ∈ Icc (ε ^ 2 * R₀) (3 / 2), ∀ (θ : Angles), ∀ y ∈ K,
        OuterChartRefFlatHeight ε c₀ J (M + 2) (N + 7) height t θ y) →
      (∀ i, ∀ t ∈ Icc (ε ^ 2 * R₀) (3 / 2), ∀ (θ : Angles) (y : UnitSphere), ρ i y ∈ K →
        OuterExactFlatGraph ε J c₀ Ω height M N q (pole i) (ρ i) t θ y) ∧
      (∀ t ∈ Icc (ε ^ 2 * R₀) (3 / 2), ∀ (θ : Angles), ∀ y ∈ K,
        roundSlowPacketTime ε c₀ (height (t, (θ, (y : Space)))) ∈
          Ioo (ε ^ 2 * R₁) (3 / 2 + ε ^ 2)) ∧
      (∀ s ∈ Ioo (ε ^ 2 * R₁) (3 / 2 + ε ^ 2), ∀ y ∈ K, |V (s, (y : Space)) - 1| ≤ 1 / 8) ∧
      ∃ Gs : Phys → ℝ, ContDiff ℝ (M + 4 : ℕ) Gs ∧ AcousticPhysicalPeriodic Gs ∧
        (∀ (κ : ℝ) (θ θ' : Angles) (x : Space), Gs (κ, (θ, x)) = Gs (κ, (θ', x))) ∧
        (∀ κ, roundSlowPacketTime ε c₀ κ ∈ Ioo (ε ^ 2 * R₁) (3 / 2 + ε ^ 2) → ∀ y ∈ K,
          ∀ᶠ x : ℝ × Space in 𝓝 (κ, (y : Space)),
            Gs (x.1, (0, x.2)) = P (roundSlowPacketTime ε c₀ x.1, x.2)) ∧
        ∀ t ∈ Icc (ε ^ 2 * R₀) (3 / 2), ∀ (θ : Angles), ∀ y ∈ K, ∀ v : List MixedLetter,
          v.length ≤ M + 2 →
            ‖dampingAmbientWord J Gs v (height (t, (θ, (y : Space))), (θ, (y : Space)))‖ ≤ (ε ^ q)⁻¹ := by
  have hflat (i : Fin n₀) := eventually_outerExactFlatGraph (hnet.smooth i) (hnet.mem i) Ω M N q
    (by omega) |c₀|
  have hs (A d : ℝ) (hd : 0 < d) : ∀ᶠ ε : ℝ in 𝓝[>] 0, A * ε < d := by
    have h : Tendsto (fun ε : ℝ ↦ A * ε) (𝓝[>] 0) (𝓝 (A * 0)) :=
      (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact h.eventually_lt_const (by rwa [mul_zero])
  filter_upwards [eventually_all.mpr hflat, eventually_velocity hC₀ hR₁, hs (C₀ + 4) 1 one_pos,
    hs 1 (R₀ - R₁) (by linarith only [hR]), hs R₀ (3 / 2) (by norm_num),
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hflat hvel hCε hRε hR₀ε hε
  intro Γ ℓ J k D K Ri Gi V P height hJ hsol hb hk hD hK hKD hGi hh hrate hflat'
  have hδ : ∀ t ∈ Icc (ε ^ 2 * R₀) (3 / 2), ∀ (θ : Angles), ∀ y ∈ K, ∀ w : List MixedLetter,
      w.length ≤ M + 2 → |dampingAmbientWord J (outerSlowDefect ε c₀ height) w (t, (θ, (y : Space)))| ≤
        ε ^ (N + 7) := fun t ht θ y hy w hw ↦ (hflat' t ht θ y hy).abs_outerSlowDefect_le hh w hw
  have hε₀ := hε.1
  have hε₁ : ε ≤ 1 := hε.2.le.trans (by norm_num)
  have hp (j : ℕ) : 0 < ε ^ j := pow_pos hε₀ j
  have hJ₀ : 0 < J := (inv_pos.mpr (hp _)).trans_le hJ
  have hR₁₀ : 0 < R₁ := zero_lt_one.trans_le hR₁
  have hε4 : ε ^ 2 ≤ 1 / 4 := by nlinarith only [hε.1, hε.2]
  -- The slow times are interior.
  have htime : ∀ t ∈ Icc (ε ^ 2 * R₀) (3 / 2), ∀ (θ : Angles), ∀ y ∈ K,
      roundSlowPacketTime ε c₀ (height (t, (θ, (y : Space)))) ∈
        Ioo (ε ^ 2 * R₁) (3 / 2 + ε ^ 2) := by
    intro t ht θ y hy
    have h₁ := hδ t ht θ y hy [] (Nat.zero_le _)
    have h₂ : dampingAmbientWord J (outerSlowDefect ε c₀ height) [] (t, (θ, (y : Space))) =
        roundSlowPacketTime ε c₀ (height (t, (θ, (y : Space)))) - t := by
      rw [dampingAmbientWord_nil, outerSlowDefect, roundSlowPacketTime]
      ring
    rw [h₂] at h₁
    have h₃ : ε ^ (N + 7) ≤ ε ^ 2 * ε := by
      rw [← pow_succ]
      exact pow_le_pow_of_le_one hε₀.le hε₁ (by omega)
    have h₄ : ε ^ 2 * ε < ε ^ 2 * (R₀ - R₁) :=
      mul_lt_mul_of_pos_left (by linarith only [hRε]) (hp 2)
    have h₅ : ε ^ 2 * ε < ε ^ 2 * 1 := mul_lt_mul_of_pos_left (by linarith only [hε.2]) (hp 2)
    obtain ⟨h₆, h₇⟩ := abs_le.mp h₁
    exact ⟨by linarith only [h₆, h₃, h₄, ht.1], by linarith only [h₇, h₃, h₅, ht.2]⟩
  have hab : ε ^ 2 * R₁ < 3 / 2 + ε ^ 2 := by
    have h₁ : ε ^ 2 * R₁ ≤ ε * R₀ := mul_le_mul (pow_le_of_le_one hε₀.le hε₁ two_ne_zero) hR.le
      hR₁₀.le hε₀.le
    linarith only [h₁, hR₀ε, hp 2]
  obtain ⟨Gs, hGs, hGp, hGa, O, hO, hKO, hGO⟩ := hsol.exists_profile hab hD hK hKD
  refine ⟨fun i t ht θ y hy ↦ hflat i le_rfl hJ hh hrate t θ y ?_ fun w hw ↦
      hδ t ht θ _ hy w hw, htime, fun s hs y hy ↦ hvel hb s (Ioo_subset_Icc_self hs) y (hKD hy),
    Gs, hGs.of_le (by exact_mod_cast (by omega : M + 4 ≤ k + 1)), hGp, hGa, fun κ hκ y hy ↦ ?_,
    fun t ht θ y hy v hv ↦ ?_⟩
  · have : 0 ≤ t := (mul_nonneg (hp 2).le (hR₁₀.le.trans hR.le)).trans ht.1
    rw [abs_of_nonneg this]
    linarith only [ht.2]
  · have hc : ContinuousAt (fun x : ℝ × Space ↦ roundSlowPacketTime ε c₀ x.1) (κ, (y : Space)) := by
      unfold roundSlowPacketTime
      fun_prop
    filter_upwards [hc.eventually (isOpen_Ioo.mem_nhds hκ),
      continuousAt_snd.eventually (hO.mem_nhds (hKO y hy))] with x hx hx'
    exact hGO x.1 (Ioo_subset_Icc_self hx) 0 x.2 hx'
  · set κ := height (t, (θ, (y : Space)))
    have hκ := htime t ht θ y hy
    have hc : ContinuousAt (fun x : Phys ↦ roundSlowPacketTime ε c₀ x.1) (κ, (0, (y : Space))) := by
      unfold roundSlowPacketTime
      fun_prop
    have hc' : ContinuousAt (fun x : Phys ↦ x.2.2) (κ, (0, (y : Space))) := by fun_prop
    have he : ∀ᶠ z : Phys in 𝓝 (κ, (0, (y : Space))), ‖z.2.2‖ = 1 →
        Gs z = P (roundSlowPacketTime ε c₀ z.1, z.2.2) := by
      filter_upwards [hc.eventually (isOpen_Ioo.mem_nhds hκ),
        hc'.eventually (hO.mem_nhds (hKO y hy))] with z hz hz' _
      exact hGO z.1 (Ioo_subset_Icc_self hz) z.2.1 z.2.2 hz'
    have hV₁ : ∀ s ∈ Icc (ε ^ 2 * R₁) (3 / 2 + ε ^ 2), |V (s, (y : Space)) - 1| ≤ 1 := fun s hs ↦
      (hvel hb s hs y (hKD hy)).trans (by norm_num)
    have hP := hsol.abs_potential_le (hKD hy) hV₁ (Ioo_subset_Icc_self hκ)
    have hB : |P (roundSlowPacketTime ε c₀ κ, (y : Space))| ≤ (ε ^ (3 * (M + 2)))⁻¹ + 2 := by
      refine hP.trans (add_le_add (hGi y hy) ?_)
      have h₁ : 0 ≤ ε ^ 2 * R₁ := (mul_pos (hp 2) hR₁₀).le
      linarith only [hκ.2, h₁, hε4]
    have h₁ := hsol.potential_word_le hb hD hε₀ hε₁ hJ₀ hC₀ (le_mul_of_one_le_right (hp 2).le hR₁)
      (hGs.of_le (by exact_mod_cast (by omega : M + 2 + 1 ≤ k + 1))) hGa (hKD hy) hκ he
      (hV₁ _ (Ioo_subset_Icc_self hκ)) hB θ v hv
    rw [Real.norm_eq_abs]
    refine h₁.trans ?_
    set x := (ε ^ (3 * (M + 2)))⁻¹ with hx
    have hx₁ : 1 ≤ x := (one_le_inv₀ (hp _)).mpr (pow_le_one₀ hε₀.le hε₁)
    have hx₀ : 0 ≤ x := zero_le_one.trans hx₁
    calc x + 2 + (C₀ + 1) * x ≤ (C₀ + 4) * x := by linarith only [hx₁]
      _ ≤ ε⁻¹ * x := by
          refine mul_le_mul_of_nonneg_right ?_ hx₀
          rw [← one_div, le_div_iff₀ hε₀]
          exact hCε.le
      _ = (ε ^ (3 * (M + 2) + 1))⁻¹ := by rw [hx, ← mul_inv, pow_succ, mul_comm]
      _ ≤ (ε ^ q)⁻¹ := inv_anti₀ (hp _) (pow_le_pow_of_le_one hε₀.le hε₁ (by omega))

end NLW
