module

public import NLW.Acoustic.VanishCloseRayGeomTangency

import NLW.Acoustic.VanishClosePathEstWindow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The constants of the tangency lemma

Lemma 7.5. The order of the constants is: the phase constant `C`, the control bound `V` and the
magnitude bounds, all numerical; then the bound `A` of `κ`; then the separation `d` of the packets;
then `Λ`; then the constant `c` of the sign of `R_κ` on `𝒪`; then `ε`.

* `eventually_rayGeomRange`: the coefficient bounds on `κ ≤ A` are available for small `ε`.
* `exists_eventually_rayGeomWindow`: the budgets of the window, after `Λ`.
* `exists_eventually_half_lt_abs_cosine_of_slab`: Lemma 7.5 with these constants, for rays with a
  numerical bound of the magnitude where `κ ≤ A₀`.
* `exists_eventually_half_lt_abs_cosine`: the case of a bound along the whole ray.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "RayT" => TorusRayPhase Space
local notation "Base" => TorusPhase × Space
local notation "Angles" => ℝ × ℝ
local notation "Seed" => Angles × ℝ × Space

/-- The radius of the round sphere is large when `α L` is small. -/
theorem le_nullSphereRadius {t J₀ : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1 / 2) (hJ : 0 < J₀)
    (h : 16 * J₀ ^ 2 * t ≤ 1) : J₀ ≤ nullSphereRadius t := by
  have hs := Real.sqrt_pos.mpr ht
  have h₁ : 4 * J₀ * √t ≤ 1 := by
    refine (sq_le_sq₀ (by positivity) zero_le_one).mp ?_
    rw [mul_pow, Real.sq_sqrt ht.le]
    linarith only [h]
  rw [nullSphereRadius, le_div_iff₀ (by positivity)]
  linarith only [h₁, ht₁]

private theorem eventually_mul_le_of_le_pow (D : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ α : ℝ, 0 < α → α ≤ ε ^ 6 → D * α ≤ b * ε ^ 2 := by
  have h₁ : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < min 1 (b / (|D| + 1)) :=
    nhdsWithin_le_nhds (gt_mem_nhds (lt_min one_pos (by positivity)))
  filter_upwards [h₁, eventually_mem_nhdsWithin] with ε h hε α hα hαε
  have hε₀ : (0 : ℝ) < ε := hε
  have hε₁ : ε ≤ 1 := (h.trans_le (min_le_left _ _)).le
  have h₂ : ε * (|D| + 1) ≤ b := by
    rw [← le_div_iff₀ (by positivity)]
    exact (h.trans_le (min_le_right _ _)).le
  have h₃ : α ≤ ε ^ 3 := hαε.trans (pow_le_pow_of_le_one hε₀.le hε₁ (by norm_num))
  calc D * α ≤ (|D| + 1) * ε ^ 3 := by
        gcongr
        linarith only [le_abs_self D]
    _ = ε * (|D| + 1) * ε ^ 2 := by ring
    _ ≤ b * ε ^ 2 := by gcongr

/-- For fixed `C`, `A`, `Λ`, `c` the conditions `RayGeomRange` hold for small `ε`, uniformly for
`α ≤ ε ^ 6`. -/
theorem eventually_rayGeomRange {C A Λ c : ℝ} (hC : 1 ≤ C) (hA : 2 ≤ A) (hΛ : 1 ≤ Λ)
    (hc : 0 < c) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ α : ℝ, 0 < α → α ≤ ε ^ 6 → ∀ L K : ℝ, 0 < L → L ≤ 1 →
      α * L * K < 1 → A ≤ K → RayGeomRange α L K ε Λ C c A := by
  have hm : 0 < min c 1 := lt_min hc one_pos
  filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one),
    eventually_mul_le_of_le_pow 16 one_pos, eventually_mul_le_of_le_pow Λ one_pos,
    eventually_mul_le_of_le_pow (100 * (5 * C * A) ^ 6) one_pos,
    eventually_mul_le_of_le_pow (1600 * C ^ 3 * (5 * C * A) ^ 7) hm]
    with ε hε hε₁ h₁ h₂ h₃ h₄ α hα hαε L K hL hL₁ hcore hAK
  have hε₀ : (0 : ℝ) < ε := hε
  have hε₂ : 1 * ε ^ 2 ≤ 1 := by rw [one_mul]; exact pow_le_one₀ hε₀.le hε₁.le
  have g₁ := (h₁ α hα hαε).trans hε₂
  have hαL : α * L ≤ α := mul_le_of_le_one_right hα.le hL₁
  exact
    { α_pos := hα
      α_lt := by linarith only [g₁]
      L_pos := hL
      L_le := hL₁
      core := hcore
      radius := le_nullSphereRadius (mul_pos hα hL) (by linarith only [g₁, hαL]) one_pos
        (by linarith only [g₁, hαL])
      ε_pos := hε₀
      ε_le := hε₁.le
      one_le_C := hC
      one_le_Λ := hΛ
      c_pos := hc
      width := by linarith only [(h₂ α hα hαε).trans hε₂]
      two_le := hA
      le_K := hAK
      small := by linarith only [(h₃ α hα hαε).trans hε₂]
      sign := h₄ α hα hαε }

/-- The budgets of the window in Lemma 7.5: `Λ` is chosen after `d`, and `ε` after `Λ` and after the
constant `cA` of the sign of `C_r`. -/
theorem exists_eventually_rayGeomWindow {B V k c₁ d : ℝ} (hB : 0 < B) (hV : 0 ≤ V) (hk : 0 < k)
    (h₁ : 0 < c₁) (hd : 0 < d) :
    ∃ Λ₀ : ℝ, 1 ≤ Λ₀ ∧ ∀ Λ : ℝ, Λ₀ ≤ Λ → ∀ cA : ℝ, 0 < cA → ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ α : ℝ, 0 < α → α ≤ ε ^ 6 → ∀ L : ℝ, 0 < L → L ≤ 1 →
        ∃ T : ℝ, RayGeomWindow α ε Λ (nullSphereRadius (α * L)) B V k c₁ cA d T := by
  let X := 4 * d * B * k / c₁ * k
  have hX : 0 < X := by positivity
  let W := (B ^ 2 + (1 + V) * B) * B
  have hW : 0 < W := by positivity
  let Λ₀ := max 1 (200 * B ^ 3 * X / c₁)
  let J₀ := 400 * W * X / c₁
  have hJ₀ : 0 < J₀ := by positivity
  refine ⟨Λ₀, le_max_left _ _, fun Λ hΛ cA hcA ↦ ?_⟩
  have hΛ₀ : 0 < Λ := one_pos.trans_le ((le_max_left _ _).trans hΛ)
  have hangular : (B ^ 3 / (2 * Λ) + (B ^ 2 + (1 + V) * B) * B / J₀) *
      (4 * d * B * k / c₁ * k) ≤ c₁ / 200 := by
    change (B ^ 3 / (2 * Λ) + W / J₀) * X ≤ c₁ / 200
    have g₁ : 200 * B ^ 3 * X / c₁ ≤ Λ := (le_max_right _ _).trans hΛ
    rw [div_le_iff₀ h₁] at g₁
    have g₂ : B ^ 3 / (2 * Λ) * X ≤ c₁ / 400 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith only [g₁]
    have g₃ : W / J₀ * X = c₁ / 400 := by
      dsimp only [J₀]
      field_simp
    rw [add_mul, g₃]
    linarith only [g₂]
  filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one),
    eventually_mul_le_of_le_pow 2 one_pos, eventually_mul_le_of_le_pow (16 * J₀ ^ 2) one_pos,
    eventually_packet_window_of_control hB hk h₁ hd hcA hangular]
    with ε hε hε₁ e₁ e₂ hw α hα hαε L hL hL₁
  have hε₀ : (0 : ℝ) < ε := hε
  have hε₂ : 1 * ε ^ 2 ≤ 1 := by rw [one_mul]; exact pow_le_one₀ hε₀.le hε₁.le
  have hαL : α * L ≤ α := mul_le_of_le_one_right hα.le hL₁
  have hJ : J₀ ≤ nullSphereRadius (α * L) := by
    refine le_nullSphereRadius (mul_pos hα hL) ?_ hJ₀ ?_
    · linarith only [(e₁ α hα hαε).trans hε₂, hαL]
    · exact (mul_le_mul_of_nonneg_left hαL (by positivity)).trans ((e₂ α hα hαε).trans hε₂)
  obtain ⟨T, hT, w₁, w₂, w₃, w₄, w₅⟩ := hw α hα hαε
  refine ⟨T, hT.le, w₁, le_trans ?_ w₂, w₃, w₄, w₅⟩
  gcongr

/-- Lemma 7.5 for magnitudes at least `c₅` which are at most `kMax` where `κ ≤ A₀`, with `c₅` and
`kMax` numerical. The constant `A₀` is numerical, `Λ₀` depends on `d`, and `ε` is small depending on
`Λ` and `c`. The bound `kBig` along the whole ray is arbitrary. The conclusion holds with the
constant `1/2`, hence with every smaller `n₀`. -/
theorem exists_eventually_half_lt_abs_cosine_of_slab {C V kMax c₅ : ℝ} (hC : 1 ≤ C) (hV : 0 ≤ V)
    (hk : 0 < kMax) (hc₅ : 0 < c₅) :
    ∃ A₀ : ℝ, 2 ≤ A₀ ∧ ∀ d : ℝ, 0 < d → ∃ Λ₀ : ℝ, 1 ≤ Λ₀ ∧ ∀ Λ : ℝ, Λ₀ ≤ Λ → ∀ c : ℝ, 0 < c →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ α : ℝ, 0 < α → α ≤ ε ^ 6 → ∀ L K : ℝ, 0 < L → L ≤ 1 →
        α * L * K < 1 → A₀ ≤ K →
        ∀ {R : ℝ} {ι : Type*} {S : GraphJoinPlateauLimitSymbols R} {f : Base → ℝ} {q δ : ℝ}
          {rate : Angles} {center : ι → Metric.sphere (0 : Space) (nullSphereRadius (α * L))}
          {Gc : Seed → ℝ},
          RayGeomPhaseData S f q α L K ε Λ d C c rate center Gc → |δ| ≤ 1 →
          ∀ {γ : ℝ → RayT} {v : ℝ → ℝ} {kBig : ℝ}, RayGeomControlled S δ V kBig γ v →
            (∀ t, rayGeomKappa α L (γ t).2.1 ≤ A₀ → S.k (γ t) ≤ kMax) → ∀ t : ℝ,
            rayGeomKappa α L (γ t).2.1 ≤ 2 → c₅ ≤ S.k (γ t) →
              1 / 2 < |S.pathCosine (pathOuterCoordinate f) (γ t)| := by
  have hC₀ : 0 < C := one_pos.trans_le hC
  let c₁ := c₅ / (3 * C)
  have hc₁ : 0 < c₁ := by positivity
  let A := 2 + 12 * C * kMax ^ 2 / c₁ ^ 2
  have hA : 2 < A := lt_add_of_pos_right _ (by positivity)
  have hsize : C * (2 * c₁) ^ 2 ≤ 3 * c₅ ^ 2 / 4 := by
    have e : C * (2 * c₁) ^ 2 = 4 / 9 * (c₅ ^ 2 / C) := by
      dsimp only [c₁]
      field_simp
      norm_num
    rw [e]
    have := div_le_self (sq_nonneg c₅) hC
    have h₂ := sq_nonneg c₅
    linarith only [this, h₂]
  have hforce : kMax ^ 2 < 1 / (12 * C) * (1 + A) * c₁ ^ 2 := by
    have e : 1 / (12 * C) * (1 + A) * c₁ ^ 2 = kMax ^ 2 + 3 / (12 * C) * c₁ ^ 2 := by
      dsimp only [A]
      field_simp
      ring
    rw [e]
    exact lt_add_of_pos_right _ (by positivity)
  have hA₁ : 2 ≤ A + 1 := by linarith only [hA]
  refine ⟨A + 1, hA₁, fun d hd ↦ ?_⟩
  have hB := one_pos.trans_le (one_le_rayOuterConst hC hA₁)
  obtain ⟨Λ₀, hΛ₀, hwin⟩ := exists_eventually_rayGeomWindow hB hV hk hc₁ hd
  refine ⟨Λ₀, hΛ₀, fun Λ hΛ c hc ↦ ?_⟩
  have hcA : 0 < min c 1 / (4 * C ^ 3) := div_pos (lt_min hc one_pos) (by positivity)
  filter_upwards [eventually_rayGeomRange hC hA₁ (hΛ₀.trans hΛ) hc, hwin Λ hΛ _ hcA]
    with ε hrange hw α hα hαε L K hL hL₁ hcore hAK R ι S f q δ rate center Gc hdata hδ γ v kBig
      hγ hslab t hκ hkt
  obtain ⟨T, hT⟩ := hw α hα hαε L hL hL₁
  have h := (hγ.shift t).half_lt_abs_cosine_of_slab (fun s ↦ hslab (s + t)) hdata
    (hrange α hα hαε L K hL hL₁ hcore hAK) hA hδ hV hd hc₁ hc₅ hsize hforce hT
    (by rwa [zero_add]) (by rwa [zero_add])
  rwa [zero_add] at h

/-- Lemma 7.5 for magnitudes between the numerical constants `c₅` and `kMax`. -/
theorem exists_eventually_half_lt_abs_cosine {C V kMax c₅ : ℝ} (hC : 1 ≤ C) (hV : 0 ≤ V)
    (hk : 0 < kMax) (hc₅ : 0 < c₅) :
    ∃ A₀ : ℝ, ∀ d : ℝ, 0 < d → ∃ Λ₀ : ℝ, 1 ≤ Λ₀ ∧ ∀ Λ : ℝ, Λ₀ ≤ Λ → ∀ c : ℝ, 0 < c →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ α : ℝ, 0 < α → α ≤ ε ^ 6 → ∀ L K : ℝ, 0 < L → L ≤ 1 →
        α * L * K < 1 → A₀ ≤ K →
        ∀ {R : ℝ} {ι : Type*} {S : GraphJoinPlateauLimitSymbols R} {f : Base → ℝ} {q δ : ℝ}
          {rate : Angles} {center : ι → Metric.sphere (0 : Space) (nullSphereRadius (α * L))}
          {Gc : Seed → ℝ},
          RayGeomPhaseData S f q α L K ε Λ d C c rate center Gc → |δ| ≤ 1 →
          ∀ {γ : ℝ → RayT} {v : ℝ → ℝ}, RayGeomControlled S δ V kMax γ v → ∀ t : ℝ,
            rayGeomKappa α L (γ t).2.1 ≤ 2 → c₅ ≤ S.k (γ t) →
              1 / 2 < |S.pathCosine (pathOuterCoordinate f) (γ t)| := by
  obtain ⟨A₀, -, h⟩ := exists_eventually_half_lt_abs_cosine_of_slab hC hV hk hc₅
  refine ⟨A₀, fun d hd ↦ ?_⟩
  obtain ⟨Λ₀, hΛ₀, h⟩ := h d hd
  refine ⟨Λ₀, hΛ₀, fun Λ hΛ c hc ↦ ?_⟩
  filter_upwards [h Λ hΛ c hc] with ε h α hα hαε L K hL hL₁ hcore hAK R ι S f q δ rate center Gc
    hdata hδ γ v hγ
  exact h α hα hαε L K hL hL₁ hcore hAK hdata hδ hγ fun t _ ↦ hγ.magnitude_le t

end NLW
