module

public import NLW.Acoustic.OuterPhasePoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The structure of the phase bounds from the leading waves

Theorem 2 (Section 6.4), the inequalities (2.7), (2.8), (2.9) in the structure `RayPhaseBounds` used
along the rays. The hypotheses are the description of the first two derivatives of the profile by a
radial part and waves at every point, the regularity of the profile and the sign of `R_κ` on the set
`𝒪`. The constant `40 c³` depends only on the constant `c` of the wave sizes and of the radial part.
-/

public section

noncomputable section

open Set
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

local notation "Profile" => ℝ × ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "Seed" => Angles × ℝ × Space

variable {ι : Type*} {J ε c Λ M κ : ℝ} {G : Profile → ℝ} {n : UnitSphere}

/-- The description of a profile near `κ = 1`, used for `-1/4 ≤ κ ≤ 2`: waves of the sizes
`OuterPhaseWaveSize` with `δ = 1`, a radial part with `1 / c ≤ g₁ ≤ c` and `|g₂| ≤ c`, and errors at
most `1 / (2 c Λ^(7/2))`. -/
@[expose] def OuterPhaseNear (ι : Type*) (J ε c Λ M : ℝ) (G : Profile → ℝ) (κ : ℝ) (n : UnitSphere) :
    Prop :=
  ∃ (s : Finset ι) (w : ι → OuterPhaseWave) (g₁ g₂ η : ℝ), OuterPhaseLeading J ε η g₁ g₂ s w G κ n ∧
    OuterPhaseWaveSize c Λ M 1 s w ∧ 1 / c ≤ g₁ ∧ g₁ ≤ c ∧ |g₂| ≤ c ∧ 0 ≤ η ∧
      η ≤ 1 / (2 * c * Λ ^ (7 / 2 : ℝ))

/-- The description of a profile used for `κ ≥ 2`: waves with a factor `δ ≤ 1 / (64 c² Λ κ²)`, a radial
part within `1 / 8` of `(log κ) / 2` in the scaled first two derivatives, and errors at most
`1 / (32 Λ^(7/2) κ²)`. -/
@[expose] def OuterPhaseFar (ι : Type*) (J ε c Λ M : ℝ) (G : Profile → ℝ) (κ : ℝ) (n : UnitSphere) :
    Prop :=
  ∃ (s : Finset ι) (w : ι → OuterPhaseWave) (g₁ g₂ η δ : ℝ),
    OuterPhaseLeading J ε η g₁ g₂ s w G κ n ∧ OuterPhaseWaveSize c Λ M δ s w ∧ 0 ≤ δ ∧
      δ ≤ 1 / (64 * c ^ 2 * Λ * κ ^ 2) ∧ |2 * κ * g₁ - 1| ≤ 1 / 8 ∧ |2 * κ ^ 2 * g₂ + 1| ≤ 1 / 8 ∧
        0 ≤ η ∧ η ≤ 1 / (32 * Λ ^ (7 / 2 : ℝ) * κ ^ 2)

/-- The constant of the phase bounds. -/
@[expose] def outerPhaseConstant (c : ℝ) : ℝ := 40 * c ^ 3

private theorem rpow_facts {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    Λ ^ (7 / 2 : ℝ) = Λ ^ (5 / 2 : ℝ) * Λ ∧ Λ ^ (5 / 2 : ℝ) = Λ ^ (3 / 2 : ℝ) * Λ ∧
      1 ≤ Λ ^ (3 / 2 : ℝ) ∧ Λ ^ 2 ≤ Λ ^ (7 / 2 : ℝ) := by
  have hΛ₀ : 0 < Λ := one_pos.trans_le hΛ
  refine ⟨?_, ?_, Real.one_le_rpow hΛ (by norm_num), ?_⟩
  · rw [← Real.rpow_add_one hΛ₀.ne']
    norm_num
  · rw [← Real.rpow_add_one hΛ₀.ne']
    norm_num
  · rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hΛ (by norm_num)

/-- The bounds of (2.9) without the last one, for errors at most `Λ^(-7/2)`. -/
private theorem slow_part {s : Finset ι} {w : ι → OuterPhaseWave} {g₁ g₂ η δ : ℝ}
    (h : OuterPhaseLeading J ε η g₁ g₂ s w G κ n) (hw : OuterPhaseWaveSize c Λ M δ s w) (hc : 1 ≤ c)
    (hΛ : 1 ≤ Λ) (hM : 0 < M) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hη₁ : η ≤ 1 / Λ ^ (7 / 2 : ℝ)) :
    let C := outerPhaseConstant c
    let q : Profile := (0, κ, (n : Space))
    let Ga := fun q ↦ fderiv ℝ G q (1, 0, 0)
    |Ga q| ≤ C * ε / Λ ^ (7 / 2 : ℝ) ∧
      ‖phaseGraphAngularGradient J G 0 κ n‖ ≤ C * ε / Λ ^ (5 / 2 : ℝ) ∧
      |fderiv ℝ Ga q (1, 0, 0)| ≤ C / Λ ^ (7 / 2 : ℝ) ∧
      ‖phaseGraphAngularGradient J Ga 0 κ n‖ ≤ C / Λ ^ (5 / 2 : ℝ) ∧
      ∀ Y e : Space, ⟪(n : Space), Y⟫_ℝ = 0 → ⟪(n : Space), e⟫_ℝ = 0 →
        |⟪rayGeomHess J G 0 κ n Y, e⟫_ℝ| ≤ C / Λ ^ (3 / 2 : ℝ) * ‖Y‖ * ‖e‖ := by
  intro C q Ga
  have hc₀ : 0 < c := one_pos.trans_le hc
  have hΛ₀ : 0 < Λ := one_pos.trans_le hΛ
  obtain ⟨e₁, e₂, e₃, -⟩ := rpow_facts hΛ
  set P₃ := Λ ^ (3 / 2 : ℝ) with hP₃
  set P₅ := Λ ^ (5 / 2 : ℝ) with hP₅
  set P₇ := Λ ^ (7 / 2 : ℝ) with hP₇
  have p₃ : 0 < P₃ := one_pos.trans_le e₃
  have p₅ : 0 < P₅ := by rw [e₂]; positivity
  have p₇ : 0 < P₇ := by rw [e₁]; positivity
  have l₅ : P₃ ≤ P₅ := by
    rw [e₂]
    exact le_mul_of_one_le_right p₃.le hΛ
  have l₇ : P₅ ≤ P₇ := by
    rw [e₁]
    exact le_mul_of_one_le_right p₅.le hΛ
  have h23 : c ^ 2 ≤ c ^ 3 := pow_le_pow_right₀ hc (by norm_num)
  have h13 : 1 ≤ c ^ 3 := one_le_pow₀ hc
  -- All five bounds have the form `4 c^j δ / P + 2 η ≤ C / P`.
  have key {b P : ℝ} (hb₀ : 0 ≤ b) (hb : b ≤ c ^ 3) (hP : 0 < P) (hP' : P ≤ P₇) :
      4 * (b * δ / P) + 2 * η ≤ C / P := by
    have h₁ : b * δ ≤ c ^ 3 := (mul_le_of_le_one_right hb₀ hδ₁).trans hb
    have h₂ : η ≤ 1 / P := hη₁.trans (one_div_le_one_div_of_le hP hP')
    calc 4 * (b * δ / P) + 2 * η ≤ 4 * (c ^ 3 / P) + 2 * (1 / P) := by gcongr
      _ = (4 * c ^ 3 + 2) / P := by ring
      _ ≤ _ := by
        gcongr
        change _ ≤ 40 * c ^ 3
        linarith only [h13]
  obtain ⟨a₁, a₂⟩ := h.slow_le hw hc₀.le hΛ hM hδ hε hη
  obtain ⟨a₃, a₄, a₅⟩ := h.slow_second_le hw hc₀.le hΛ hM hδ hη
  have k₇ := key (sq_nonneg c) h23 p₇ le_rfl
  have k₅ := key (sq_nonneg c) h23 p₅ l₇
  have k₇' := key (by positivity) le_rfl p₇ le_rfl
  have k₅' := key (by positivity) le_rfl p₅ l₇
  have k₃' := key (by positivity) le_rfl p₃ (l₅.trans l₇)
  refine ⟨a₁.trans ?_, a₂.trans ?_, a₃.trans (by linarith only [k₇', hη]),
    a₄.trans (by linarith only [k₅', hη]), fun Y e hY he ↦ (a₅ Y e hY he).trans ?_⟩
  · calc _ ≤ ε * (C / P₇) := mul_le_mul_of_nonneg_left (by linarith only [k₇, hη]) hε
      _ = _ := by ring
  · calc _ ≤ ε * (C / P₅) := mul_le_mul_of_nonneg_left (by linarith only [k₅, hη]) hε
      _ = _ := by ring
  · gcongr

/-- (2.7) and the last bound of (2.9), at one point. -/
theorem OuterPhaseNear.velocity (h : OuterPhaseNear ι J ε c Λ M G κ n) (hc : 1 ≤ c) (hΛ : 1 ≤ Λ)
    (hM : 0 < M) :
    let C := outerPhaseConstant c
    let R := phaseGraphRadial G
    let q : Profile := (0, κ, (n : Space))
    (1 / C ≤ R q ∧ R q ≤ C ∧ |fderiv ℝ R q (0, 1, 0)| ≤ C ∧ |fderiv ℝ R q (1, 0, 0)| ≤ C / Λ ^ 2 ∧
      ‖phaseGraphAngularGradient J R 0 κ n‖ ≤ C / Λ) ∧
        |fderiv ℝ R q (1, 0, 0)| / R q ≤ C / Λ ^ 2 := by
  intro C R q
  obtain ⟨s, w, g₁, g₂, η, hl, hw, hg₁, hg₁', hg₂, hη, hη₁⟩ := h
  have hc₀ : 0 < c := one_pos.trans_le hc
  have hΛ₀ : 0 < Λ := one_pos.trans_le hΛ
  obtain ⟨-, -, -, e₄⟩ := rpow_facts hΛ
  have hΛ2 : 1 ≤ Λ ^ 2 := one_le_pow₀ hΛ
  have hΛ2' : Λ ≤ Λ ^ 2 := by
    rw [pow_two]
    exact le_mul_of_one_le_left hΛ₀.le hΛ
  have h12 : c ≤ c ^ 3 := by simpa using pow_le_pow_right₀ hc (show 1 ≤ 3 by norm_num)
  have h23 : c ^ 2 ≤ c ^ 3 := pow_le_pow_right₀ hc (by norm_num)
  have h13 : 1 ≤ c ^ 3 := one_le_pow₀ hc
  have hC : C = 40 * c ^ 3 := rfl
  have η₂ : 2 * η ≤ 1 / (c * Λ ^ 2) := by
    calc 2 * η ≤ 2 * (1 / (2 * c * Λ ^ (7 / 2 : ℝ))) := by gcongr
      _ = 1 / (c * Λ ^ (7 / 2 : ℝ)) := by
        have : Λ ^ (7 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hΛ₀ _).ne'
        field_simp
      _ ≤ _ := by gcongr
  have η₃ : 2 * η ≤ 1 / Λ ^ 2 := η₂.trans (one_div_le_one_div_of_le (by positivity)
    (le_mul_of_one_le_left (by positivity) hc))
  have η₁ : 2 * η ≤ 1 / c := η₂.trans (one_div_le_one_div_of_le hc₀
    (le_mul_of_one_le_right hc₀.le hΛ2))
  have η₀ : 2 * η ≤ 1 := η₃.trans ((div_le_one (by positivity)).mpr hΛ2)
  obtain ⟨b₁, b₂, b₃, b₄⟩ := hl.radial_le hw hc₀.le hΛ hM zero_le_one hη
  simp only [mul_one] at b₂ b₃ b₄
  obtain ⟨b₁, b₁'⟩ := abs_le.mp b₁
  have hRlow : 1 / c ≤ R q := by
    have h₁ : 1 / c ≤ 2 * g₁ - 1 / c := by linarith only [hg₁]
    linarith only [h₁, b₁, η₁]
  have hRpos : 0 < R q := (by positivity : 0 < 1 / c).trans_le hRlow
  have hRa : |fderiv ℝ R q (1, 0, 0)| ≤ (8 * c ^ 2 + 1) / Λ ^ 2 := by
    calc _ ≤ 8 * (c ^ 2 / Λ ^ 2) + 1 / Λ ^ 2 := b₃.trans (by linarith only [η₃])
      _ = _ := by ring
  refine ⟨⟨?_, ?_, ?_, hRa.trans ?_, ?_⟩, ?_⟩
  · exact (one_div_le_one_div_of_le hc₀ (by linarith only [hC, h12, h13])).trans hRlow
  · linarith only [b₁', hg₁', η₀, hC, h12, h13]
  · have h₁ := abs_sub_abs_le_abs_sub (fderiv ℝ R q (0, 1, 0)) (2 * g₂)
    rw [abs_mul, abs_two] at h₁
    linarith only [h₁, b₂, hg₂, η₀, hC, h12, h23, h13]
  · gcongr
    linarith only [hC, h23, h13]
  · calc _ ≤ 8 * (c ^ 2 / Λ) + 1 / Λ := b₄.trans (by
          have : 1 / Λ ^ 2 ≤ 1 / Λ := one_div_le_one_div_of_le hΛ₀ hΛ2'
          linarith only [η₃, this])
      _ = (8 * c ^ 2 + 1) / Λ := by ring
      _ ≤ _ := by
        gcongr
        linarith only [hC, h23, h13]
  · rw [div_le_iff₀ hRpos]
    refine hRa.trans ?_
    calc (8 * c ^ 2 + 1) / Λ ^ 2 ≤ (40 * c ^ 2) / Λ ^ 2 := by
          gcongr
          linarith only [one_le_pow₀ hc (n := 2)]
      _ = C / Λ ^ 2 * (1 / c) := by
        rw [hC]
        field_simp
      _ ≤ C / Λ ^ 2 * R q := mul_le_mul_of_nonneg_left hRlow
        (div_nonneg (by rw [hC]; positivity) (by positivity))

/-- (2.8) and the last bound of (2.9), at one point with `κ ≥ 2`. -/
theorem OuterPhaseFar.velocity (h : OuterPhaseFar ι J ε c Λ M G κ n) (hκ : 2 ≤ κ) (hc : 1 ≤ c)
    (hΛ : 1 ≤ Λ) (hM : 0 < M) :
    let C := outerPhaseConstant c
    let R := phaseGraphRadial G
    let q : Profile := (0, κ, (n : Space))
    (1 / (C * κ) ≤ R q ∧ R q ≤ C / κ ∧ -(2 / κ ^ 2) ≤ fderiv ℝ R q (0, 1, 0) ∧
      fderiv ℝ R q (0, 1, 0) ≤ -(1 / (2 * κ ^ 2)) ∧
      |fderiv ℝ R q (1, 0, 0)| + ‖phaseGraphAngularGradient J R 0 κ n‖ ≤ C / (Λ * κ ^ 2)) ∧
        |fderiv ℝ R q (1, 0, 0)| / R q ≤ C / Λ ^ 2 := by
  intro C R q
  obtain ⟨s, w, g₁, g₂, η, δ, hl, hw, hδ, hδ₁, hg₁, hg₂, hη, hη₁⟩ := h
  have hc₀ : 0 < c := one_pos.trans_le hc
  have hΛ₀ : 0 < Λ := one_pos.trans_le hΛ
  have hκ₀ : 0 < κ := two_pos.trans_le hκ
  obtain ⟨-, -, -, e₄⟩ := rpow_facts hΛ
  have hC : C = 40 * c ^ 3 := rfl
  have h13 : 1 ≤ c ^ 3 := one_le_pow₀ hc
  have hC₄ : 40 ≤ C := by linarith only [hC, h13]
  have hΛ2 : 1 ≤ Λ ^ 2 := one_le_pow₀ hΛ
  have hΛ2' : Λ ≤ Λ ^ 2 := by
    rw [pow_two]
    exact le_mul_of_one_le_left hΛ₀.le hΛ
  -- The unit of the estimates.
  set u := 1 / κ ^ 2 with hu
  have hu₀ : 0 < u := by positivity
  have huκ : u ≤ 1 / (2 * κ) := by
    rw [hu, pow_two]
    gcongr
  have hw₀ : 8 * (c ^ 2 * δ) ≤ 1 / 8 * (u / Λ) := by
    calc 8 * (c ^ 2 * δ) ≤ 8 * (c ^ 2 * (1 / (64 * c ^ 2 * Λ * κ ^ 2))) := by gcongr
      _ = _ := by
        rw [hu]
        field_simp
        norm_num
  have hη₂ : 2 * η ≤ 1 / 16 * (u / Λ ^ 2) := by
    calc 2 * η ≤ 2 * (1 / (32 * Λ ^ 2 * κ ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (hη₁.trans ?_) zero_le_two
          gcongr
      _ = _ := by
        rw [hu]
        field_simp
        norm_num
  have uΛ₂ : u / Λ ^ 2 ≤ u / Λ := by gcongr
  have uΛ : u / Λ ≤ u := div_le_self hu₀.le hΛ
  have uΛ₀ : 0 < u / Λ ^ 2 := by positivity
  obtain ⟨b₁, b₂, b₃, b₄⟩ := hl.radial_le hw hc₀.le hΛ hM hδ hη
  obtain ⟨b₁, b₁'⟩ := abs_le.mp b₁
  obtain ⟨b₂, b₂'⟩ := abs_le.mp b₂
  obtain ⟨G₁, G₁'⟩ := abs_le.mp hg₁
  obtain ⟨G₂, G₂'⟩ := abs_le.mp hg₂
  have g₁_eq : 2 * g₁ = (2 * κ * g₁) * (1 / κ) := by field_simp
  have g₂_eq : 2 * g₂ = (2 * κ ^ 2 * g₂) * u := by
    rw [hu]
    field_simp
  have hκi : 0 < 1 / κ := by positivity
  have low₁ : 7 / 8 * (1 / κ) ≤ 2 * g₁ := by
    rw [g₁_eq]
    exact mul_le_mul_of_nonneg_right (by linarith only [G₁]) hκi.le
  have up₁ : 2 * g₁ ≤ 9 / 8 * (1 / κ) := by
    rw [g₁_eq]
    exact mul_le_mul_of_nonneg_right (by linarith only [G₁']) hκi.le
  have low₂ : -(9 / 8) * u ≤ 2 * g₂ := by
    rw [g₂_eq]
    exact mul_le_mul_of_nonneg_right (by linarith only [G₂]) hu₀.le
  have up₂ : 2 * g₂ ≤ -(7 / 8) * u := by
    rw [g₂_eq]
    exact mul_le_mul_of_nonneg_right (by linarith only [G₂']) hu₀.le
  have huκ' : u ≤ 1 / 2 * (1 / κ) := huκ.trans_eq (by field_simp)
  have hRlow : 1 / 2 * (1 / κ) ≤ R q := by linarith only [b₁, low₁, hη₂, uΛ₂, uΛ, huκ', hκi]
  have hRpos : 0 < R q := (by positivity : 0 < 1 / 2 * (1 / κ)).trans_le hRlow
  have hRa : |fderiv ℝ R q (1, 0, 0)| ≤ 1 / 4 * (u / Λ ^ 2) := by
    refine b₃.trans ?_
    have h₁ : 8 * (c ^ 2 * δ / Λ ^ 2) ≤ 1 / 8 * (u / Λ ^ 2) := by
      calc 8 * (c ^ 2 * δ / Λ ^ 2) = 8 * (c ^ 2 * δ) / Λ ^ 2 := by ring
        _ ≤ 1 / 8 * u / Λ ^ 2 :=
          div_le_div_of_nonneg_right (by linarith only [hw₀, uΛ]) (by positivity)
        _ = _ := by ring
    linarith only [h₁, hη₂, uΛ₀]
  have hRy : ‖phaseGraphAngularGradient J R 0 κ n‖ ≤ 1 / 4 * (u / Λ) := by
    refine b₄.trans ?_
    have h₁ : 8 * (c ^ 2 * δ / Λ) ≤ 1 / 8 * (u / Λ) := by
      calc 8 * (c ^ 2 * δ / Λ) = 8 * (c ^ 2 * δ) / Λ := by ring
        _ ≤ 1 / 8 * u / Λ :=
          div_le_div_of_nonneg_right (by linarith only [hw₀, uΛ]) (by positivity)
        _ = _ := by ring
    linarith only [h₁, hη₂, uΛ₂, uΛ₀]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · refine le_trans ?_ hRlow
    rw [one_div_mul_one_div]
    gcongr
    linarith only [hC₄]
  · have h₁ : R q ≤ 2 * (1 / κ) := by linarith only [b₁', up₁, hη₂, uΛ₂, uΛ, huκ', hκi]
    refine h₁.trans ?_
    rw [mul_one_div]
    gcongr
    linarith only [hC₄]
  · have h₁ : 2 / κ ^ 2 = 2 * u := by rw [hu]; ring
    rw [h₁]
    linarith only [b₂, low₂, hw₀, hη₂, uΛ, uΛ₂, hu₀]
  · have h₁ : 1 / (2 * κ ^ 2) = 1 / 2 * u := by
      rw [hu]
      field_simp
    rw [h₁]
    linarith only [b₂', up₂, hw₀, hη₂, uΛ, uΛ₂, hu₀]
  · have h₁ : C / (Λ * κ ^ 2) = C * (u / Λ) := by
      rw [hu]
      field_simp
    have h₂ : 40 * (u / Λ) ≤ C * (u / Λ) := mul_le_mul_of_nonneg_right hC₄ (by positivity)
    rw [h₁]
    linarith only [h₂, hRa, hRy, uΛ₂, uΛ₀]
  · rw [div_le_iff₀ hRpos]
    refine hRa.trans ?_
    calc 1 / 4 * (u / Λ ^ 2) ≤ 1 / 4 * (1 / 2 * (1 / κ) / Λ ^ 2) := by gcongr
      _ ≤ 40 / Λ ^ 2 * (1 / 2 * (1 / κ)) := by
        have h₂ : 0 ≤ 1 / 2 * (1 / κ) / Λ ^ 2 := by positivity
        calc _ ≤ 40 * (1 / 2 * (1 / κ) / Λ ^ 2) := by linarith only [h₂]
          _ = _ := by ring
      _ ≤ C / Λ ^ 2 * R q := by gcongr

/-- The structure `RayPhaseBounds` with the constant `40 c³`: the sizes in (2.7), (2.8) and (2.9)
follow from the description of the profile by its leading waves at every point of `-1/4 ≤ κ ≤ K`, on
every orbit of the time angles, for `c ≥ 1`, `Λ ≥ 1`, `M > 0` and `ε ≥ 0`. The regularity of the
profile in all variables and the sign of `R_κ` on `𝒪`, with the constant `c'`, are hypotheses. -/
theorem rayPhaseBounds_of_leading {ι' : Type*} {K d c' : ℝ} {rate : Angles}
    {center : ι' → Metric.sphere (0 : Space) J} {Gc : Seed → ℝ} (hc : 1 ≤ c) (hΛ : 1 ≤ Λ)
    (hM : 0 < M) (hε : 0 ≤ ε)
    (hreg : ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ n : UnitSphere,
      ContDiffAt ℝ 2 Gc (θ, κ, (n : Space)))
    (hnear : ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) 2, ∀ n : UnitSphere,
      OuterPhaseNear ι J ε c Λ M (rayGeomSlice rate θ Gc) κ n)
    (hfar : ∀ θ : Angles, ∀ κ ∈ Icc (2 : ℝ) K, ∀ n : UnitSphere,
      OuterPhaseFar ι J ε c Λ M (rayGeomSlice rate θ Gc) κ n)
    (hsign : ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) 2, ∀ n : UnitSphere,
      ∀ y : Metric.sphere (0 : Space) J, (y : Space) = J • (n : Space) →
        (∀ i, d / 4 ≤ J * packetRoundAngle y (center i)) →
          fderiv ℝ (phaseGraphRadial (rayGeomSlice rate θ Gc)) (0, κ, (n : Space)) (0, 1, 0) ≤
            -(c' * ε ^ 2)) :
    RayPhaseBounds J K ε Λ d (outerPhaseConstant c) c' rate center Gc := by
  have hc₀ : 0 < c := one_pos.trans_le hc
  have hΛ₀ : 0 < Λ := one_pos.trans_le hΛ
  have hp : 0 < Λ ^ (7 / 2 : ℝ) := Real.rpow_pos_of_pos hΛ₀ _
  refine ⟨hreg, fun θ κ hκ n ↦ ((hnear θ κ hκ n).velocity hc hΛ hM).1, hsign,
    fun θ κ hκ n ↦ ((hfar θ κ hκ n).velocity hκ.1 hc hΛ hM).1, fun θ κ hκ n ↦ ?_⟩
  rcases le_total κ 2 with h | h
  · have h₀ := hnear θ κ ⟨hκ.1, h⟩ n
    have hlast := (h₀.velocity hc hΛ hM).2
    obtain ⟨s, w, g₁, g₂, η, hl, hw, -, -, -, hη, hη₁⟩ := h₀
    obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := slow_part hl hw hc hΛ hM zero_le_one le_rfl hε hη (hη₁.trans
      (one_div_le_one_div_of_le hp (le_mul_of_one_le_left hp.le (by linarith only [hc]))))
    exact ⟨a₁, a₂, a₃, a₄, a₅, hlast⟩
  · have h₀ := hfar θ κ ⟨h, hκ.2⟩ n
    have hlast := (h₀.velocity h hc hΛ hM).2
    obtain ⟨s, w, g₁, g₂, η, δ, hl, hw, hδ, hδ₁, -, -, hη, hη₁⟩ := h₀
    have hκ₁ : 1 ≤ κ ^ 2 := one_le_pow₀ (by linarith only [h])
    have hδ₂ : δ ≤ 1 := by
      refine hδ₁.trans ((div_le_one (by positivity)).mpr ?_)
      have h₁ : 1 ≤ c ^ 2 := one_le_pow₀ hc
      calc (1 : ℝ) ≤ 64 * 1 * 1 * 1 := by norm_num
        _ ≤ _ := by gcongr
    obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := slow_part hl hw hc hΛ hM hδ hδ₂ hε hη (hη₁.trans
      (one_div_le_one_div_of_le hp (by
        calc Λ ^ (7 / 2 : ℝ) = 1 * Λ ^ (7 / 2 : ℝ) * 1 := by ring
          _ ≤ _ := by
            gcongr
            norm_num)))
    exact ⟨a₁, a₂, a₃, a₄, a₅, hlast⟩

end NLW
