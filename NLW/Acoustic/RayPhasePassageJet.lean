module

public import NLW.Acoustic.VanishCloseRayGeomPhase

import NLW.Acoustic.OuterPhaseJet
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The phase bounds of a profile near a given one

Theorem 2 and Corollary 6.4, the limit `δ → 0`. All quantities in (2.7), (2.8), (2.9) and (2.11) are
read from the derivatives of order at most two of the profile along the orbit of the time angles, in
`κ` and along the sphere of radius `J`. If these derivatives of two profiles differ by a number `ρ`
which is small against the constants of the bounds, the bounds pass from one profile to the other,
with `2 C` and `c / 2` in place of the constants `C` and `c`; for `RayPhasePrimitive` the constant
`C₁` becomes `C₁ + 1` and `η` any larger number. The number `ρ` may depend on all parameters. In
(2.8) the two bounds of `R_κ` have the fixed constants `2` and `1 / 2`, so there a margin is part of
the hypotheses.

* `RayPhaseClose`: the closeness of two profiles.
* `eventually_rayPhaseBounds_of_close`: the passage of `RayPhaseBounds`.
* `eventually_rayPhasePrimitive_of_close`: the passage of `RayPhasePrimitive`.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space
local notation "Seed" => Angles × ℝ × Space

/-- The quantities of the phase bounds of the profiles `G` and `G₀` differ by at most `ρ`, for
`-1/4 ≤ κ ≤ K`, at all time angles and all unit directions. They are read on the orbits of the time
angles with the velocity `rate` and on the sphere of radius `J`. With `R = 2 G_κ`, the field
`radial` concerns `R`, `R_κ`, `R_a` and the angular gradient of `R`, and the field `slow` concerns
`G_a`, `G_aa`, the angular gradients of `G` and of `G_a`, and the angular Hessian of `G` as a form
on tangent vectors. -/
structure RayPhaseClose (J K ρ : ℝ) (rate : Angles) (G G₀ : Seed → ℝ) : Prop where
  radial : ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ n : UnitSphere,
    let R := phaseGraphRadial (rayGeomSlice rate θ G)
    let R₀ := phaseGraphRadial (rayGeomSlice rate θ G₀)
    let q : Profile := (0, κ, (n : Space))
    |R q - R₀ q| ≤ ρ ∧ |fderiv ℝ R q (0, 1, 0) - fderiv ℝ R₀ q (0, 1, 0)| ≤ ρ ∧
      |fderiv ℝ R q (1, 0, 0) - fderiv ℝ R₀ q (1, 0, 0)| ≤ ρ ∧
      ‖phaseGraphAngularGradient J R 0 κ n - phaseGraphAngularGradient J R₀ 0 κ n‖ ≤ ρ
  slow : ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ n : UnitSphere,
    let g := rayGeomSlice rate θ G
    let g₀ := rayGeomSlice rate θ G₀
    let q : Profile := (0, κ, (n : Space))
    let ga := fun q ↦ fderiv ℝ g q (1, 0, 0)
    let ga₀ := fun q ↦ fderiv ℝ g₀ q (1, 0, 0)
    |ga q - ga₀ q| ≤ ρ ∧
      ‖phaseGraphAngularGradient J g 0 κ n - phaseGraphAngularGradient J g₀ 0 κ n‖ ≤ ρ ∧
      |fderiv ℝ ga q (1, 0, 0) - fderiv ℝ ga₀ q (1, 0, 0)| ≤ ρ ∧
      ‖phaseGraphAngularGradient J ga 0 κ n - phaseGraphAngularGradient J ga₀ 0 κ n‖ ≤ ρ ∧
      ∀ Y e : Space, ⟪(n : Space), Y⟫_ℝ = 0 → ⟪(n : Space), e⟫_ℝ = 0 →
        |⟪rayGeomHess J g 0 κ n Y, e⟫_ℝ - ⟪rayGeomHess J g₀ 0 κ n Y, e⟫_ℝ| ≤ ρ * ‖Y‖ * ‖e‖

private theorem eventually_mul_le (D : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, D * ρ ≤ b := by
  have h₀ : Tendsto (fun ρ : ℝ ↦ ρ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h : Tendsto (fun ρ : ℝ ↦ D * ρ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using h₀.const_mul D
  exact (h.eventually (gt_mem_nhds hb)).mono fun _ h ↦ h.le

private theorem abs_le_add {x y ρ : ℝ} (h : |x - y| ≤ ρ) : |x| ≤ |y| + ρ := by
  have := abs_sub_abs_le_abs_sub x y
  linarith only [this, h]

private theorem norm_le_add {x y : Space} {ρ : ℝ} (h : ‖x - y‖ ≤ ρ) : ‖x‖ ≤ ‖y‖ + ρ := by
  have := norm_sub_norm_le x y
  linarith only [this, h]

variable {ι : Type*} {J K ε Λ d C c η η' C₁ C₂ L₁ L₂ m : ℝ} {rate : Angles}
  {center : ι → Metric.sphere (0 : Space) J} {G G₀ Zs : Seed → ℝ}

/-- A power of `Λ` in the denominator leaves a positive number. -/
private theorem slow_pos (hC : 0 < C) (hΛ : 0 < Λ) (s : ℝ) : 0 < C / Λ ^ s :=
  div_pos hC (Real.rpow_pos_of_pos hΛ s)

/-- The lower bound of the radial coefficient on the whole interval. -/
private theorem radial_lower (h : RayPhaseBounds J K ε Λ d C c rate center G₀) (hC : 1 ≤ C)
    (hK : 2 ≤ K) (θ : Angles) {κ : ℝ} (hκ : κ ∈ Icc (-(1 / 4 : ℝ)) K) (n : UnitSphere) :
    1 / (C * K) ≤ phaseGraphRadial (rayGeomSlice rate θ G₀) (0, κ, (n : Space)) := by
  have hC₀ : 0 < C := one_pos.trans_le hC
  rcases le_total κ 2 with h₂ | h₂
  · refine le_trans ?_ (h.near θ κ ⟨hκ.1, h₂⟩ n).1
    exact one_div_le_one_div_of_le hC₀ (le_mul_of_one_le_right hC₀.le (by linarith only [hK]))
  · refine le_trans ?_ (h.far θ κ ⟨h₂, hκ.2⟩ n).1
    exact one_div_le_one_div_of_le (mul_pos hC₀ (two_pos.trans_le h₂))
      (mul_le_mul_of_nonneg_left hκ.2 hC₀.le)

/-- **The passage of `RayPhaseBounds`.** Let `G₀` satisfy `RayPhaseBounds` with constants `C ≥ 1`
and `c > 0`, with `Λ ≥ 1`, `ε > 0` and `K ≥ 2`. Assume in addition that the two inequalities
`-(2 / κ²) ≤ R_κ ≤ -(1 / (2 κ²))` for `2 ≤ κ ≤ K` hold with a margin `m > 0`. Then for all small
`ρ > 0`, depending on all these parameters and on `m`, every profile `G` which is `C²` at the points
with `-1/4 ≤ κ ≤ K` and unit direction, and which is `ρ`-close to `G₀` in the sense of
`RayPhaseClose`, satisfies `RayPhaseBounds` with the constants `2 C` and `c / 2` in place of `C` and
`c`. -/
theorem eventually_rayPhaseBounds_of_close (h : RayPhaseBounds J K ε Λ d C c rate center G₀)
    (hC : 1 ≤ C) (hΛ : 1 ≤ Λ) (hε : 0 < ε) (hc : 0 < c) (hK : 2 ≤ K) (hm : 0 < m)
    (hfar : ∀ θ : Angles, ∀ κ ∈ Icc (2 : ℝ) K, ∀ n : UnitSphere,
      let R := phaseGraphRadial (rayGeomSlice rate θ G₀)
      let q : Profile := (0, κ, (n : Space))
      m ≤ fderiv ℝ R q (0, 1, 0) + 2 / κ ^ 2 ∧
        fderiv ℝ R q (0, 1, 0) + 1 / (2 * κ ^ 2) ≤ -m) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ G : Seed → ℝ,
      (∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ n : UnitSphere,
        ContDiffAt ℝ 2 G (θ, κ, (n : Space))) →
      RayPhaseClose J K ρ rate G G₀ → RayPhaseBounds J K ε Λ d (2 * C) (c / 2) rate center G := by
  have hC₀ : 0 < C := one_pos.trans_le hC
  have hΛ₀ : 0 < Λ := one_pos.trans_le hΛ
  have hK₀ : 0 < K := two_pos.trans_le hK
  have hCε : 0 < C * ε := mul_pos hC₀ hε
  filter_upwards [eventually_mul_le 1 (show 0 < 1 / (2 * (C * K)) by positivity),
    eventually_mul_le 2 (show 0 < C / (Λ * K ^ 2) by positivity),
    eventually_mul_le 1 (show 0 < c * ε ^ 2 / 2 by positivity), eventually_mul_le 1 hm,
    eventually_mul_le 1 (slow_pos hCε hΛ₀ (7 / 2)), eventually_mul_le 1 (slow_pos hCε hΛ₀ (5 / 2)),
    eventually_mul_le 1 (slow_pos hC₀ hΛ₀ (7 / 2)), eventually_mul_le 1 (slow_pos hC₀ hΛ₀ (5 / 2)),
    eventually_mul_le 1 (slow_pos hC₀ hΛ₀ (3 / 2)),
    eventually_mul_le (1 + 2 * (C / Λ ^ 2)) (show 0 < 1 / (Λ ^ 2 * K) by positivity),
    eventually_mul_le 1 (show 0 < C / Λ ^ 2 by positivity),
    eventually_mul_le 1 (show 0 < C / Λ by positivity), eventually_mul_le 1 hC₀,
    self_mem_nhdsWithin] with ρ e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ f₂ f₃ f₄ hρ G hreg hG
  rw [one_mul] at e₁ e₃ e₄ e₅ e₆ e₇ e₈ e₉ f₂ f₃ f₄
  have hρ₀ : (0 : ℝ) < ρ := hρ
  have two (x y : ℝ) : 2 * x / y = x / y + x / y := by ring
  have half (x : ℝ) : 1 / x = 1 / (2 * x) + 1 / (2 * x) := by ring
  have h₂ {κ : ℝ} (hκ : κ ∈ Icc (-(1 / 4 : ℝ)) 2) : κ ∈ Icc (-(1 / 4 : ℝ)) K :=
    ⟨hκ.1, hκ.2.trans hK⟩
  refine ⟨hreg, fun θ κ hκ n ↦ ?_, fun θ κ hκ n y hy hO ↦ ?_, fun θ κ hκ n ↦ ?_, fun θ κ hκ n ↦ ?_⟩
  · obtain ⟨r₁, r₂, r₃, r₄⟩ := hG.radial θ κ (h₂ hκ) n
    obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := h.near θ κ hκ n
    dsimp only at r₁ r₂ r₃ r₄ b₁ b₂ b₃ b₄ b₅ ⊢
    have f₁ : ρ ≤ 1 / (2 * C) := e₁.trans (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hC₀.le (by linarith only [hK]))
        zero_le_two))
    obtain ⟨a₁, a₂⟩ := abs_le.mp r₁
    refine ⟨?_, by linarith only [a₂, b₂, f₄], (abs_le_add r₂).trans (by linarith only [b₃, f₄]),
      (abs_le_add r₃).trans ?_, (norm_le_add r₄).trans ?_⟩
    · have := half C
      linarith only [this, a₁, b₁, f₁]
    · rw [two]
      linarith only [b₄, f₂]
    · rw [two]
      linarith only [b₅, f₃]
  · obtain ⟨-, r₂, -, -⟩ := hG.radial θ κ (h₂ hκ) n
    have b := h.near_sign θ κ hκ n y hy hO
    have := (abs_le.mp r₂).2
    linarith only [this, b, e₃]
  · have hκ₀ : 0 < κ := two_pos.trans_le hκ.1
    have hκK : κ ∈ Icc (-(1 / 4 : ℝ)) K := ⟨by linarith only [hκ₀], hκ.2⟩
    obtain ⟨r₁, r₂, r₃, r₄⟩ := hG.radial θ κ hκK n
    obtain ⟨b₁, b₂, -, -, b₅⟩ := h.far θ κ hκ n
    obtain ⟨m₁, m₂⟩ := hfar θ κ hκ n
    dsimp only at r₁ r₂ r₃ r₄ b₁ b₂ b₅ m₁ m₂ ⊢
    obtain ⟨a₁, a₂⟩ := abs_le.mp r₁
    obtain ⟨c₁, c₂⟩ := abs_le.mp r₂
    have f₁ : ρ ≤ 1 / (2 * (C * κ)) := e₁.trans (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hκ.2 hC₀.le) zero_le_two))
    have f₅ : 1 / (2 * (C * κ)) ≤ C / κ := by
      rw [div_le_div_iff₀ (by positivity) hκ₀, one_mul]
      have := mul_le_mul hC hC zero_le_one hC₀.le
      calc κ ≤ (1 * 1) * (2 * κ) := by linarith only [hκ₀]
        _ ≤ (C * C) * (2 * κ) := by gcongr
        _ = C * (2 * (C * κ)) := by ring
    have f₆ : C / (Λ * K ^ 2) ≤ C / (Λ * κ ^ 2) := by
      gcongr
      exact hκ.2
    refine ⟨?_, ?_, by linarith only [c₁, m₁, e₄], by linarith only [c₂, m₂, e₄], ?_⟩
    · have := half (C * κ)
      rw [mul_assoc]
      linarith only [this, a₁, b₁, f₁]
    · rw [two]
      linarith only [a₂, b₂, f₁, f₅]
    · rw [two]
      linarith only [abs_le_add r₃, norm_le_add r₄, b₅, e₂, f₆]
  · obtain ⟨r₁, -, r₃, -⟩ := hG.radial θ κ hκ n
    obtain ⟨s₁, s₂, s₃, s₄, s₅⟩ := hG.slow θ κ hκ n
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := h.slow θ κ hκ n
    have hR := radial_lower h hC hK θ hκ n
    dsimp only at r₁ r₃ s₁ s₂ s₃ s₄ s₅ b₁ b₂ b₃ b₄ b₅ b₆ ⊢
    obtain ⟨a₁, -⟩ := abs_le.mp r₁
    refine ⟨(abs_le_add s₁).trans ?_, (norm_le_add s₂).trans ?_, (abs_le_add s₃).trans ?_,
      (norm_le_add s₄).trans ?_, fun Y e hY he ↦ (abs_le_add (s₅ Y e hY he)).trans ?_, ?_⟩
    · rw [mul_assoc, two]
      linarith only [b₁, e₅]
    · rw [mul_assoc, two]
      linarith only [b₂, e₆]
    · rw [two]
      linarith only [b₃, e₇]
    · rw [two]
      linarith only [b₄, e₈]
    · have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e₉ (norm_nonneg Y))
        (norm_nonneg e)
      rw [two, add_mul, add_mul]
      linarith only [b₅ Y e hY he, h₃]
    · set X := C / Λ ^ 2 with hX
      set r := phaseGraphRadial (rayGeomSlice rate θ G) (0, κ, (n : Space))
      set r₀ := phaseGraphRadial (rayGeomSlice rate θ G₀) (0, κ, (n : Space))
      have hr₀ : 0 < r₀ := (by positivity : 0 < 1 / (C * K)).trans_le hR
      have hX₀ : 0 < X := by positivity
      have h₃ : X * (1 / (C * K)) = 1 / (Λ ^ 2 * K) := by
        rw [hX]
        field_simp
      have h₄ := mul_le_mul_of_nonneg_left hR hX₀.le
      have h₅ : ρ < r₀ := by
        refine lt_of_le_of_lt e₁ (lt_of_lt_of_le ?_ hR)
        exact one_div_lt_one_div_of_lt (by positivity) (by
          have : 0 < C * K := by positivity
          linarith only [this])
      have hr : 0 < r := by linarith only [a₁, h₅]
      rw [div_le_iff₀ hr₀] at b₆
      rw [div_le_iff₀ hr, two, ← hX]
      have h₆ := mul_le_mul_of_nonneg_left (show r₀ - ρ ≤ r by linarith only [a₁]) hX₀.le
      linarith only [abs_le_add r₃, b₆, h₃, h₄, h₆, e₁₀]

/-- **The passage of `RayPhasePrimitive`.** Let `G₀` satisfy `RayPhaseBounds` with a constant
`C ≥ 1` and with `Λ ≥ 1`, `ε > 0` and `K ≥ 2`, and `RayPhasePrimitive` with the constants `C₂`, `C₁`
and the number `η`, for a function `Zs`. Then for every `η' > η` and all small `ρ > 0`, depending on
all these parameters, every profile `G` which is `ρ`-close to `G₀` in the sense of `RayPhaseClose`
satisfies `RayPhasePrimitive` for the same function `Zs`, with the constants `C₂`, `C₁ + 1` and the
number `η'`. -/
theorem eventually_rayPhasePrimitive_of_close (h : RayPhaseBounds J K ε Λ d C c rate center G₀)
    (hZ : RayPhasePrimitive J K ε η C₂ C₁ L₁ L₂ rate G₀ Zs) (hC : 1 ≤ C) (hΛ : 1 ≤ Λ) (hε : 0 < ε)
    (hK : 2 ≤ K) (hη : η < η') :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ G : Seed → ℝ, RayPhaseClose J K ρ rate G G₀ →
      RayPhasePrimitive J K ε η' C₂ (C₁ + 1) L₁ L₂ rate G Zs := by
  have hC₀ : 0 < C := one_pos.trans_le hC
  have hK₀ : 0 < K := two_pos.trans_le hK
  set M := 2 * (C * K) ^ 2 with hM
  have hM₀ : 0 < M := by positivity
  filter_upwards [eventually_mul_le 1 (show 0 < 1 / (2 * (C * K)) by positivity),
    eventually_mul_le M hε, eventually_mul_le (K * (2 * (C * K) + C * M)) (sub_pos.mpr hη),
    self_mem_nhdsWithin] with ρ e₁ e₂ e₃ hρ G hG
  rw [one_mul] at e₁
  have hρ₀ : (0 : ℝ) < ρ := hρ
  -- The two radial coefficients at a point.
  have key (θ : Angles) {κ : ℝ} (hκ : κ ∈ Icc (-(1 / 4 : ℝ)) K) (n : UnitSphere) :
      let r := phaseGraphRadial (rayGeomSlice rate θ G) (0, κ, (n : Space))
      let r₀ := phaseGraphRadial (rayGeomSlice rate θ G₀) (0, κ, (n : Space))
      0 < r ∧ 0 < r₀ ∧ 1 / r ≤ 2 * (C * K) ∧ |1 / r - 1 / r₀| ≤ M * ρ := by
    intro r r₀
    have hR := radial_lower h hC hK θ hκ n
    have r₁ : |r - r₀| ≤ ρ := (hG.radial θ κ hκ n).1
    have hP : 0 < C * K := mul_pos hC₀ hK₀
    have hr₀ : 0 < r₀ := (one_div_pos.mpr hP).trans_le hR
    have h₁ : 1 / (2 * (C * K)) ≤ r := by
      have h₂ : 1 / (C * K) = 1 / (2 * (C * K)) + 1 / (2 * (C * K)) := by ring
      have h₃ := (abs_le.mp r₁).1
      change 1 / (C * K) ≤ r₀ at hR
      linarith only [h₂, h₃, hR, e₁]
    have hr : 0 < r := (by positivity : 0 < 1 / (2 * (C * K))).trans_le h₁
    have i₁ : 1 / r ≤ 2 * (C * K) := by
      rw [div_le_iff₀ hr]
      rwa [div_le_iff₀' (by positivity)] at h₁
    have i₀ : 1 / r₀ ≤ C * K := by
      rw [div_le_iff₀ hr₀]
      rwa [div_le_iff₀' hP] at hR
    refine ⟨hr, hr₀, i₁, ?_⟩
    have h₄ : 1 / r - 1 / r₀ = (r₀ - r) * ((1 / r) * (1 / r₀)) := by
      field_simp
    rw [h₄, abs_mul, abs_sub_comm, abs_of_nonneg (show 0 ≤ 1 / r * (1 / r₀) by positivity)]
    calc |r - r₀| * (1 / r * (1 / r₀)) ≤ ρ * (2 * (C * K) * (C * K)) := by gcongr
      _ = M * ρ := by rw [hM]; ring
  refine ⟨hZ.regular, hZ.periodic_fst, hZ.periodic_snd, hZ.vanish, fun θ κ hκ n ↦ ?_,
    fun θ κ hκ n ↦ ?_, hZ.size, fun θ κ hκ n ↦ (hZ.gradient θ κ hκ n).trans (by linarith only)⟩
  · obtain ⟨-, -, -, h₁⟩ := key θ hκ n
    have h₂ := hZ.defect θ κ hκ n
    have h₃ := (le_max_left _ _).trans h₂
    have h₄ := (le_max_right _ _).trans h₂
    have h₅ := (abs_le.mp h₁).1
    refine max_le ?_ ?_
    · linarith only [h₃, h₅, e₂]
    · linarith only [h₄, hε]
  · obtain ⟨hr, hr₀, h₁, h₂⟩ := key θ hκ n
    obtain ⟨-, r₂, -, -⟩ := hG.radial θ κ hκ n
    obtain ⟨-, -, -, b, -, -⟩ := h.radial hC hΛ θ hκ n
    have h₃ := hZ.expansion θ κ hκ n
    dsimp only at r₂ b h₃ ⊢
    set r := phaseGraphRadial (rayGeomSlice rate θ G) (0, κ, (n : Space))
    set r₀ := phaseGraphRadial (rayGeomSlice rate θ G₀) (0, κ, (n : Space))
    set x := fderiv ℝ (phaseGraphRadial (rayGeomSlice rate θ G)) (0, κ, (n : Space)) (0, 1, 0)
    set x₀ := fderiv ℝ (phaseGraphRadial (rayGeomSlice rate θ G₀)) (0, κ, (n : Space)) (0, 1, 0)
    have hκK : |κ| ≤ K := abs_le.mpr ⟨by linarith only [hκ.1, hK], hκ.2⟩
    have h₄ : κ * x / r - κ * x₀ / r₀ = κ * ((x - x₀) * (1 / r) + x₀ * (1 / r - 1 / r₀)) := by
      ring
    have h₅ : |κ * x / r - κ * x₀ / r₀| ≤ K * (2 * (C * K) + C * M) * ρ := by
      rw [h₄, abs_mul]
      have h₆ : |(x - x₀) * (1 / r) + x₀ * (1 / r - 1 / r₀)| ≤
          ρ * (2 * (C * K)) + C * (M * ρ) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 / r by positivity)]
          gcongr
        · rw [abs_mul]
          gcongr
      calc |κ| * _ ≤ K * (ρ * (2 * (C * K)) + C * (M * ρ)) := by gcongr
        _ = K * (2 * (C * K) + C * M) * ρ := by ring
    have h₇ := (abs_le.mp h₅).1
    linarith only [h₃, h₇, e₃]

end NLW
