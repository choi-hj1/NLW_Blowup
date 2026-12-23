module

public import NLW.Acoustic.VanishCloseRayGeomSmallMotion
public import NLW.Acoustic.VanishCloseRayGeomRateState
public import NLW.Acoustic.VanishCloseRayGeomData

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outer region near a null direction, at a state

(7.30) and (7.33) at a state with `-1/4 ≤ κ ≤ K`, from the bounds of Theorem 2. The profile `G` is
the slice of the outer profile at the time angles of the state. With the outer cosine `n` and `s = ±
1` put `X = (1 - s n) / (α R)` and `P₀ = κ - 1 / R` (`Y` and `Υ` in the paper). The constants are
powers of `C K`.

* `rayGeomRateConst`, `rayGeomRateLoss`: the constants of (7.33).
* `RayGeomPhaseData.outer_state`: the two estimates.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "RayT" => TorusRayPhase Space
local notation "Base" => TorusPhase × Space
local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space
local notation "Seed" => Angles × ℝ × Space

/-- The coefficient of `X + √X` in (7.33). -/
@[expose] def rayGeomRateConst (C K : ℝ) : ℝ := 100 * C ^ 2 * rayOuterConst C K

/-- The error `o(1)` of (7.33). -/
@[expose] def rayGeomRateLoss (α ε C K : ℝ) : ℝ :=
  7 * rayOuterConst C K ^ 2 * α + 20 * (5 * C * K) ^ 4 * (C * ε) + 640 * α * (5 * C * K) ^ 9

variable {R₀ : ℝ} {ι : Type*} {S : GraphJoinPlateauLimitSymbols R₀} {f : Base → ℝ}
  {q α L K ε Λ d C c : ℝ} {rate : Angles}
  {center : ι → Metric.sphere (0 : Space) (nullSphereRadius (α * L))} {Gc : Seed → ℝ}

/-- (7.30) and (7.33) at a state. The angles `θ` are those of the state, and `v` is an arbitrary
control, compared with the copy speed `s √(1 + 2 α)`. -/
theorem RayGeomPhaseData.outer_state
    (hd : RayGeomPhaseData S f q α L K ε Λ d C c rate center Gc)
    (h : RayGeomRange α L K ε Λ C c K) (hBα : 16 * (α * rayOuterConst C K ^ 3) ≤ 1)
    (hCε : C * ε ≤ 1) {x : RayT} (hp : x.1 ∈ torusPhaseSet)
    (hx : x.2.1 ∈ closedBall (0 : Space) R₀) (hκ : rayGeomKappa α L x.2.1 ≤ K) (hk : 0 < S.k x)
    {θ : Angles} (hθ : (fun z ↦ f (rayGeomOrbit S.Ω x.1 z)) =ᶠ[𝓝 ((0 : ℝ), x.2.1)]
      outerSimilarityGraph α L (rayGeomSlice rate θ Gc))
    {s : ℝ} (hs : s ^ 2 = 1) {δ v V : ℝ} (hv : |v| ≤ V) :
    let J := nullSphereRadius (α * L)
    let κ := rayGeomKappa α L x.2.1
    let z : Profile := (0, κ, (sphereNormalize x.2.1 : Space))
    let R := phaseGraphRadial (rayGeomSlice rate θ Gc)
    let X := (1 - s * S.pathCosine (pathOuterCoordinate f) x) / α / R z
    let P₀ := κ - 1 / R z
    let u := (torusRayVelocity S.k S.mom S.Ω δ x v).2.1
    let B := rayOuterConst C K
    let e₀ := raySmallMotionError α (5 * C * K) B C (C * ε)
    let loss := raySmallMotionLip α (5 * C * K) B * |v - s * √(1 + 2 * α)|
    0 ≤ (1 - s * S.pathCosine (pathOuterCoordinate f) x) / α ∧ 1 / (5 * C * K) ≤ R z ∧ R z ≤ C ∧
      X / 4 - P₀ - (e₀ + loss) ≤ s * rayGeomKappaRate α L x.2.1 u ∧
      |rayGeomKappaRate α L x.2.1 u| ≤ 9 / 4 * X + |P₀| + e₀ + loss ∧
      ‖rayGeomAngleRate J x.2.1 u‖ ≤ 5 * C ^ 2 * B * √X + 2 * (5 * C * K) * (1 + V) * (C * ε) ∧
      |fderiv ℝ R z (1, 0, 0) / R z| ≤ C / Λ ^ 2 ∧
      |torusRayError S.k S.mom S.Ω x - (1 + κ * fderiv ℝ R z (0, 1, 0) / R z +
        fderiv ℝ R z (1, 0, 0) / R z)| ≤ rayGeomRateConst C K * (X + √X) + rayGeomRateLoss α ε C K := by
  intro J κ z R X P₀ u B e₀ loss
  have hα := h.α_pos
  have hC := h.one_le_C
  have hC₀ : 0 < C := one_pos.trans_le hC
  have hJ : 0 < J := h.radius_pos
  have hx₀ := h.ne_zero hκ
  have hxq : x.2.1 ∈ ball (0 : Space) q := closedBall_subset_ball hd.radius_lt hx
  have hxc := ball_subset_closedBall hxq
  have hD := (hd.symbols.outer_pos hp hxc hx₀).ne'
  have hκ' : κ ∈ Icc (-(1 / 4 : ℝ)) K := ⟨hd.kappa_ge hα h.L_pos h.αL_lt hx, hκ⟩
  set P := 5 * C * K with hPdef
  have hP₁ : 1 ≤ P := by
    have := mul_le_mul hC h.two_le zero_le_two (zero_le_one.trans hC)
    linarith only [this, hPdef]
  have hP₀ : 0 < P := one_pos.trans_le hP₁
  have hc : RayGeomChartAt S.Ω f α L P (rayGeomSlice rate θ Gc) x.1 x.2.1 :=
    { smooth := hd.symbols.smooth
      α_pos := hα
      L_pos := h.L_pos
      L_le := h.L_le
      α_lt := h.α_lt
      one_le_radius := h.radius
      one_le := hP₁
      small := h.small
      ne_zero := hx₀
      germ := hθ
      bounds := hd.bounds.profileBounds hC h.one_le_Λ h.ε_pos.le h.ε_le h.two_le le_rfl θ hκ' _ }
  obtain ⟨hj, -⟩ := hd.bounds.outerCoeff hc hD hC h.one_le_Λ h.width h.ε_le h.two_le le_rfl hκ'
  set j := rayGeomPacketJet α J S.Ω f (x.1, x.2.1) with hjdef
  let m := rayGeomMomenta α J f x
  have hB₁ : 1 ≤ B := one_le_rayOuterConst hC h.two_le
  have hB₀ : 0 < B := one_pos.trans_le hB₁
  have hBP : B = 1300 * P ^ 8 := rfl
  have hB₂ : B ≤ B ^ 2 := le_self_pow₀ hB₁ two_ne_zero
  have hB₃ : B ^ 2 ≤ B ^ 3 := pow_le_pow_right₀ hB₁ (by norm_num)
  have hBα₁ : 16 * (α * B) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (hB₂.trans hB₃) hα.le
    change 16 * (α * B ^ 3) ≤ 1 at hBα
    linarith only [this, hBα]
  have hmag : j.magnitude α m = S.k x := hd.symbols.magnitude_state hα hJ hp hxc hx₀
  have hcos : j.cosine α m = S.pathCosine (pathOuterCoordinate f) x :=
    hd.symbols.cosine_state hα hJ hp hxc hx₀
  have hkj : 0 < j.magnitude α m := by rw [hmag]; exact hk
  -- the profile at the state
  obtain ⟨r₁, r₂, -⟩ := hd.bounds.radial hC h.one_le_Λ θ hκ' (sphereNormalize x.2.1)
  change R z ≤ C at r₂
  have hR₁ : 1 / P ≤ R z := hc.bounds.radial_lower
  have hR : 0 < R z := (div_pos one_pos hP₀).trans_le hR₁
  obtain ⟨-, s₂, -, -, -, s₆⟩ := hd.bounds.slow θ κ hκ' (sphereNormalize x.2.1)
  have hv₀ : 0 ≤ C * ε := mul_nonneg hC₀.le h.ε_pos.le
  have hV : ‖phaseGraphAngularGradient J (rayGeomSlice rate θ Gc) 0 κ (sphereNormalize x.2.1)‖ ≤
      C * ε :=
    s₂.trans (div_le_self hv₀ (Real.one_le_rpow h.one_le_Λ (by norm_num)))
  -- the motion
  obtain ⟨g₁, g₂⟩ := hd.symbols.velocity_rates hα hJ hp hxq hx₀ hk δ v
  rw [← hcos] at g₁
  obtain ⟨m₁, m₂, m₃⟩ := hc.small_motion hv₀ hCε hV hj hB₁ hC hBα₁ r₂ hkj hs hv g₁ g₂
  rw [← hjdef, hcos] at m₁ m₂ m₃
  obtain ⟨-, hgap, -⟩ := j.angular_le hj hB₀ hC₀ hkj hs
  rw [hcos] at hgap
  have hJ₀ : 0 ≤ (1 - s * S.pathCosine (pathOuterCoordinate f) x) / α := div_nonneg hgap hα.le
  refine ⟨hJ₀, hR₁, r₂, m₁, m₂, m₃, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hR]
    exact s₆
  -- the rate
  obtain ⟨t₁, t₂, t₃⟩ := hc.slow_jet hD
  obtain ⟨-, k₂, -⟩ := hc.radial_jet hD
  have hpow (n : ℕ) (hn : n ≤ 8) : P ^ n ≤ P ^ 8 := pow_le_pow_right₀ hP₁ hn
  have hP₈ : 1 ≤ P ^ 8 := one_le_pow₀ hP₁
  have hCr : |j.Cr| ≤ B / α := by
    have h₁ : |fderiv ℝ R z (0, 1, 0) / (2 * α * R z ^ 3)| ≤ P ^ 4 / α := by
      rw [abs_div, abs_of_pos (show 0 < 2 * α * R z ^ 3 by positivity),
        div_le_div_iff₀ (by positivity) hα]
      have h₂ : |fderiv ℝ R z (0, 1, 0)| ≤ P := hc.bounds.radial_radial
      have h₃ : 1 ≤ P ^ 3 * R z ^ 3 := by
        rw [← mul_pow]
        refine one_le_pow₀ ?_
        rwa [div_le_iff₀ hP₀, mul_comm] at hR₁
      calc |fderiv ℝ R z (0, 1, 0)| * α ≤ P * α * 1 := by rw [mul_one]; gcongr
        _ ≤ P * α * (2 * (P ^ 3 * R z ^ 3)) := by
          gcongr
          linarith only [h₃]
        _ = _ := by ring
    have h₂ := abs_sub_abs_le_abs_sub j.Cr (fderiv ℝ R z (0, 1, 0) / (2 * α * R z ^ 3))
    have h₃ : 400 * P ^ 7 ≤ 400 * P ^ 8 / α := by
      rw [le_div_iff₀ hα]
      calc 400 * P ^ 7 * α ≤ 400 * P ^ 8 * 1 := by
            gcongr
            · norm_num
            · exact h.α_lt.le
        _ = _ := mul_one _
    have h₄ : P ^ 4 / α ≤ P ^ 8 / α := div_le_div_of_nonneg_right (hpow 4 (by norm_num)) hα.le
    have h₅ : 0 ≤ P ^ 8 / α := by positivity
    have e₁ : B / α = 1300 * (P ^ 8 / α) := by rw [hBP]; ring
    have e₂ : 400 * P ^ 8 / α = 400 * (P ^ 8 / α) := by ring
    rw [e₁]
    change |j.Cr - _| ≤ _ at k₂
    linarith only [k₂, h₁, h₂, h₃, h₄, h₅, e₂]
  have hba : |fderiv ℝ (rayGeomB S.Ω f) (x.1, x.2.1) (rayGeomSlow J S.Ω f (x.1, x.2.1))| ≤ B * α := by
    refine t₁.trans ?_
    have := mul_le_mul_of_nonneg_left (hpow 7 (by norm_num)) hα.le
    have h₂ : 0 ≤ α * P ^ 8 := by positivity
    rw [hBP]
    linarith only [this, h₂]
  have hrate := j.abs_rate_sub_le hj hα hB₁ hC h.one_le_Λ hBα hCr hba
    (t₂.trans (by change _ ≤ 1300 * P ^ 8; linarith only [hpow 5 (by norm_num), hP₈]))
    (t₃.trans (by change _ ≤ 1300 * P ^ 8; linarith only [hpow 6 (by norm_num), hP₈])) hkj hs
  have herr := hd.symbols.error_outer hα hJ hp hxq hx₀ hk
  dsimp only at herr
  have herr' : torusRayError S.k S.mom S.Ω x = j.rate α m
      (fderiv ℝ (rayGeomB S.Ω f) (x.1, x.2.1) (rayGeomSlow J S.Ω f (x.1, x.2.1)))
      (fderiv ℝ (rayGeomC α J S.Ω f) (x.1, x.2.1) (rayGeomSlow J S.Ω f (x.1, x.2.1)))
      (fderiv ℝ (rayGeomU J S.Ω f) (x.1, x.2.1) (rayGeomSlow J S.Ω f (x.1, x.2.1))) /
        j.magnitude α m ^ 2 := by
    rw [hmag, eq_div_iff (pow_ne_zero 2 hk.ne')]
    exact herr
  rw [herr']
  have hbr := hc.clock_radial hv₀ hCε hV hD
  rw [hcos] at hrate
  -- the variable `X`
  set J₀ := (1 - s * S.pathCosine (pathOuterCoordinate f) x) / α
  have hX : 0 ≤ X := div_nonneg hJ₀ hR.le
  have hXJ : J₀ ≤ C * X := by
    have e₁ : J₀ = R z * X := by
      change J₀ = R z * (J₀ / R z)
      field_simp
    rw [e₁]
    gcongr
  have hsq : √J₀ ≤ C * √X := by
    refine (Real.sqrt_le_sqrt hXJ).trans ?_
    rw [Real.sqrt_mul hC₀.le]
    gcongr
    exact Real.sqrt_le_iff.mpr ⟨hC₀.le, le_self_pow₀ hC two_ne_zero⟩
  have f₁ : 100 * C * B * J₀ ≤ 100 * C ^ 2 * B * X := by
    calc 100 * C * B * J₀ ≤ 100 * C * B * (C * X) := by gcongr
      _ = _ := by ring
  have f₂ : 20 * C * B * √J₀ ≤ 100 * C ^ 2 * B * √X := by
    calc 20 * C * B * √J₀ ≤ 20 * C * B * (C * √X) := by gcongr
      _ = 20 * (C ^ 2 * B * √X) := by ring
      _ ≤ 100 * (C ^ 2 * B * √X) := by gcongr; norm_num
      _ = _ := by ring
  have f₃ : B * α ≤ B ^ 2 * α := by gcongr
  rw [rayGeomRateConst, rayGeomRateLoss, ← hPdef]
  change _ ≤ 100 * C ^ 2 * B * (X + √X) + (7 * B ^ 2 * α + _ + _)
  set 𝔢 := j.rate α m _ _ _ / j.magnitude α m ^ 2
  set ba := fderiv ℝ (rayGeomB S.Ω f) (x.1, x.2.1) (rayGeomSlow J S.Ω f (x.1, x.2.1))
  have g₃ := abs_sub_le 𝔢 (2 * j.br + ba) (1 + κ * fderiv ℝ R z (0, 1, 0) / R z +
    fderiv ℝ R z (1, 0, 0) / R z)
  have g₄ := abs_add_le (2 * j.br - (1 + κ * fderiv ℝ R z (0, 1, 0) / R z +
    fderiv ℝ R z (1, 0, 0) / R z)) ba
  have e₃ : 2 * j.br + ba - (1 + κ * fderiv ℝ R z (0, 1, 0) / R z + fderiv ℝ R z (1, 0, 0) / R z) =
    2 * j.br - (1 + κ * fderiv ℝ R z (0, 1, 0) / R z + fderiv ℝ R z (1, 0, 0) / R z) + ba := by ring
  rw [e₃] at g₃
  have hbr' : |2 * j.br - (1 + κ * fderiv ℝ R z (0, 1, 0) / R z + fderiv ℝ R z (1, 0, 0) / R z)| ≤
    20 * P ^ 4 * (C * ε) + 640 * α * P ^ 9 := hbr
  linarith only [hrate, hbr', hba, g₃, g₄, f₁, f₂, f₃]

end NLW
