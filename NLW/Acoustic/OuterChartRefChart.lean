module

public import NLW.Acoustic.OuterChartRefPoint
public import NLW.Acoustic.OuterChartRefLocalTame
public import NLW.Acoustic.OuterChartRefForce
public import NLW.Acoustic.OuterChartRefBackground
import all NLW.Acoustic.OuterChartRefLocal
import all NLW.Acoustic.OuterChartRefModel
import all NLW.Acoustic.OuterDampingAmbient
import NLW.Acoustic.OuterDampingPrefix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The chart solutions as comparison functions

Section 6.3, (6.9), on the angular charts, in the form `OuterExactPointBounds .outgoing` which the
comparison on the sphere consumes. The comparison function is a potential of the chart read on the
section. It is smooth on the whole section, so that no cutoff is needed. The estimates hold over the
points of the sphere whose slow coordinates divided by the radius are small.
-/

public section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Angles" => ℝ × ℝ
local notation "MixedLetter" => AcousticMixedLetter

/-- What is used about a solution on an angular chart at the point `ζ` of the chart, with `ζ.1 = t`.

* `g` is a smooth periodic potential whose velocity on the graphs is `R^out + w` near `ζ`. That it
solves the   flat equation is a separate hypothesis in the theorems below.
* The speed factor `d` of the graph and the time coefficient `A` have bounds from above and below,
the velocity   has a lower bound, and the height is at most `4` in absolute value.
* The coefficients satisfy the weighted bounds through the order `M` with the constant `C`.
* The height and the potential have derivatives of polynomial size through the order `M + 2`. -/
structure OuterChartRefSolution (ε C s : ℝ) (M q : ℕ) (O : OuterProfile) (F : OuterFrame)
    (g w : OuterChartPoint → ℝ) (p : Fin 2 → OuterChartPoint → ℝ) (ζ : OuterChartPoint) : Prop where
  profile_smooth : O.Smooth
  profile_periodic : OuterChartPeriodic O.Q
  smooth : ContDiff ℝ ∞ g
  periodic : OuterChartPeriodic g
  outgoing_ne : ∀ ζ, O.speed F ε ζ ≠ 0
  velocity_ne : ∀ ζ, O.speed F ε ζ + w ζ ≠ 0
  velocity : ∀ᶠ ζ in 𝓝 ζ, OuterProfile.radialVelocity g (O.graphPoint ε ζ) = O.speed F ε ζ + w ζ
  speed_lower : 1 / 2 ≤ O.d ε ζ
  speed_upper : O.d ε ζ ≤ 2
  velocity_lower : 3 / 4 ≤ O.speed F ε ζ + w ζ
  time_lower : 3 / 4 * s ≤ (O.system F ε w p).A ζ
  time_upper : (O.system F ε w p).A ζ ≤ 3
  height_upper : |O.height ε ζ| ≤ 4
  bounds : OuterChartRefChartBounds ε C M O F w p ζ
  height_word : OuterChartRefBounded 1 1 (M + 2) (ε ^ q)⁻¹ (O.height ε) ζ
  potential_word : OuterChartRefBounded 1 1 (M + 2) (ε ^ q)⁻¹ g (O.graphPoint ε ζ)

/-- Section 6.3, (6.9), for a chart solution at a point of the sphere, in the form
`OuterExactPointBounds`. The net of the constants: the frequencies `Ω` and the order `M`; the
function `p₀`; the constant `C` of the chart bounds; the constants `C'` and `Cr` of the words and of
the transport; the power `q` of the polynomial bounds; then the radius `ε ^ P`, the accuracy `ε ^
a`, and `N`, `ε₀`. The comparison function is `g` read on the section. Assumed are `|α| ≤ ε ^ N`, `J
≥ ε ^ (-N)`, `ε² ≤ s ≤ 2`, slow coordinates at most `ε ^ N` times the radius, the properties
`OuterChartRefSolution` at the point, and that at times converging to `t` the height is that of the
profile near the direction and `g` solves the flat equation near the graphs. The lower bound of the
time matrix is `s / 8`. -/
theorem exists_outerChartRef_chart_pointBounds {pole : UnitSphere} {ρ : Space → UnitSphere}
    (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) {r : ℝ}
    (hcap : ∀ y, (ρ y : Space) ∈ acousticSphericalCap pole r) (Ω : Angles) (M : ℕ) :
    ∃ p₀ : ℕ → ℕ, ∀ C ≥ (0 : ℝ), ∃ C' ≥ (0 : ℝ), ∃ Cr ≥ (1 : ℝ), ∀ q : ℕ, ∀ P ≥ p₀ q, ∀ a ≥ 4, ∃ N : ℕ,
      ∃ ε₀ > (0 : ℝ), ∀ {ε α L J s s₀ : ℝ} {e : Fin 2 → Space} {F : OuterFrame} {O : OuterProfile} {g w : OuterChartPoint → ℝ}
        {p : Fin 2 → OuterChartPoint → ℝ} {h : Phys → ℝ} {t : ℝ} {θ : Angles} {y : UnitSphere},
      ε < ε₀ → OuterChartRefSetting ε J Ω e F → |α| ≤ ε ^ N → |L| ≤ 1 → ε ^ 2 ≤ s → s ≤ 2 → s₀ ≤ s →
      ContDiff ℝ ∞ h → AcousticPhysicalPeriodic h → (∀ x, fderiv ℝ h x (1, (0, 0), 0) ≠ 0) →
      (ε ^ N)⁻¹ ≤ J → (∀ v, |⟪e v, (ρ (y : Space) : Space)⟫_ℝ| ≤ ε ^ N) →
      OuterChartRefSolution ε C s M q O F g w p
        (outerChartRefMap ε (ε * J) e F (t, (θ, (ρ (y : Space) : Space)))) →
      (∃ᶠ τ in 𝓝 t, OuterChartRefGraph ε J e F O h τ (ρ (y : Space)) ∧ ∀ᶠ ζ in 𝓝 ((τ, (outerChartRefMap ε
        (ε * J) e F (t, (θ, (ρ (y : Space) : Space)))).2) : OuterChartPoint),
          OuterProfile.flatResidual F ε L g (O.graphPoint ε ζ) = 0) →
      OuterExactPointBounds .outgoing M C' (s / 8) (ε ^ P)⁻¹ (ε ^ (1 / 2 : ℝ)) (ε ^ (9 / 4 : ℝ)) ε (ε ^ P)
        (ε ^ a) s₀ Cr ε α L J Ω (outerExactCapWord .outgoing ε J Ω h
          (fun z ↦ g (outerChartRefMap ε (ε * J) e F z)) pole ρ (t, (θ, (y : Space)))) := by
  choose qb εb hεb hBg using fun q ↦ exists_outerChartRef_capWord_le hρ hcap Ω M (q + 1)
  obtain ⟨p₀, hpt⟩ := exists_outerChartRef_pointBounds Ω M
  refine ⟨fun q ↦ p₀ (qb q), fun C hC ↦ ?_⟩
  obtain ⟨C₁, hC₁, hloc⟩ := exists_outerChartRef_local_tame hρ hcap M hC
  obtain ⟨C₂, hC₂, hpt⟩ := hpt C₁ hC₁
  refine ⟨C₂, hC₂, 6 * C₁ + 1, by linarith only [hC₁], fun q P hP a ha ↦ ?_⟩
  obtain ⟨N₁, ε₁, hε₁₀, hpt⟩ := hpt (qb q) P hP a ha
  replace hεb := hεb q
  replace hBg := @hBg q
  obtain ⟨N₂, ε₂, hε₂₀, hforce⟩ := exists_outerChartRef_forcing hρ hcap M (q + 1) hC a
  obtain ⟨K, hK, hmap⟩ := exists_outerChartRefTame_map (M + 2) C
  have hK₀ := zero_le_one.trans hK
  refine ⟨N₁ + N₂ + 2, min (min (εb q) ε₁) (min ε₂ (1 / (K + 4 * C₁ + 2))), by positivity, ?_⟩
  set N := N₁ + N₂ + 2 with hN
  intro ε α L J s s₀ e F O g w p h t θ y hεm S hα hL hs hs₂ hs₀ hh hhp hrate hJN hX H hres
  have hε := S.eps_pos
  have hε₁ := S.eps_le
  have hεb' := (hεm.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
  have hε₁' := (hεm.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
  have hε₂' := (hεm.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hsum : ε * (K + 4 * C₁ + 2) ≤ 1 := ((lt_div_iff₀ (by positivity)).mp
    ((hεm.trans_le (min_le_right _ _)).trans_le (min_le_right _ _))).le
  have p₁ := mul_nonneg hε.le hK₀
  have p₂ := mul_nonneg hε.le hC₁
  have hpow {m n : ℕ} (hmn : m ≤ n) : ε ^ n ≤ ε ^ m := pow_le_pow_of_le_one hε.le hε₁ hmn
  have hJ₀ : 0 < J := zero_lt_one.trans_le S.one_le
  have hJκ : J⁻¹ ≤ ε ^ N := inv_le_of_inv_le₀ (pow_pos hε N) hJN
  have hJε : ε⁻¹ ≤ J := by
    refine le_trans (inv_anti₀ (pow_pos hε N) ?_) hJN
    exact (hpow (by omega : 1 ≤ N)).trans_eq (pow_one ε)
  let Ψ := outerChartRefMap ε (ε * J) e F
  let x₀ : Phys := (t, (θ, (ρ (y : Space) : Space)))
  set ζ₀ := Ψ x₀ with hζ₀
  have hy : ‖(ρ (y : Space) : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp (ρ (y : Space)).2
  have he (v : Fin 2) : ‖e v‖ ≤ 1 := by
    have h₁ := S.frame v v
    rw [ite_eq_left rfl, real_inner_self_eq_norm_sq] at h₁
    exact (sq_le_one_iff₀ (norm_nonneg _)).mp h₁.le
  have hq : K * (ε ^ q)⁻¹ ≤ (ε ^ (q + 1))⁻¹ := by
    rw [pow_succ, mul_inv, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr (pow_pos hε q)).le
    rw [← one_div, le_div_iff₀ hε]
    linarith only [hsum, p₂, hε]
  -- The words of the height and of the potential on the section.
  have hgr : ∃ᶠ τ in 𝓝 t, OuterChartRefGraph ε J e F O h τ (ρ (y : Space)) := hres.mono fun τ hτ ↦ hτ.1
  have hwords := outerChartRef_words_of_frequently hgr hh hhp H.profile_smooth H.profile_periodic θ
  have hhw (v : List MixedLetter) (hv : v.length ≤ M + 2) : |dampingAmbientWord J h v x₀| ≤ (ε ^ (q + 1))⁻¹ := by
    have h₁ := ((hmap (F := F) (e := e) (z := x₀) hε.ne' S.one_le one_pos le_rfl one_pos le_rfl he
      H.bounds.fast hy.le).1 H.height_word).all le_rfl v hv
    rw [mixedWordWeight_one_one, one_mul] at h₁
    have h₂ := hwords v
    change dampingAmbientWord J h v x₀ = _ at h₂
    rw [h₂]
    exact h₁.trans hq
  have hfoot : Ψ (h x₀, x₀.2) = O.graphPoint ε ζ₀ := Prod.ext (hwords []) rfl
  have hGw (v : List MixedLetter) (hv : v.length ≤ M + 2) :
      |dampingAmbientWord J (fun z ↦ g (Ψ z)) v (h x₀, x₀.2)| ≤ (ε ^ (q + 1))⁻¹ := by
    have h₁ := ((hmap (F := F) (e := e) (z := (h x₀, x₀.2)) hε.ne' S.one_le one_pos le_rfl one_pos le_rfl he
      H.bounds.fast hy.le).1 (f := g) (B := (ε ^ q)⁻¹) (by
        change OuterChartRefBounded 1 1 (M + 2) (ε ^ q)⁻¹ g (Ψ (h x₀, x₀.2))
        rw [hfoot]
        exact H.potential_word)).all le_rfl v hv
    rw [mixedWordWeight_one_one, one_mul] at h₁
    exact h₁.trans hq
  have hhx : h x₀ = O.height ε ζ₀ := hwords []
  have hratex : dampingAmbientWord J h [none] x₀ = -O.d ε ζ₀ := by
    refine (hwords [none]).trans ?_
    refine (outerChartRef_letter (J := J) (e := e) (F := F) hε.ne' hJ₀.ne'
      (outerChartRef_contDiff_height (ε := ε) H.profile_smooth) x₀).1.trans ?_
    exact outerChartRef_time_height H.profile_smooth _
  have hd₀ : 0 < O.d ε ζ₀ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le H.speed_lower
  have hratea : |dampingAmbientWord J h [none] x₀| = O.d ε ζ₀ := by rw [hratex, abs_neg, abs_of_pos hd₀]
  have hGs : ContDiff ℝ ∞ fun z ↦ g (Ψ z) := H.smooth.comp Ψ.contDiff
  have hbq := hBg (θ := θ) (y := y) hε hεb' S.one_le hh hrate hGs
    (by change |h x₀| ≤ 4; rw [hhx]; exact H.height_upper) (hratea ▸ H.speed_lower) (hratea ▸ H.speed_upper)
      (fun v _ hv ↦ hhw v hv) hGw
  have hκε : ε ^ N ≤ ε ^ 2 := hpow (by omega)
  obtain ⟨⟨d₁, g₁, hS⟩, hAw, hcw, hgeo, hB₁, hB₂, hB₃⟩ := hloc p (θ := θ) (y := y) S H.profile_smooth
    H.profile_periodic H.smooth H.outgoing_ne H.velocity_ne hh hhp hrate hJκ hκε hX hgr
      H.velocity H.bounds
  have hrw := hforce p (L := L) (θ := θ) (y := y) hε₂' S H.profile_smooth H.profile_periodic H.smooth
    H.outgoing_ne H.velocity_ne hh hhp hrate (hJκ.trans (hpow (by omega)))
      (fun v ↦ (hX v).trans (hpow (by omega))) H.velocity H.bounds
        (fun v _ hv ↦ hhw v (by omega)) ⟨H.smooth, fun u hu ↦ (H.potential_word.word u hu).trans
          (inv_anti₀ (pow_pos hε _) (hpow (Nat.le_succ q)))⟩ hres
  -- The time coefficient.
  have hκ : C₁ * (ε ^ N) ^ 2 ≤ s / 4 := by
    have h₁ : (ε ^ N) ^ 2 ≤ ε ^ 2 * ε := by
      calc (ε ^ N) ^ 2 ≤ (ε ^ 2) ^ 2 := pow_le_pow_left₀ (pow_pos hε N).le hκε 2
        _ = ε ^ 4 := by ring
        _ ≤ ε ^ 3 := hpow (by norm_num)
        _ = ε ^ 2 * ε := by ring
    have h₂ : C₁ * (ε ^ 2 * ε) ≤ ε ^ 2 * (1 / 4) := by
      calc C₁ * (ε ^ 2 * ε) = ε ^ 2 * (ε * C₁) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hsum, p₁, hε]) (sq_nonneg ε)
    have h₃ := mul_le_mul_of_nonneg_left h₁ hC₁
    linarith only [h₂, h₃, hs]
  have hA := abs_le.mp (hB₃.trans hκ)
  exact hpt hε hε₁' (hα.trans (hpow (by omega))) hL hJε hs hs₂ hs₀
    (contDiff_outerExactCapBackground hε.ne' hh hGs hrate hρ hcap) hgeo hbq (hB₁ ▸ H.speed_lower)
      (by rw [hB₁]; linarith only [H.speed_upper]) (hB₂ ▸ H.velocity_lower)
        (by linarith only [hA.1, H.time_lower]) (by linarith only [hA.2, H.time_upper, hs₂]) hS hAw hcw hrw

end NLW
