module

public import NLW.Acoustic.SeedLinearizedIdentity
public import NLW.Acoustic.SeedTrialOpFarOperator
public import NLW.Acoustic.SeedTrialOpWaveActual
import NLW.Acoustic.SeedTrialOpFarCoeff
import NLW.Acoustic.SeedTrialOpFarTame
import NLW.Angular.ConeSurface
import NLW.Angular.InwardRadialTaper
import NLW.Radial.JetBox
import NLW.Radial.JoinedLinearBaseInverse
import NLW.Radial.JoinedLinearOrderTangent
import NLW.Radial.SmallProductTangential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The approximation of the base in the two charts

Section 6.1 and Section 6.5. The outer representation `A` of the inward correction `U` is only
determined on the unit sphere for `κ < K`, where it vanishes for `κ > K / 2`. With a cutoff in `κ`
it becomes a function which vanishes for `κ > 0.9 K` and has the same values on the unit sphere for
`κ < K`. It satisfies the same conditions, and in the coordinates of the ball it is the nonradial
approximation with its cutoff.
-/

public section

open Filter Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Cell" => Angles × Space
local notation "Cover" => Angles × ℝ × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer

section Cut

variable (q : JoinedParams)

/-- A cutoff which is one for `κ ≤ 0.7 K` and zero for `κ ≥ 0.8 K`. -/
private noncomputable def baseCut (x : ℝ) : ℝ := 1 - Real.smoothTransition (10 * ((1 + q.ε * x) / q.K) - 7)

private theorem contDiff_baseCut : ContDiff ℝ ∞ (baseCut q) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_const.mul
    ((contDiff_const.add (contDiff_const.mul contDiff_id)).div_const _)).sub contDiff_const))

private theorem baseCut_eq_one {x : ℝ} (h : 1 + q.ε * x ≤ 7 / 10 * q.K) : baseCut q x = 1 := by
  have h₁ : (1 + q.ε * x) / q.K ≤ 7 / 10 := (div_le_iff₀ q.K_pos).2 h
  rw [baseCut, Real.smoothTransition.zero_of_nonpos (by linarith only [h₁]), sub_zero]

private theorem baseCut_eq_zero {x : ℝ} (h : 8 / 10 * q.K ≤ 1 + q.ε * x) : baseCut q x = 0 := by
  have h₁ : 8 / 10 ≤ (1 + q.ε * x) / q.K := (le_div_iff₀ q.K_pos).2 h
  rw [baseCut, Real.smoothTransition.one_of_one_le (by linarith only [h₁]), sub_self]

/-- The outer representation of the approximation with the cutoff in `κ`. -/
noncomputable def seedLinearizedCutBase (A : Smooth) : Smooth :=
  joinedSmoothRadialFunction (baseCut q) (contDiff_baseCut q) * A

variable {q} {A : Smooth} {U : Cover → ℝ}

private theorem cutBase_apply (A : Smooth) (w : Outer) :
    (seedLinearizedCutBase q A : Outer → ℝ) w = baseCut q w.1 * (A : Outer → ℝ) w := rfl

theorem seedLinearizedCutBase_eq_zero {w : Outer} (h : 9 / 10 * q.K < 1 + q.ε * w.1) :
    (seedLinearizedCutBase q A : Outer → ℝ) w = 0 := by
  rw [cutBase_apply, baseCut_eq_zero q (by linarith only [h, q.K_pos]), zero_mul]

/-- On the unit sphere, for `κ < K`, the cutoff does not change the values. -/
private theorem cutBase_eq (hA : SeedTrialOpRepresents q U A) {w : Outer} (hw : ‖w.2.2‖ = 1)
    (h₁ : 1 + q.ε * w.1 < q.K) (hK : 4 ≤ q.K) : (seedLinearizedCutBase q A : Outer → ℝ) w = (A : Outer → ℝ) w := by
  rw [cutBase_apply]
  rcases le_or_gt (1 + q.ε * w.1) (7 / 10 * q.K) with h | h
  · rw [baseCut_eq_one q h, one_mul]
  · have h₂ : 1 - 3 / 4 * q.ε ^ (1 / 8 : ℝ) < 1 + q.ε * w.1 := by
      have h₃ : 0 ≤ q.ε ^ (1 / 8 : ℝ) := Real.rpow_nonneg q.eps_pos.le _
      linarith only [h, hK, h₃]
    have h₃ : 1 / 2 ≤ (1 + q.ε * w.1) / q.K := by
      rw [le_div_iff₀ q.K_pos]
      linarith only [h, q.K_pos]
    rw [hA w hw h₂ h₁, inwardRadialCutoff, Real.smoothTransition.zero_of_nonpos (by linarith only [h₃]), zero_mul,
      mul_zero]

theorem SeedTrialOpRepresents.seedLinearized_cutBase (hA : SeedTrialOpRepresents q U A) (hK : 4 ≤ q.K) : SeedTrialOpRepresents q U (seedLinearizedCutBase q A) := fun w hw h₁ h₂ => by
  rw [cutBase_eq hA hw h₂ hK]
  exact hA w hw h₁ h₂

end Cut

section Congr

variable {q : JoinedParams} {S : Set ℝ} {u u' : Smooth} {z : Outer}

/-- The first derivative along `∂_κ` at a point of the unit sphere depends only on the values on the sphere. -/
private theorem firstAt_congr (hS : IsOpen S) (hz : z ∈ joinedLinearOrderLocus S)
    (h : ∀ w ∈ joinedLinearOrderLocus S, (u : Outer → ℝ) w = (u' : Outer → ℝ) w) :
    seedTrialOpFirstAt q u z none = seedTrialOpFirstAt q u' z none := by
  have hl (j : Option (Fin 2 ⊕ Fin 3)) : (joinedLinearOrderLetter q.S j u : Outer → ℝ) z =
      (joinedLinearOrderLetter q.S j u' : Outer → ℝ) z := by
    have h₁ := joinedLinearOrder_letter_eq_zero (S := q.S) hS (u := u - u')
      (fun w hw => sub_eq_zero.2 (h w hw)) j z hz
    rw [map_sub] at h₁
    exact sub_eq_zero.1 h₁
  let ev : Smooth →ₐ[ℝ] ℝ := (Pi.evalAlgHom ℝ (fun _ : Outer => ℝ) z).comp (joinedSmoothAlgebra Outer).val
  have h₁ : ev (joinedSmoothRadial u) = ev (joinedSmoothRadial u') := hl none
  have h₂ (i : Fin 2) : ev (joinedSmoothLetter q.S (Sum.inl i) u) = ev (joinedSmoothLetter q.S (Sum.inl i) u') :=
    hl (some (Sum.inl i))
  have h₃ : ev (seedTrialOpHat q none u) = ev (seedTrialOpHat q none u') := by
    have h₄ (v : Smooth) : ev (seedTrialOpHat q none v) = ev (joinedSmoothRadial v) - ev (seedTrialOpTurnField q) *
        (q.Ω.1 * ev (joinedSmoothLetter q.S (Sum.inl 0) v) + q.Ω.2 * ev (joinedSmoothLetter q.S (Sum.inl 1) v)) := rfl
    rw [h₄, h₄, h₁, h₂, h₂]
  change ev (seedTrialOpShellFirst q u none) = ev (seedTrialOpShellFirst q u' none)
  rw [seedTrialOpShellFirst, seedTrialOpShellFirst, map_add, map_add, map_smul, map_smul, h₃]

private theorem isOpen_height (a b : ℝ) : IsOpen {x : ℝ | a < 1 + q.ε * x ∧ 1 + q.ε * x < b} :=
  (isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_id))).inter
    (isOpen_lt (continuous_const.add (continuous_const.mul continuous_id)) continuous_const)

end Congr

/-- The conditions on the correction of the base hold for the function with the cutoff. -/
private theorem correction_cutBase {q : JoinedParams} {A : Smooth} {U : Cover → ℝ} {m a : ℕ}
    (hA : SeedTrialOpCorrection m a q A) (hU : SeedTrialOpRepresents q U A)
    (hK : 4 ≤ q.K) (h₀ : ∀ z, SeedTrialOpFarRegion q z → 1 ≤ q.ε⁻¹ ^ a * (2 * seedTrialOpFirstAt q 0 z none)) :
    SeedTrialOpCorrection m a q (seedLinearizedCutBase q A) := by
  have hle : 0 ≤ q.ε⁻¹ ^ a := pow_nonneg (inv_nonneg.2 q.eps_pos.le) _
  -- the two cases
  have hin {z : Outer} (hz : SeedTrialOpFarRegion q z) (h : 1 + q.ε * z.1 < q.K) :
      z ∈ joinedLinearOrderLocus {x | 8 / 10 < 1 + q.ε * x ∧ 1 + q.ε * x < q.K} :=
    ⟨⟨by linarith only [hz.lower], h⟩, hz.norm⟩
  have heq (w : Outer) (hw : w ∈ joinedLinearOrderLocus {x | 8 / 10 < 1 + q.ε * x ∧ 1 + q.ε * x < q.K}) :
      (seedLinearizedCutBase q A : Outer → ℝ) w = (A : Outer → ℝ) w := cutBase_eq hU hw.2 hw.1.2 hK
  have hout {z : Outer} (hz : SeedTrialOpFarRegion q z) (h : q.K ≤ 1 + q.ε * z.1) :
      z ∈ joinedLinearOrderLocus {x | 9 / 10 * q.K < 1 + q.ε * x ∧ 1 + q.ε * x < 2 * q.K} :=
    ⟨⟨by linarith only [h, hK], by linarith only [hz.upper, hK]⟩, hz.norm⟩
  have heq₀ (w : Outer) (hw : w ∈ joinedLinearOrderLocus {x | 9 / 10 * q.K < 1 + q.ε * x ∧ 1 + q.ε * x < 2 * q.K}) :
      (seedLinearizedCutBase q A : Outer → ℝ) w = ((0 : Smooth) : Outer → ℝ) w :=
    seedLinearizedCutBase_eq_zero hw.1.1
  refine ⟨mul_mem (radialFunction_mem_smallPeriodic (contDiff_baseCut q)) hA.periodic, fun z hz => ?_, fun z hz => ?_⟩
  · rcases lt_or_ge (1 + q.ε * z.1) q.K with h | h
    · exact (joinedLinearOrder_jet_congr (isOpen_height _ _) (hin hz h) m heq).trans_le (hA.jet_le z hz)
    · exact ((joinedLinearOrder_jet_congr (isOpen_height _ _) (hout hz h) m heq₀).trans
        (smallJet_zero _ _ _)).trans_le hle
  · rcases lt_or_ge (1 + q.ε * z.1) q.K with h | h
    · rw [firstAt_congr (isOpen_height _ _) (hin hz h) heq]
      exact hA.low z hz
    · rw [firstAt_congr (isOpen_height _ _) (hout hz h) heq₀]
      exact h₀ z hz

/-- The two forms of the cutoff of the approximation. -/
private theorem inwardRadialCutoff_eq {K κ : ℝ} (hK : 0 < K) :
    inwardRadialCutoff (κ / K) = 1 - acousticRamp (K / 4) (K / 2) κ := by
  have h (s : ℝ) : Real.smoothTransition (1 - s) = 1 - Real.smoothTransition s := by
    have h₁ := Real.smoothTransition.pos_denom s
    rw [Real.smoothTransition, Real.smoothTransition, sub_sub_cancel, eq_sub_iff_add_eq, add_comm (expNegInvGlue (1 - s)),
      ← add_div, add_comm (expNegInvGlue (1 - s)), div_self h₁.ne']
  have h₂ : (κ - K / 4) / (K / 2 - K / 4) = 4 * (κ / K) - 1 := by
    field_simp
    ring
  rw [inwardRadialCutoff, acousticRamp, h₂, ← h]
  congr 1
  ring

/-- The inward correction in the coordinates of the ball. -/
theorem SeedTrialOpRepresents.seedLinearized {q : JoinedParams} {A : Smooth} {U : Cover → ℝ}
    (hA : SeedTrialOpRepresents q U A) {low : ℝ} (hlow : 1 - 3 / 4 * q.ε ^ (1 / 8 : ℝ) ≤ low) :
    SeedLinearizedRepresents q low (fun x => U ((2 * Real.pi) • x.1, x.2)) A := fun y h₁ h₂ => by
  have hy : y.2 ≠ 0 := by
    intro h
    have h₃ := q.three_mul_K_lt_ballKappa_zero
    rw [← h] at h₃
    linarith only [h₃, h₂, q.K_pos]
  have hκ : 1 + q.ε * (q.readPoint y).1 = q.ballKappa y.2 := q.one_add_eps_ballOuter y.2
  have hn : ‖(q.readPoint y).2.2‖ = 1 := by
    change ‖‖y.2‖⁻¹ • y.2‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]
  have h₃ := hA (q.readPoint y) hn (by rw [hκ]; exact hlow.trans_lt h₁) (by rw [hκ]; exact h₂)
  have hξ : radialXi q.α q.L (q.ballKappa y.2) = JoinedParams.hyperbolicRadius y.2 :=
    radialXi_radialKappa q.alpha_pos q.L_pos _
  have hang : (q.readPoint y).2.1 + q.phaseAt (JoinedParams.hyperbolicRadius y.2) • q.Ω = y.1 := sub_add_cancel _ _
  have hdir : (q.readPoint y).2.2 = (sphereNormalize y.2 : Space) := (coe_sphereNormalize_of_ne_zero hy).symm
  rw [hκ, hξ, hang, hdir, inwardRadialCutoff_eq q.K_pos] at h₃
  exact h₃

/-- Section 6.1 and Section 6.5: for all small `ε`, the outer representation of an inward correction
`U` with the cutoff in `κ` satisfies the conditions `SeedTrialOpCorrection` of the same order and
with the same exponent, it represents `U` on the unit sphere and in the coordinates of the ball, and
it vanishes for `κ > 0.9 K`. If `P₁` is in the wave class and is the large coefficient of `U` on the
unit sphere, then the condition `SeedTrialOpWaveBase` holds for it. How small `ε` must be depends on
the constants of the wave class. -/
theorem eventually_seedLinearizedCutBase (m a : ℕ) (ha : 2 ≤ a) {N : ℕ} (cW : ℝ) (W : JoinedWaveClass N)
    (Ω₀ : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → ‖q.Ω‖ ≤ Ω₀ →
        ∀ (U : Cover → ℝ) (A P₁ : Smooth), SeedTrialOpCorrection (m + 3) a q A → SeedTrialOpRepresents q U A →
          q.IsWave (m + 1) cW W P₁ → (∀ z : Outer, ‖z.2.2‖ = 1 → (P₁ : Outer → ℝ) z =
            waveActualOuter q.ε q.α (q.ε ^ 2 * q.ℓ) q.v q.K U z) →
          SeedTrialOpCorrection (m + 3) a q (seedLinearizedCutBase q A) ∧
            SeedTrialOpWaveBase (m + 2) a q (seedLinearizedCutBase q A) P₁ ∧
            ∀ low : ℝ, 1 - 3 / 4 * ε ^ (1 / 8 : ℝ) ≤ low →
              SeedLinearizedRepresents q low (fun x => U ((2 * Real.pi) • x.1, x.2)) (seedLinearizedCutBase q A) := by
  obtain ⟨M₀, hM₀⟩ := exists_seedTrialOpFar_spreadable 0 0 a ha
  obtain ⟨c₀, hgood⟩ := exists_seedTrialOpFarGood 0 0 a M₀
  filter_upwards [eventually_seedTrialOpFar_place (m + 1) a 0 Ω₀ hℓ, eventually_seedTrialOpWaveBase m a cW W hℓ,
    hgood ℓ Ω₀ hℓ, self_mem_nhdsWithin]
    with ε hplace hwave hgood hε₀ p hp hpε q hε hq hα hΩ U A P₁ hA hU hP hP₁
  obtain ⟨hrange, -, -, hpl⟩ := hplace p hp hpε q hε hq hα hΩ A hA
  have hcorr := correction_cutBase hA hU hrange.four_le_K fun z hz => ((hpl z hz).zero ha).low
  have hrep := hU.seedLinearized_cutBase hrange.four_le_K
  have hz : ∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet 5 none 0) ≤ 0 := fun y =>
    (seedLinearized_fieldNorm_zero q 5 none (some y)).le
  have hG := ((hgood p hp hpε q hε hq hα hΩ _ le_rfl (hcorr.of_le (by omega))).2.2 (m := 5) le_rfl none 0 hz
    (pow_nonneg (le_of_lt hε₀) _)).1
  refine ⟨hcorr, hwave p hp hpε q hε hq hα U _ P₁ hP hP₁ hrep (hM₀ q _ _ hG).2.2.1, fun low hlow => ?_⟩
  exact hrep.seedLinearized (by rw [hε]; exact hlow)

end NLW
