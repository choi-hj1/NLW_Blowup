module

public import NLW.Acoustic.OuterChartRefGamma
public import NLW.Acoustic.OuterChartRefClass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The words of the connection of a height

Section 6.3, for the proof of (6.9). The entries of the connection of the section of a height are at
most `ε⁻²` times a constant times `σ (1 + σ) (1 + σ (1 + σ)) + J⁻¹`, where `σ` bounds the shears and
the derivatives of the rate and of the shears. The constant depends on the order and on the bound
`c` of the reciprocal rate and of the frame only (`OuterChartRefHeightBounds.gamma`). -/

public section

open Set
open scoped BigOperators ContDiff

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Angles" => ℝ × ℝ

/-- The bounds of the scalars of a height read at a map `X` of the slab, at a point `q`. -/
structure OuterChartRefHeightBounds (J lam c σ : ℝ) (Ω : Angles) (M : ℕ) (h : Phys → ℝ) (pole : UnitSphere)
    (X : ℝ × E → Phys) (q : ℝ × E) : Prop where
  one_le : 1 ≤ c
  nonneg : 0 ≤ σ
  inverse : OuterChartRefTame J lam lam 1 M c (fun z ↦ (outerChartRefRate h (X z))⁻¹) q
  shear : ∀ k, OuterChartRefTame J lam lam 1 M σ (fun z ↦ outerChartRefShear J Ω h k (X z)) q
  rate_gen : ∀ a, OuterChartRefTame J lam lam 1 M σ (fun z ↦ outerChartRefGen J Ω (outerChartRefRate h) a (X z)) q
  shear_gen : ∀ k a, OuterChartRefTame J lam lam 1 M σ
    (fun z ↦ outerChartRefGen J Ω (outerChartRefShear J Ω h k) a (X z)) q
  angle : ∀ i l, OuterChartRefTame J lam lam 1 M c (fun z ↦ outerChartRefAngle pole i l (X z).2.2) q
  turn : ∀ i j l, OuterChartRefTame J lam lam 1 M c (fun z ↦ outerChartRefTurn pole i j l (X z).2.2) q

variable {ε J lam c σ : ℝ} {Ω : Angles} {M : ℕ} {h : Phys → ℝ} {pole : UnitSphere} {X : ℝ × E → Phys}
  {q : ℝ × E}

private theorem unit_mul {f : ℝ × E → ℝ} {C : ℝ} (hf : OuterChartRefTame J lam lam 1 M C f q) (p : Prop)
    [Decidable p] : OuterChartRefTame J lam lam 1 M C (fun z ↦ f z * (if p then 1 else 0)) q := by
  have h₁ := (hf.const_mul (if p then 1 else 0)).mono zero_le_one (D := C) (by
    split_ifs
    · rw [abs_one, one_mul]
    · rw [abs_zero, zero_mul]
      exact hf.nonneg)
  exact h₁.congr (Filter.Eventually.of_forall fun z ↦ mul_comm _ _)

namespace OuterChartRefHeightBounds

theorem shear_mul (H : OuterChartRefHeightBounds J lam c σ Ω M h pole X q) (hl : 0 < lam) (k : Fin 4) :
    OuterChartRefTame J lam lam 1 M (2 ^ M * (c * σ))
      (fun z ↦ (outerChartRefRate h (X z))⁻¹ * outerChartRefShear J Ω h k (X z)) q :=
  H.inverse.mul (H.shear k) hl hl zero_le_one le_rfl

theorem rate_mul (H : OuterChartRefHeightBounds J lam c σ Ω M h pole X q) (hl : 0 < lam) (a : Fin 5) :
    OuterChartRefTame J lam lam 1 M (2 ^ M * (2 ^ M * (c * c) * σ)) (fun z ↦ (outerChartRefRate h (X z))⁻¹ *
      (outerChartRefRate h (X z))⁻¹ * outerChartRefGen J Ω (outerChartRefRate h) a (X z)) q :=
  (H.inverse.mul H.inverse hl hl zero_le_one le_rfl).mul (H.rate_gen a) hl hl zero_le_one le_rfl

/-- The derivatives of the products of the reciprocal rate and the shears. -/
theorem shearRate (H : OuterChartRefHeightBounds J lam c σ Ω M h pole X q) (hl : 0 < lam) (k : Fin 4)
    (a : Fin 5) : OuterChartRefTame J lam lam 1 M ((2 ^ M * c + 2 ^ M * (2 ^ M * (2 ^ M * (c * c)))) *
      (σ * (1 + σ))) (fun z ↦ outerChartRefShearRate J Ω h k a (X z)) q := by
  have h₁ := (H.inverse.mul (H.shear_gen k a) hl hl zero_le_one le_rfl).sub
    ((H.rate_mul hl a).mul (H.shear k) hl hl zero_le_one le_rfl) hl hl
  refine h₁.mono zero_le_one ?_
  have hσ := H.nonneg
  have hc := zero_le_one.trans H.one_le
  have k₁ : 0 ≤ 2 ^ M * c * (σ * σ) := by positivity
  have k₂ : 0 ≤ 2 ^ M * (2 ^ M * (2 ^ M * (c * c))) * σ := by positivity
  linarith only [k₁, k₂]

/-- The components of the velocity. -/
theorem flow (H : OuterChartRefHeightBounds J lam c σ Ω M h pole X q) (hl : 0 < lam) (hε : 0 < ε)
    (hε₁ : ε ≤ 1) (i : Fin 4) (a : Fin 5) :
    OuterChartRefTame J lam lam 1 M (ε⁻¹ * ((1 + c + 2 ^ M * c + 3 * (2 ^ M * (2 ^ M * c * c))) *
      (1 + σ * (1 + σ)))) (fun z ↦ outerChartRefFlow ε J Ω h pole i a (X z)) q := by
  have hσ := H.nonneg
  have hc := zero_le_one.trans H.one_le
  have hεi : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε₁
  have hεa : |ε⁻¹| = ε⁻¹ := abs_of_pos (inv_pos.mpr hε)
  have hs : 0 ≤ σ * σ := mul_nonneg hσ hσ
  set S := 1 + σ * (1 + σ) with hS
  have hS₁ : 1 ≤ S := by
    rw [hS]
    linarith only [hσ, hs]
  have hσS : σ ≤ S := by
    rw [hS]
    linarith only [hs]
  have hS₀ : 0 ≤ S := zero_le_one.trans hS₁
  have hbig {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 + c + 2 ^ M * c + 3 * (2 ^ M * (2 ^ M * c * c))) :
      ε⁻¹ * x ≤ ε⁻¹ * ((1 + c + 2 ^ M * c + 3 * (2 ^ M * (2 ^ M * c * c))) * S) :=
    mul_le_mul_of_nonneg_left (hx'.trans (le_mul_of_one_le_right (hx.trans hx') hS₁)) (inv_pos.mpr hε).le
  have hk : (0 : ℝ) ≤ 2 ^ M * c := by positivity
  have hk' : (0 : ℝ) ≤ 3 * (2 ^ M * (2 ^ M * c * c)) := by positivity
  refine Fin.cases ?_ (fun a ↦ Fin.cases ?_ (fun l ↦ ?_) a) a
  · have h₁ := unit_mul H.inverse (i = 0)
    have h₂ := unit_mul ((H.shear_mul hl 0).const_mul ε⁻¹) (i = 1)
    have h₃ := (OuterChartRefTame.sum Finset.univ zero_le_one hl hl fun (l : Fin 3) _ ↦
      (H.shear_mul hl l.succ).mul (H.angle i l) hl hl zero_le_one le_rfl).const_mul ε⁻¹
    refine ((h₁.sub h₂ hl hl).sub h₃ hl hl).mono zero_le_one ?_
    rw [Finset.card_univ, Fintype.card_fin, hεa]
    push_cast
    have e₁ : c ≤ ε⁻¹ * (c * S) :=
      (le_mul_of_one_le_right hc hS₁).trans (le_mul_of_one_le_left (mul_nonneg hc hS₀) hεi)
    have e₂ : ε⁻¹ * (2 ^ M * (c * σ)) ≤ ε⁻¹ * (2 ^ M * (c * S)) := by gcongr
    have e₃ : ε⁻¹ * (3 * (2 ^ M * (2 ^ M * (c * σ) * c))) ≤ ε⁻¹ * (3 * (2 ^ M * (2 ^ M * (c * S) * c))) := by
      gcongr
    have e₄ : 0 ≤ ε⁻¹ * S := by positivity
    linarith only [e₁, e₂, e₃, e₄]
  · have h₁ := OuterChartRefTame.const (J := J) (lam := lam) (tau := lam) (M := M) (q := q) zero_le_one
      (ε⁻¹ * (if i = 1 then 1 else 0))
    refine h₁.mono zero_le_one ?_
    rw [abs_mul, hεa]
    refine hbig (abs_nonneg _) (le_trans (b := 1) ?_ (by linarith only [hc, hk, hk']))
    split_ifs <;> simp
  · have h₁ := (H.angle i l).const_mul ε⁻¹
    refine h₁.mono zero_le_one ?_
    rw [hεa]
    exact hbig hc (by linarith only [hk, hk'])

/-- The derivatives of the first column. -/
theorem column (H : OuterChartRefHeightBounds J lam c σ Ω M h pole X q) (hl : 0 < lam) (hε : 0 < ε)
    (hε₁ : ε ≤ 1) (j : Fin 4) (a : Fin 5) :
    OuterChartRefTame J lam lam 1 M (ε⁻¹ * ((2 ^ M * (2 ^ M * (c * c)) +
      (1 + 3 * (2 ^ M * c)) * (2 ^ M * c + 2 ^ M * (2 ^ M * (2 ^ M * (c * c))))) * (σ * (1 + σ))))
        (fun z ↦ outerChartRefColumn ε J Ω h pole j a (X z)) q := by
  have hσ := H.nonneg
  have hc := zero_le_one.trans H.one_le
  have hεi : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε₁
  have hεa : |ε⁻¹| = ε⁻¹ := abs_of_pos (inv_pos.mpr hε)
  set A := 2 ^ M * c + 2 ^ M * (2 ^ M * (2 ^ M * (c * c))) with hA
  have h₁ := unit_mul (H.rate_mul hl a).neg (j = 0)
  have h₂ := unit_mul ((H.shearRate hl 0 a).const_mul ε⁻¹) (j = 1)
  have h₃ := (OuterChartRefTame.sum Finset.univ zero_le_one hl hl fun (l : Fin 3) _ ↦
    (H.shearRate hl l.succ a).mul (H.angle j l) hl hl zero_le_one le_rfl).const_mul ε⁻¹
  refine ((h₁.sub h₂ hl hl).sub h₃ hl hl).mono zero_le_one ?_
  rw [Finset.card_univ, Fintype.card_fin, hεa]
  push_cast
  have e₀ : 0 ≤ 2 ^ M * (2 ^ M * (c * c)) * σ := by positivity
  have e₁ : 2 ^ M * (2 ^ M * (c * c) * σ) ≤ ε⁻¹ * (2 ^ M * (2 ^ M * (c * c)) * σ) := by
    refine le_trans (le_of_eq (by ring)) (le_mul_of_one_le_left e₀ hεi)
  have e₂ : 0 ≤ ε⁻¹ * (2 ^ M * (2 ^ M * (c * c)) * (σ * σ)) := by positivity
  linarith only [e₁, e₂]

/-- The entries of the connection. -/
theorem gamma (H : OuterChartRefHeightBounds J lam c σ Ω M h pole X q) (hl : 0 < lam) (hε : 0 < ε)
    (hε₁ : ε ≤ 1) (hJ : 1 ≤ J) (i j : Fin 4) (b : Fin 5) :
    OuterChartRefTame J lam lam 1 M (ε⁻¹ ^ 2 * ((5 * (2 ^ M *
      ((1 + c + 2 ^ M * c + 3 * (2 ^ M * (2 ^ M * c * c))) * (2 ^ M * (2 ^ M * (c * c)) +
        (1 + 3 * (2 ^ M * c)) * (2 ^ M * c + 2 ^ M * (2 ^ M * (2 ^ M * (c * c))))))) +
          3 * (2 ^ M * (2 ^ M * c * c)) + c) * (σ * (1 + σ) * (1 + σ * (1 + σ)) + J⁻¹)))
        (fun z ↦ outerChartRefGamma ε J Ω h pole i j b (X z)) q := by
  have hσ := H.nonneg
  have hc := zero_le_one.trans H.one_le
  have hJ₀ : 0 < J := zero_lt_one.trans_le hJ
  have hJi : J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hJ
  have hJp : 0 ≤ J⁻¹ := (inv_pos.mpr hJ₀).le
  have hεp : 0 ≤ ε⁻¹ := (inv_pos.mpr hε).le
  have hεa : |ε⁻¹ * (ε⁻¹ * J⁻¹)| = ε⁻¹ ^ 2 * J⁻¹ := by
    rw [abs_of_nonneg (by positivity)]
    ring
  set A := 1 + c + 2 ^ M * c + 3 * (2 ^ M * (2 ^ M * c * c)) with hA
  set B := 2 ^ M * (2 ^ M * (c * c)) + (1 + 3 * (2 ^ M * c)) * (2 ^ M * c + 2 ^ M * (2 ^ M * (2 ^ M * (c * c))))
    with hB
  have hA₀ : 0 ≤ A := by positivity
  have hB₀ : 0 ≤ B := by positivity
  set s := σ * (1 + σ) with hs
  have hs₀ : 0 ≤ s := by positivity
  have hσs : σ ≤ s * (1 + s) := by
    have h₁ : σ ≤ s := by
      rw [hs]
      linarith only [mul_nonneg hσ hσ]
    exact h₁.trans (le_mul_of_one_le_right hs₀ (by linarith only [hs₀]))
  have hK₀ : 0 ≤ 5 * (2 ^ M * (A * B)) + 3 * (2 ^ M * (2 ^ M * c * c)) + c := by positivity
  refine Fin.cases ?_ (fun b ↦ Fin.cases ?_ (fun l ↦ ?_) b) b
  · have h₁ := OuterChartRefTame.sum Finset.univ zero_le_one hl hl fun (a : Fin 5) _ ↦
      (H.flow hl hε hε₁ i a).mul (H.column hl hε hε₁ j a) hl hl zero_le_one le_rfl
    have h₂ := (OuterChartRefTame.sum Finset.univ zero_le_one hl hl fun (l : Fin 3) _ ↦
      (H.shear_mul hl l.succ).mul (H.turn i j l) hl hl zero_le_one le_rfl).const_mul (ε⁻¹ * (ε⁻¹ * J⁻¹))
    refine (h₁.sub h₂ hl hl).mono zero_le_one ?_
    rw [Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin, hεa]
    push_cast
    have e₁ : ε⁻¹ ^ 2 * J⁻¹ * (3 * (2 ^ M * (2 ^ M * (c * σ) * c))) ≤
        ε⁻¹ ^ 2 * 1 * (3 * (2 ^ M * (2 ^ M * (c * (s * (1 + s))) * c))) := by gcongr
    have e₂ : 0 ≤ ε⁻¹ ^ 2 * (c * (s * (1 + s))) := by positivity
    have e₃ : 0 ≤ ε⁻¹ ^ 2 * ((5 * (2 ^ M * (A * B)) + 3 * (2 ^ M * (2 ^ M * c * c)) + c) * J⁻¹) := by positivity
    linarith only [e₁, e₂, e₃]
  · have h₁ := OuterChartRefTame.const (J := J) (lam := lam) (tau := lam) (M := M) (q := q) zero_le_one 0
    refine h₁.mono zero_le_one ?_
    rw [abs_zero]
    positivity
  · refine ((H.turn i j l).const_mul (ε⁻¹ * (ε⁻¹ * J⁻¹))).mono zero_le_one ?_
    rw [hεa]
    have e₁ : 0 ≤ ε⁻¹ ^ 2 * ((5 * (2 ^ M * (A * B)) + 3 * (2 ^ M * (2 ^ M * c * c))) * (s * (1 + s) + J⁻¹)) := by
      positivity
    have e₂ : 0 ≤ ε⁻¹ ^ 2 * (c * (s * (1 + s))) := by positivity
    linarith only [e₁, e₂]

end OuterChartRefHeightBounds

end NLW
