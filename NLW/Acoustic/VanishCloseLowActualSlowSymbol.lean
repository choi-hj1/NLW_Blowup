module

public import NLW.Acoustic.VanishCloseLowActualSlot
public import NLW.Acoustic.VanishCloseLowActualJetRows

import all NLW.Acoustic.VanishCloseLowActualBandJet
import all NLW.Acoustic.VanishCloseLowActualEntries
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Slow test symbols and their derivatives

Step 3 of the proof of Lemma 8.11. The tests of the energy identity are smooth functions `F` of the
slow phase, of the position, of `ξ / ⟨ξ⟩` and of the scaled frequency `H λ`. They are symbols of
order zero together with their first derivatives and with their derivative in time.

* `VanishCloseLowActualSlotFunction`: the functions `F`.
* `vanishCloseLowActualSlot`: the symbol.
* `exists_lowActual_slot_jet`: the classes of the symbol and of its derivatives.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "J" => japaneseBracket
local notation "Sym" => (ℝ → Space → Space → ℂ)
local notation "Mat" => (Space →L[ℝ] Space)
local notation "𝐞" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth functions of a slow parameter, the position, `ξ / ⟨ξ⟩` and the scaled frequency, which vanish
for positions outside `K` and for scaled frequencies beyond `Λ`. -/
structure VanishCloseLowActualSlotFunction (K : Set Space) (Λ : ℝ) (F : E × Space × Space × ℝ → ℂ) :
    Prop where
  smooth : ContDiff ℝ ∞ F
  position : ∀ x : E × Space × Space × ℝ, x.2.1 ∉ K → F x = 0
  scale : ∀ x : E × Space × Space × ℝ, Λ < x.2.2.2 → F x = 0

/-- The derivative along a smooth field has the same support. -/
theorem VanishCloseLowActualSlotFunction.deriv {K : Set Space} {Λ : ℝ}
    {F : E × Space × Space × ℝ → ℂ} (hF : VanishCloseLowActualSlotFunction K Λ F) (hK : IsClosed K)
    {V : E × Space × Space × ℝ → E × Space × Space × ℝ} (hV : ContDiff ℝ ∞ V) :
    VanishCloseLowActualSlotFunction K Λ fun x ↦ fderiv ℝ F x (V x) := by
  have hz {x : E × Space × Space × ℝ} (h : ∀ᶠ z in 𝓝 x, F z = 0) : fderiv ℝ F x (V x) = 0 := by
    have h₁ : F =ᶠ[𝓝 x] fun _ ↦ 0 := h
    rw [h₁.fderiv_eq, fderiv_const_apply]
    rfl
  refine ⟨(hF.smooth.fderiv_right (m := ∞) (by simp)).clm_apply hV, fun x hx ↦ hz ?_,
    fun x hx ↦ hz ?_⟩
  · have hc : Continuous fun z : E × Space × Space × ℝ ↦ z.2.1 := continuous_snd.fst
    exact (hc.continuousAt.eventually (hK.isOpen_compl.mem_nhds hx)).mono fun z hz ↦ hF.position z hz
  · have hc : Continuous fun z : E × Space × Space × ℝ ↦ z.2.2.2 := continuous_snd.snd.snd
    exact (hc.continuousAt.eventually (lt_mem_nhds hx)).mono fun z hz ↦ hF.scale z hz

/-- The symbol of a slot function. -/
@[expose] def vanishCloseLowActualSlot (F : E × Space × Space × ℝ → ℂ) (φ : ℝ → E)
    (A : ℝ → Space → Mat) (H : ℝ → ℝ) : Sym :=
  fun t y ξ ↦ F (φ t, y, (J ξ)⁻¹ • ξ, H t * vanishCloseLowActualRoot (A t y) ξ)

/-- The derivative of `ξ / ⟨ξ⟩`. -/
theorem hasFDerivAt_bracket_direction (ξ : Space) :
    ∃ L : Space →L[ℝ] Space, HasFDerivAt (fun ξ : Space ↦ (J ξ)⁻¹ • ξ) L ξ ∧
      ∀ v, L v = (J ξ)⁻¹ • (v - ⟪(J ξ)⁻¹ • ξ, v⟫_ℝ • ((J ξ)⁻¹ • ξ)) := by
  have hJ := japaneseBracket_pos ξ
  have h₀ : 1 + ‖ξ‖ ^ 2 ≠ 0 := by positivity
  have h₁ := ((hasDerivAt_inv hJ.ne').comp_hasFDerivAt ξ
    (((hasStrictFDerivAt_norm_sq ξ).hasFDerivAt.const_add 1).sqrt h₀)).smul (hasFDerivAt_id ξ)
  refine ⟨_, h₁, fun v ↦ ?_⟩
  change (J ξ)⁻¹ • v + (-(J ξ ^ 2)⁻¹ * (1 / (2 * J ξ) * (2 • ⟪ξ, v⟫_ℝ))) • ξ = _
  rw [smul_sub, sub_eq_add_neg, ← neg_smul, smul_smul, smul_smul, real_inner_smul_left]
  congr 2
  rw [two_nsmul, ← two_mul]
  field_simp

section Derivatives

variable {K : Set Space} {y₀ : Space} {κ D δ Λ : ℝ} {A A' : ℝ → Space → Mat}
  {b : ℝ → Space → Space} {H θ : ℝ → ℝ} {F : E × Space × Space × ℝ → ℂ} {φ : ℝ → E}

private theorem slot_fderiv (hκ : 0 < κ) (h : VanishCloseLowActualGeometry K y₀ κ D δ A A' b H θ)
    (hF : ContDiff ℝ ∞ F) (t : ℝ) (y ξ : Space) :
    let x : E × Space × Space × ℝ :=
      (φ t, y, (J ξ)⁻¹ • ξ, H t * vanishCloseLowActualRoot (A t y) ξ)
    let R (v : Space × Space) : ℂ := fderiv ℝ (uncurry (vanishCloseLowActualRootSymbol A t)) (y, ξ) v *
      ((vanishCloseLowActualRoot (A t y) ξ)⁻¹ : ℝ)
    (∀ e, fderiv ℝ (uncurry (vanishCloseLowActualSlot F φ A H t)) (y, ξ) (e, 0) =
      fderiv ℝ F x (0, e, 0, 0) + fderiv ℝ F x (0, 0, 0, x.2.2.2) * R (e, 0)) ∧
    ∀ e, fderiv ℝ (uncurry (vanishCloseLowActualSlot F φ A H t)) (y, ξ) (0, e) =
      fderiv ℝ F x (0, 0, e - ⟪x.2.2.1, e⟫_ℝ • x.2.2.1, 0) * ((J ξ)⁻¹ : ℝ) +
        fderiv ℝ F x (0, 0, 0, x.2.2.2) * R (0, e) := by
  intro x R
  obtain ⟨L, hL, -, -⟩ := hasFDerivAt_lowActual_root hκ
    ((h.metric.smooth t).differentiable (by simp)) (h.elliptic t) y ξ
  obtain ⟨M, hM, hMv⟩ := hasFDerivAt_bracket_direction ξ
  have hr := vanishCloseLowActualRoot_pos hκ (h.elliptic t y) ξ
  have hf := (hasFDerivAt_const (𝕜 := ℝ) (φ t) (y, ξ)).prodMk ((hasFDerivAt_fst (𝕜 := ℝ)
    (p := (y, ξ))).prodMk ((hM.comp (y, ξ) hasFDerivAt_snd).prodMk (hL.const_mul (H t))))
  have hd := ((hF.differentiable (by simp)) x).hasFDerivAt.comp (y, ξ) hf
  have he (v : Space × Space) : fderiv ℝ (uncurry (vanishCloseLowActualSlot F φ A H t)) (y, ξ) v =
      fderiv ℝ F x (0, v.1, M v.2, H t * L v) := congrArg (fun N ↦ N v) hd.fderiv
  have hR (v : Space × Space) : R v = ((L v * (vanishCloseLowActualRoot (A t y) ξ)⁻¹ : ℝ) : ℂ) := by
    have h₁ : fderiv ℝ (uncurry (vanishCloseLowActualRootSymbol A t)) (y, ξ) v = (L v : ℂ) :=
      congrArg (fun N ↦ N v) (Complex.ofRealCLM.hasFDerivAt.comp (y, ξ) hL).fderiv
    dsimp only [R]
    rw [h₁, Complex.ofReal_mul]
  have hs (v : Space × Space) : fderiv ℝ F x (0, 0, 0, H t * L v) =
      fderiv ℝ F x (0, 0, 0, x.2.2.2) * R v := by
    have h₁ : ((0, 0, 0, H t * L v) : E × Space × Space × ℝ) =
        (L v * (vanishCloseLowActualRoot (A t y) ξ)⁻¹) • (0, 0, 0, x.2.2.2) := by
      simp only [Prod.smul_mk, smul_zero, smul_eq_mul, x]
      field_simp
    rw [h₁, map_smul, hR, Complex.real_smul, mul_comm]
  refine ⟨fun e ↦ ?_, fun e ↦ ?_⟩
  · rw [he, ← hs, ← map_add]
    simp only [map_zero, Prod.mk_add_mk, add_zero, zero_add]
  · have h₁ : ((0, 0, M e, 0) : E × Space × Space × ℝ) =
        (J ξ)⁻¹ • (0, 0, e - ⟪x.2.2.1, e⟫_ℝ • x.2.2.1, 0) := by
      simp only [Prod.smul_mk, smul_zero, hMv, x]
    have h₂ : fderiv ℝ F x (0, 0, M e, 0) =
        fderiv ℝ F x (0, 0, e - ⟪x.2.2.1, e⟫_ℝ • x.2.2.1, 0) * ((J ξ)⁻¹ : ℝ) := by
      rw [h₁, map_smul, Complex.real_smul, mul_comm]
    rw [he, ← hs, ← h₂, ← map_add]
    simp only [Prod.mk_add_mk, add_zero, zero_add]

/-- The derivative in time of the symbol of a slot function. -/
theorem hasDerivAt_vanishCloseLowActualSlot (hκ : 0 < κ)
    (h : VanishCloseLowActualGeometry K y₀ κ D δ A A' b H θ) (hF : ContDiff ℝ ∞ F) {φ' : E} {t : ℝ}
    (hφ : HasDerivAt φ φ' t) (y ξ : Space) :
    let x : E × Space × Space × ℝ :=
      (φ t, y, (J ξ)⁻¹ • ξ, H t * vanishCloseLowActualRoot (A t y) ξ)
    HasDerivAt (fun s ↦ vanishCloseLowActualSlot F φ A H s y ξ)
      (fderiv ℝ F x (φ', 0, 0, 0) + fderiv ℝ F x (0, 0, 0, x.2.2.2) *
        (vanishCloseLowActualRate A A' t y ξ + -δ)) t := by
  intro x
  have h₁ : HasDerivAt (fun s ↦ H s * vanishCloseLowActualRoot (A s y) ξ) _ t :=
    (h.hasDerivAt_scale t).mul (hasDerivAt_root h hκ t y ξ)
  have hf := hφ.prodMk ((hasDerivAt_const t y).prodMk ((hasDerivAt_const t ((J ξ)⁻¹ • ξ)).prodMk h₁))
  have hd := ((hF.differentiable (by simp)) x).hasFDerivAt.comp_hasDerivAt t hf
  refine hd.congr_deriv ?_
  have h₂ := rate_real (A := A) (A' := A') t y ξ
  have h₃ : ((φ', 0, 0, -δ * H t * vanishCloseLowActualRoot (A t y) ξ +
      H t * ((vanishCloseLowActualRate A A' t y ξ).re * vanishCloseLowActualRoot (A t y) ξ)) :
        E × Space × Space × ℝ) = (φ', 0, 0, 0) +
          ((vanishCloseLowActualRate A A' t y ξ).re + -δ) • (0, 0, 0, x.2.2.2) := by
    simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, zero_add, smul_eq_mul, x]
    congr 3
    ring
  rw [h₃, map_add, map_smul, Complex.real_smul]
  push_cast
  rw [h₂]
  ring

/-- The derivative in time of the symbol of a slot function whose parameter solves `φ' = V(φ)`. -/
@[expose] def vanishCloseLowActualSlotRate (δ : ℝ) (V : E → E) (F : E × Space × Space × ℝ → ℂ)
    (φ : ℝ → E) (A A' : ℝ → Space → Mat) (H : ℝ → ℝ) : Sym :=
  fun t y ξ ↦ vanishCloseLowActualSlot (fun x ↦ fderiv ℝ F x (V x.1, 0, 0, 0)) φ A H t y ξ +
    vanishCloseLowActualSlot (fun x ↦ fderiv ℝ F x (0, 0, 0, x.2.2.2)) φ A H t y ξ *
      (vanishCloseLowActualRate A A' t y ξ + -δ)

end Derivatives

section Classes

variable {K : Set Space} {y₀ : Space} {κ : ℝ}

/-- The reciprocal of the bracket is a symbol of order minus one. -/
theorem exists_lowActual_inverse_bracket_symbol (K : Set Space) (y₀ : Space) :
    ∃ C : ℝ, 0 ≤ C ∧ VanishCloseLowActualSymbol K y₀ (-1) C fun _ _ ξ ↦ (((J ξ)⁻¹ : ℝ) : ℂ) := by
  obtain ⟨C, hC, h⟩ := exists_lowActual_inverse_root_symbol K y₀ 1 one_pos
  refine ⟨C, hC, (congrArg (VanishCloseLowActualSymbol K y₀ (-1) C) (funext fun t ↦ funext fun y ↦
    funext fun ξ ↦ ?_)).mp (h (fieldJet_id K y₀).field fun _ _ v ↦ ?_)⟩
  · change (((√(1 + ⟪ξ, ξ⟫_ℝ))⁻¹ : ℝ) : ℂ) = _
    rw [real_inner_self_eq_norm_sq]
    rfl
  · change 1 * ‖v‖ ^ 2 ≤ ⟪v, v⟫_ℝ
    rw [real_inner_self_eq_norm_sq, one_mul]

/-- Step 3 of the proof of Lemma 8.11. The symbol of a slot function is of order zero with its first
derivatives, and its derivative in time is of order zero, with a constant common to all geometries
with the given bounds and to all parameters in a compact set. -/
theorem exists_lowActual_slot_jet [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (hK : IsCompact K) (hy₀ : y₀ ∉ K) (D δ : ℝ) {Λ : ℝ} (hκ : 0 < κ) {T : Set E} (hT : IsCompact T)
    {F : E × Space × Space × ℝ → ℂ} (hF : VanishCloseLowActualSlotFunction K Λ F) {V : E → E}
    (hV : ContDiff ℝ ∞ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {A A' : ℝ → Space → Mat} {b : ℝ → Space → Space} {H θ : ℝ → ℝ} {φ : ℝ → E},
      VanishCloseLowActualGeometry K y₀ κ D δ A A' b H θ → VanishCloseLowActualFieldJet K y₀ D A →
      Measurable φ → (∀ t, φ t ∈ T) →
      VanishCloseLowActualJet K y₀ 0 C (vanishCloseLowActualSlot F φ A H) ∧
        VanishCloseLowActualSymbol K y₀ 0 C (vanishCloseLowActualSlotRate δ V F φ A A' H) := by
  have hslot {F : E × Space × Space × ℝ → ℂ} (hF : VanishCloseLowActualSlotFunction K Λ F) :=
    exists_lowActual_slot_symbol hK hy₀ D Λ hκ hT hF.smooth hF.position hF.scale
  have hKc := hK.isClosed
  obtain ⟨C₀, hC₀, h₀⟩ := hslot hF
  obtain ⟨C₁, hC₁, h₁⟩ := hslot (hF.deriv hKc (V := fun x ↦ (V x.1, 0, 0, 0))
    ((hV.comp contDiff_fst).prodMk contDiff_const))
  obtain ⟨C₂, hC₂, h₂⟩ := hslot (hF.deriv hKc (V := fun x ↦ (0, 0, 0, x.2.2.2))
    (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_snd.snd.snd))))
  choose C₃ hC₃ h₃ using fun i : Fin 3 ↦ hslot (hF.deriv hKc (V := fun _ ↦ (0, 𝐞 i, 0, 0))
    contDiff_const)
  choose C₄ hC₄ h₄ using fun i : Fin 3 ↦ hslot (hF.deriv hKc
    (V := fun x ↦ (0, 0, 𝐞 i - ⟪x.2.2.1, 𝐞 i⟫_ℝ • x.2.2.1, 0))
    (contDiff_const.prodMk (contDiff_const.prodMk ((contDiff_const.sub
      ((contDiff_snd.snd.fst.inner ℝ contDiff_const).smul contDiff_snd.snd.fst)).prodMk
        contDiff_const))))
  obtain ⟨R, hR, hroot⟩ := exists_lowActual_root_jet K y₀ D hκ
  obtain ⟨M, hM, hinv⟩ := exists_lowActual_inverse_root_symbol K y₀ D hκ
  obtain ⟨N, hN, hJ⟩ := exists_lowActual_inverse_bracket_symbol K y₀
  obtain ⟨Q, hQ, hquad⟩ := exists_lowActual_quadratic_symbol K y₀ D
  let S := ‖(1 / 2 : ℂ)‖ * (2 ^ 14 * (Q * (2 ^ 14 * (M * M)))) + ‖(-δ : ℂ)‖
  have s₃ (i : Fin 3) : C₃ i ≤ ∑ i, C₃ i :=
    Finset.single_le_sum (fun i _ ↦ hC₃ i) (Finset.mem_univ i)
  have s₄ (i : Fin 3) : C₄ i ≤ ∑ i, C₄ i :=
    Finset.single_le_sum (fun i _ ↦ hC₄ i) (Finset.mem_univ i)
  have p₃ : 0 ≤ ∑ i, C₃ i := Finset.sum_nonneg fun i _ ↦ hC₃ i
  have p₄ : 0 ≤ ∑ i, C₄ i := Finset.sum_nonneg fun i _ ↦ hC₄ i
  let L := 2 ^ 14 * (C₂ * (2 ^ 14 * (R * M)))
  let C := C₀ + ((∑ i, C₃ i) + L) + (2 ^ 14 * ((∑ i, C₄ i) * N) + L) + (C₁ + 2 ^ 14 * (C₂ * S))
  have hL : 0 ≤ L := by positivity
  have t₁ : 0 ≤ (∑ i, C₃ i) + L := by positivity
  have t₂ : 0 ≤ 2 ^ 14 * ((∑ i, C₄ i) * N) + L := by positivity
  have t₃ : 0 ≤ C₁ + 2 ^ 14 * (C₂ * S) := by positivity
  refine ⟨C, by positivity, fun {A A' b H θ φ} hA hD hφ hφT ↦ ?_⟩
  have hHm : Measurable H :=
    (continuous_iff_continuousAt.2 fun t ↦ (hA.hasDerivAt_scale t).continuousAt).measurable
  have g₀ := h₀ hA.metric hA.elliptic hA.scale_pos hHm hφ hφT
  have g₁ := h₁ hA.metric hA.elliptic hA.scale_pos hHm hφ hφT
  have g₂ := h₂ hA.metric hA.elliptic hA.scale_pos hHm hφ hφT
  have g₃ (i : Fin 3) := (h₃ i hA.metric hA.elliptic hA.scale_pos hHm hφ hφT).mono (s₃ i)
  have g₄ (i : Fin 3) := (h₄ i hA.metric hA.elliptic hA.scale_pos hHm hφ hφT).mono (s₄ i)
  have hr := hroot hD hA.elliptic
  have hi := hinv hA.metric hA.elliptic
  refine ⟨⟨g₀.mono (by dsimp only [C]; linarith only [t₁, t₂, t₃]), fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩
  · have h := ((hr.space i).mul hi)
    have h' := g₂.mul h
    rw [show (0 : ℝ) + (1 + -1) = 0 by norm_num] at h'
    refine (congrArg (VanishCloseLowActualSymbol K y₀ 0 C) ?_).mp
      (((g₃ i).add h').mono (by dsimp only [C, L]; linarith only [t₂, t₃, hC₀]))
    funext t y ξ
    exact ((slot_fderiv hκ hA hF.smooth t y ξ).1 (𝐞 i)).symm
  · have h := ((hr.frequency i).mul hi)
    have h' := g₂.mul h
    have h'' := (g₄ i).mul hJ
    rw [show (0 : ℝ) + (1 - 1 + -1) = 0 - 1 by norm_num] at h'
    rw [show (0 : ℝ) + -1 = 0 - 1 by norm_num] at h''
    refine (congrArg (VanishCloseLowActualSymbol K y₀ (0 - 1) C) ?_).mp
      ((h''.add h').mono (by dsimp only [C, L]; linarith only [t₁, t₃, hC₀]))
    funext t y ξ
    exact ((slot_fderiv hκ hA hF.smooth t y ξ).2 (𝐞 i)).symm
  · have hrate : VanishCloseLowActualSymbol K y₀ 0 S
        fun t y ξ ↦ vanishCloseLowActualRate A A' t y ξ + -δ := by
      have h := (((hquad hA.rate).mul (hi.mul hi)).const_mul (c := fun _ ↦ (1 / 2 : ℂ))
        measurable_const fun _ ↦ le_rfl)
      rw [show (2 : ℝ) + (-1 + -1) = 0 by norm_num] at h
      exact h.add (vanishCloseLowActualSymbol_const K y₀ (-δ : ℂ))
    have h := g₁.add ((zero_add (0 : ℝ)) ▸ g₂.mul hrate)
    exact h.mono (by dsimp only [C]; linarith only [t₁, t₂, hC₀])

end Classes

end NLW
