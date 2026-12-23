module

public import NLW.Acoustic.OuterPhaseLayerChain
public import NLW.Acoustic.SeedTaperCompose
import NLW.Acoustic.SeedInnerUniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Tangential derivatives on the logarithmic interval

Section 4.2, (4.10). In the directions of the scaled chart position and of the angles a function
which does not depend on the angles up to `O(ε)` has first two derivatives of order `ε`. On the
logarithmic interval the powers of `1 + |r|` in the coefficients are absorbed by `ε`, for `ε` small
depending on the coefficients.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Tan" => (ℝ × ℝ) × (ℝ × ℝ)

variable {ι K : Type*}

/-- For a family `F` of the algebra on the logarithmic interval, `ε F` and its first two derivatives are at
most `τ > 0` for small `ε`, over the whole interval. -/
theorem exists_outerPhaseLayer_small {S : SeedTaperAtlas ι K} {M hi ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi}
    {hε₀ : ε₀ < 1} {F : {k // S.eps (S.base k) ≤ ε₀} → Lift → ℝ}
    (hF : (S.layer M hi ε₀ hM hhi hε₀).Good F) {τ : ℝ} (hτ : 0 < τ) :
    ∃ ε₁ > (0 : ℝ), ∀ k, S.eps (S.base k.1) ≤ ε₁ → ∀ q ∈ (S.layer M hi ε₀ hM hhi hε₀).dom k,
      |S.eps (S.base k.1) * F k q| ≤ τ ∧ OuterPhaseExpandTwo τ (fun p ↦ S.eps (S.base k.1) * F k p) q := by
  obtain ⟨C, hC, b, hb⟩ := (hF.1 2).2
  obtain ⟨ε₁, hε₁, h⟩ := S.exists_seedInner_eps_wt_le M hi ε₀ hM hhi hε₀ (C / τ) b
  refine ⟨ε₁, hε₁, fun k hk q hq ↦ ?_⟩
  have he := S.eps_pos (S.base k.1)
  have hw : 0 ≤ C * (S.layer M hi ε₀ hM hhi hε₀).wt q ^ b :=
    mul_nonneg hC (pow_nonneg (zero_le_one.trans ((S.layer M hi ε₀ hM hhi hε₀).one_le_wt hq)) b)
  have h₁ : S.eps (S.base k.1) * (C * (S.layer M hi ε₀ hM hhi hε₀).wt q ^ b) ≤ τ := by
    have h₂ : S.eps (S.base k.1) * (C / τ * (1 + hi - q.1.1) ^ b) ≤ 1 := h ⟨S.base k.1, k.2⟩ hk q.1.1 hq.1.1.1 hq.1.1.2
    have h₃ := mul_le_mul_of_nonneg_left h₂ hτ.le
    refine le_trans (le_of_eq ?_) (h₃.trans_eq (mul_one τ))
    change S.eps (S.base k.1) * (C * (1 + hi - q.1.1) ^ b) = _
    field_simp
  have hj := hb k q hq
  have h₂ : OuterPhaseExpandTwo (C * (S.layer M hi ε₀ hM hhi hε₀).wt q ^ b) (F k) q :=
    OuterPhaseExpandTwo.of_iterated hw ((hF.reg.contDiffAt hq).of_le (by simp)) (hj 1 (by norm_num)) (hj 2 le_rfl)
  refine ⟨?_, (h₂.const_mul (S.eps (S.base k.1))).mono (by rwa [abs_of_pos he])⟩
  rw [abs_mul, abs_of_pos he]
  refine (mul_le_mul_of_nonneg_left ?_ he.le).trans h₁
  have h₃ := hj 0 (Nat.zero_le _)
  rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h₃

variable {X₀ X₁ : Lift → ℝ} {q : Lift} {ε σ a₁ a₂ : ℝ}

/-- The derivatives of `X₀ + ε X₁` in the directions of the scaled position and of the angles. If the first
two derivatives of `ε X₀` and `ε X₁` are at most `σ` and those of `X₀` in the angles at most `a₁` and `a₂`,
they are at most `a₁ + 2 σ` and `a₂ + 3 σ`. -/
theorem outerPhaseLayer_tangent (hε : 0 < ε) (hε₁ : ε ≤ 1) (hX₀ : ContDiffAt ℝ 2 X₀ q)
    (h₀ : OuterPhaseExpandTwo σ (fun p ↦ ε * X₀ p) q) (h₁ : OuterPhaseExpandTwo σ (fun p ↦ ε * X₁ p) q)
    (hf₁ : ∀ v : Angles, |fderiv ℝ X₀ q (0, v)| ≤ a₁ * ‖v‖)
    (hf₂ : ∀ v v' : Angles, |fderiv ℝ (fderiv ℝ X₀) q (0, v) (0, v')| ≤ a₂ * (‖v‖ * ‖v'‖)) (ha₁ : 0 ≤ a₁)
    (ha₂ : 0 ≤ a₂) :
    (∀ v, |fderiv ℝ (fun p ↦ X₀ p + ε * X₁ p) q (outerPhaseLayerDir ε v)| ≤ (a₁ + 2 * σ) * ‖v‖) ∧
      ∀ v v', |fderiv ℝ (fderiv ℝ fun p ↦ X₀ p + ε * X₁ p) q (outerPhaseLayerDir ε v) (outerPhaseLayerDir ε v')| ≤
        (a₂ + 3 * σ) * (‖v‖ * ‖v'‖) := by
  have hσ := h₀.nonneg
  -- The derivatives of the sum and of the multiple of `X₀`.
  have hs₁ : fderiv ℝ (fun p ↦ X₀ p + ε * X₁ p) =ᶠ[𝓝 q] fun p ↦ fderiv ℝ X₀ p + fderiv ℝ (fun p ↦ ε * X₁ p) p := by
    filter_upwards [hX₀.eventually (by simp), h₁.regular.eventually (by simp)] with p k₁ k₂
    exact fderiv_fun_add (k₁.differentiableAt (by simp)) (k₂.differentiableAt (by simp))
  have hs₀ : fderiv ℝ (fun p ↦ ε * X₀ p) =ᶠ[𝓝 q] fun p ↦ ε • fderiv ℝ X₀ p :=
    (hX₀.eventually (by simp)).mono fun p hp ↦ fderiv_const_mul (hp.differentiableAt (by simp)) ε
  have hD₀ := OuterPhaseExpandTwo.diff_fderiv hX₀
  have hD₁ := OuterPhaseExpandTwo.diff_fderiv h₁.regular
  have e₁ (d : Lift) : fderiv ℝ (fun p ↦ X₀ p + ε * X₁ p) q d =
      fderiv ℝ X₀ q d + fderiv ℝ (fun p ↦ ε * X₁ p) q d := by
    rw [hs₁.eq_of_nhds]
    rfl
  have e₂ (d d' : Lift) : fderiv ℝ (fderiv ℝ fun p ↦ X₀ p + ε * X₁ p) q d d' =
      fderiv ℝ (fderiv ℝ X₀) q d d' + fderiv ℝ (fderiv ℝ fun p ↦ ε * X₁ p) q d d' := by
    rw [hs₁.fderiv_eq, fderiv_fun_add hD₀ hD₁]
    rfl
  have e₃ (d : Lift) : fderiv ℝ (fun p ↦ ε * X₀ p) q d = ε * fderiv ℝ X₀ q d := by
    rw [hs₀.eq_of_nhds]
    rfl
  have e₄ (d d' : Lift) : fderiv ℝ (fderiv ℝ fun p ↦ ε * X₀ p) q d d' = ε * fderiv ℝ (fderiv ℝ X₀) q d d' := by
    have k₁ : HasFDerivAt (fun p ↦ ε • fderiv ℝ X₀ p) (ε • fderiv ℝ (fderiv ℝ X₀) q) q := hD₀.hasFDerivAt.const_smul ε
    rw [hs₀.fderiv_eq, k₁.fderiv]
    rfl
  -- A direction as a sum of a fast and of a slow one.
  let s (v : Tan) : Lift := ((0, v.1), 0)
  have hsplit (v : Tan) : outerPhaseLayerDir ε v = (0, v.2) + ε • s v := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · change (0 : ℝ) = 0 + ε * 0
      ring
    · change ε • v.1 = 0 + ε • v.1
      rw [zero_add]
    · change v.2 = v.2 + ε • (0 : ℝ × ℝ)
      rw [smul_zero, add_zero]
  have hsn (v : Tan) : ‖s v‖ ≤ ‖v‖ := by
    have k₀ : ‖(0 : ℝ)‖ ≤ ‖v‖ := by
      rw [norm_zero]
      exact norm_nonneg v
    have k₁ : ‖(0 : ℝ × ℝ)‖ ≤ ‖v‖ := by
      rw [norm_zero]
      exact norm_nonneg v
    exact max_le (max_le k₀ (norm_fst_le v)) k₁
  have hfn (v : Tan) : ‖((0, v.2) : Lift)‖ ≤ ‖v‖ := by
    have k₀ : ‖(0 : ℝ × (ℝ × ℝ))‖ ≤ ‖v‖ := by
      rw [norm_zero]
      exact norm_nonneg v
    exact max_le k₀ (norm_snd_le v)
  have hdn (v : Tan) := norm_outerPhaseLayerDir_le hε.le hε₁ v
  constructor
  · intro v
    have k₁ : fderiv ℝ X₀ q (outerPhaseLayerDir ε v) =
        fderiv ℝ X₀ q (0, v.2) + fderiv ℝ (fun p ↦ ε * X₀ p) q (s v) := by
      rw [hsplit, map_add, map_smul, e₃, smul_eq_mul]
    rw [e₁, k₁]
    have k₂ := (hf₁ v.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le v) ha₁)
    have k₃ := (h₀.first (s v)).trans (mul_le_mul_of_nonneg_left (hsn v) hσ)
    have k₄ := (h₁.first (outerPhaseLayerDir ε v)).trans (mul_le_mul_of_nonneg_left (hdn v) hσ)
    rw [Real.norm_eq_abs] at k₃ k₄
    refine (abs_add_three _ _ _).trans ?_
    linarith only [k₂, k₃, k₄]
  · intro v v'
    have k₁ : fderiv ℝ (fderiv ℝ X₀) q (outerPhaseLayerDir ε v) (outerPhaseLayerDir ε v') =
        fderiv ℝ (fderiv ℝ X₀) q (0, v.2) (0, v'.2) + fderiv ℝ (fderiv ℝ fun p ↦ ε * X₀ p) q (0, v.2) (s v') +
          fderiv ℝ (fderiv ℝ fun p ↦ ε * X₀ p) q (s v) (outerPhaseLayerDir ε v') := by
      rw [e₄, e₄, hsplit v, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      rw [hsplit v']
      simp only [map_add, map_smul, smul_eq_mul]
    rw [e₂, k₁]
    have hvv : ‖v.2‖ * ‖v'.2‖ ≤ ‖v‖ * ‖v'‖ :=
      mul_le_mul (norm_snd_le v) (norm_snd_le v') (norm_nonneg _) (norm_nonneg _)
    have k₂ := (hf₂ v.2 v'.2).trans (mul_le_mul_of_nonneg_left hvv ha₂)
    have two {G : Lift → ℝ} (hG : OuterPhaseExpandTwo σ G q) {x y : Lift} (hx : ‖x‖ ≤ ‖v‖) (hy : ‖y‖ ≤ ‖v'‖) :
        |fderiv ℝ (fderiv ℝ G) q x y| ≤ σ * (‖v‖ * ‖v'‖) := by
      have k := hG.second x y
      rw [Real.norm_eq_abs, mul_assoc] at k
      exact k.trans (mul_le_mul_of_nonneg_left (mul_le_mul hx hy (norm_nonneg _) (norm_nonneg _)) hσ)
    have k₃ := two h₀ (hfn v) (hsn v')
    have k₄ := two h₀ (hsn v) (hdn v')
    have k₅ := two h₁ (hdn v) (hdn v')
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_three _ _ _).trans
      (add_le_add (add_le_add k₂ k₃) k₄)) k₅).trans ?_)
    linarith only

/-- The derivatives in the angles of a family without dependence on the angles vanish. -/
theorem outerPhaseLayer_fast_zero {W : SeedTaperWindow K} {F : K → Lift → ℝ} (h : SeedTaperSlow W F)
    (hr : SeedTaperReg W F) {k : K} {q : Lift} (hq : q ∈ W.dom k) :
    (∀ v : Angles, fderiv ℝ (F k) q (0, v) = 0) ∧
      ∀ v v' : Angles, fderiv ℝ (fderiv ℝ (F k)) q (0, v) (0, v') = 0 := by
  refine ⟨fun v ↦ h.dir_fast hr v hq, fun v v' ↦ ?_⟩
  have hD : DifferentiableAt ℝ (fderiv ℝ (F k)) q :=
    OuterPhaseExpandTwo.diff_fderiv ((hr.contDiffAt hq).of_le (by simp))
  have h₁ : HasFDerivAt (fun z ↦ fderiv ℝ (F k) z (0, v'))
      ((ContinuousLinearMap.apply ℝ ℝ ((0, v') : Lift)).comp (fderiv ℝ (fderiv ℝ (F k)) q)) q :=
    (ContinuousLinearMap.apply ℝ ℝ ((0, v') : Lift)).hasFDerivAt.comp q hD.hasFDerivAt
  have h₂ : (fun z ↦ fderiv ℝ (F k) z (0, v')) =ᶠ[𝓝 q] fun _ ↦ 0 := by
    filter_upwards [(W.isOpen_dom k).mem_nhds hq] with z hz
    exact h.dir_fast hr v' hz
  have h₃ := h₁.unique ((hasFDerivAt_const (0 : ℝ) q).congr_of_eventuallyEq h₂)
  exact DFunLike.congr_fun h₃ ((0, v) : Lift)

end NLW
